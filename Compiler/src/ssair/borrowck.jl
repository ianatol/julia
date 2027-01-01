# This file is a part of Julia. License is MIT: https://julialang.org/license

# The borrow checker. The rules, and the abstract program that this file extracts from inferred code, are in
# doc/src/devdocs/borrowck.md. The user-facing side is base/borrowck.jl.
#
# Nothing in here runs unless a method has a signature (`Expr(:meta, :own, ...)`), or `check_program` is called.
#
#   1. kinds of types                     bck_kind
#   2. extraction of the operations       bck_extract!
#   3. regions and signatures (fixpoint)  bck_unify!, bck_signature!
#   4. usable variables and the rules     bck_flow!, bck_check!
#   5. hints to the collector             borrowck_hints.jl
#   6. the compiler's entry point         borrowck_pass!

# Filled by base/borrowck.jl
struct BckTrusted
    sig             # the argument types, without the function
    modes::Vector{Any}  # per argument, the last one repeats: `:borrow`, `:mut`, `:move`, `k` (in the region of
                        # argument `k`), `-k` (the same if the elements of `k` are tracked, or else `:borrow`),
                        # `:link` (all of these are in one region)
    ret             # `:fresh`, `:static`, `k`, `-k` or `:link`, likewise
    reason::String
    model           # a function that is checked instead, or `nothing`
end
const BCK_TRUSTED = IdDict{Any,Vector{BckTrusted}}()
const BCK_SPECIAL = IdDict{Any,Symbol}()    # functions with an operation of their own
const BCK_GUARDED = Any[]                   # `TypeName`s of types with invariants that trusted functions rely on
const BCK_SHRINK = Any[]                    # functions that may make a `Vector` shorter
const BCK_FINALIZED = Any[]                 # `TypeName`s of types whose objects always have a finalizer
const BCK_SYNC = Any[]                      # `TypeName`s of synchronized types that do not look like it
const BCK_WAITING = Any[]                   # types of tasks and their entries in queues, see `bck_own_type`
const BCK_FIELDS = Tuple{Any,Symbol}[]       # the fields of types of Base that anybody can use, though the objects can change
const BCK_PLAIN_TYPES = Any[]               # `TypeName`s of types of Base that are proper values with any bits in their fields
const BCK_MAKERS = Pair{Any,Bool}[]         # signatures of functions of Base whose results are proper, see `bck_is_maker`
const BCK_FREE_TYPES = Any[]                # `TypeName`s of types of Base without an invariant of their own, see `bck_is_free`
const BCK_TASK_SETUP = Any[]                # functions that may see a task before it is started, as they neither start nor keep it
const BCK_GUARD = RefValue{Any}(:none)    # the function that annotated methods call first, see `abstract_call_known`
# To collect the reasons for everything that was refused, also what only costs a hint: set this to a vector, which gets
# `signature => reason`. Each reason starts with one of a few fixed phrases, the `BCK_WHY_` constants, so they can be counted.
const BCK_REASONS = RefValue{Any}(nothing)

################
# 1. Kinds     #
################

const BCK_PLAIN   = 0x00
const BCK_SHARED  = 0x01 # immutable or synchronized
const BCK_TRACKED = 0x02

bck_is_array(@nospecialize t) = isa(t, DataType) && t.name === Array.body.body.name
bck_is_memory(@nospecialize t) = isa(t, DataType) && t.name === GenericMemory.body.body.body.name
bck_is_memoryref(@nospecialize t) = isa(t, DataType) && t.name === GenericMemoryRef.body.body.body.name

"""
    bck_kind(t) -> kind

What a value of type `t` may refer to. Types, modules, symbols and functions without captures count as plain:
they are never collected while they can be reached, and nothing can be done to them.
"""
function bck_kind(@nospecialize(t), depth::Int=0)
    isa(t, Type) || isa(t, TypeVar) || isvarargtype(t) || (t = widenconst(t))
    t === Bottom && return BCK_PLAIN
    isa(t, Union) && return max(bck_kind(t.a, depth + 1), bck_kind(t.b, depth + 1))
    isa(t, TypeVar) && return depth > 8 ? BCK_TRACKED : bck_kind(t.ub, depth + 1)
    isvarargtype(t) && return isdefined(t, :T) ? bck_kind(t.T, depth + 1) : BCK_TRACKED
    t <: Type && return BCK_PLAIN
    if isa(t, UnionAll)
        t = unwrap_unionall(t)
        isa(t, DataType) || return BCK_TRACKED
    end
    t = t::DataType
    (t === Symbol || t === Module || t <: Builtin) && return BCK_PLAIN
    t === String && return BCK_SHARED
    if t.name === Tuple.name
        k = BCK_PLAIN
        for p in t.parameters
            k = max(k, bck_kind(p, depth + 1))
        end
        return k
    end
    (isabstracttype(t) || t === SimpleVector) && return BCK_TRACKED
    t.name === Ptr.body.name && return depth > 0 ? BCK_TRACKED : BCK_PLAIN
    t.name === Core.LLVMPtr.body.body.name && return BCK_TRACKED
    isprimitivetype(t) && return BCK_PLAIN
    contains_is(BCK_SYNC, t.name) && return BCK_SHARED
    (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t) || t === Task || t === Core.TypeName) && return BCK_TRACKED
    (depth > 8 || !isconcretetype(t)) && return BCK_TRACKED
    k = ismutabletype(t) ? BCK_SHARED : BCK_PLAIN
    ismutabletype(t) && t.name.module === Core && return BCK_TRACKED # these may have contents that are not fields
    for i = 1:fieldcount(t)
        ismutabletype(t) && !isconst(t, i) && !isfieldatomic(t, i) && return BCK_TRACKED
        k = max(k, bck_kind(fieldtype(t, i), depth + 1))
    end
    return k
end

# May the elements of a container of this type be tracked?
function bck_elements_tracked(@nospecialize t)
    t = unwrap_unionall(widenconst(t))
    isa(t, DataType) || return true
    if t.name === Tuple.name || isbitstype(t)
        return bck_kind(t) === BCK_TRACKED
    end
    bck_is_array(t) && return bck_kind(t.parameters[1]) === BCK_TRACKED
    bck_is_memory(t) && return bck_kind(t.parameters[2]) === BCK_TRACKED
    for p in t.parameters
        (isa(p, Type) || isa(p, TypeVar)) || continue
        # the array below a view, and similar wrappers
        if t <: AbstractArray && isa(p, DataType) && (bck_is_array(p) || bck_is_memory(p)) ? bck_elements_tracked(p) : bck_kind(p) === BCK_TRACKED
            return true
        end
    end
    return isempty(t.parameters) && bck_kind(t) === BCK_TRACKED
end

include("ssair/borrowck_disjoint.jl")

bck_is_base(m::Module) = (r = moduleroot(m); r === Base || r === Core)

# The world at the end of `Base`, before any other module was loaded into the system image. It is set in base/sysimg.jl, and
# stays the same in an image that somebody makes from that one. It is 0 if it was not set; then no method is one of Julia itself.
const BCK_OWN_WORLD = RefValue{UInt}(0)

# Is this a method of Julia itself? One that was added to `Base` later, as with `@eval Base f(x::T) = ...`, is not.
bck_is_base(m::Method) = bck_is_base(m.module) && m.primary_world <= BCK_OWN_WORLD[]

# Do all types that occur in `t` come from Base or Core?
function bck_base_types(@nospecialize(t), depth::Int=0)
    depth > 20 && return false
    isa(t, TypeVar) && return bck_base_types(t.ub, depth + 1)
    isa(t, UnionAll) && return bck_base_types(t.var, depth + 1) && bck_base_types(t.body, depth + 1)
    isa(t, Union) && return bck_base_types(t.a, depth + 1) && bck_base_types(t.b, depth + 1)
    isvarargtype(t) && return !isdefined(t, :T) || bck_base_types(t.T, depth + 1)
    isa(t, DataType) || return !isa(t, Type)
    bck_is_base(t.name.module) || return false
    for p in t.parameters
        bck_base_types(p, depth + 1) || return false
    end
    return true
end

### values that are types
#
# At run time, a method is found by the types of its arguments, and that of the type `Int` is `DataType`, unless a signature asks for `Int` itself. Inference
# knows this for a constant, whose type is `Core.TypeEgal{Int}`. It does not for a value of the type `Type{Int}` that it does not know, such as a field that was
# declared like this: then `T` in `f(x::T) where T` is taken for `Type{Int}`, but it is `DataType` when the call is made, and `UnionAll` for some types that are
# equal to another one. So for such a call another method instance is inferred than the one that runs, and the types of all that comes from it are wrong.

# May this be a value that is a type, of which only `Type{X}` is known?
function bck_is_loose_type(@nospecialize(t), depth::Int=0)
    isa(t, Const) && return false
    depth > 20 && return true
    isa(t, DataType) && return false # most are, and this test is much faster than the next one
    isa(t, Union{Type,TypeVar}) || isvarargtype(t) || (t = widenconst(t))
    isa(t, Union) && return bck_is_loose_type(t.a, depth + 1) || bck_is_loose_type(t.b, depth + 1)
    isa(t, TypeVar) && return bck_is_loose_type(t.ub, depth + 1)
    isvarargtype(t) && return isdefined(t, :T) && bck_is_loose_type(t.T, depth + 1)
    isa(t, UnionAll) && (t = unwrap_unionall(t))
    return isTypeEq(t) && !isconstType(t)
end

# The same for the value, its fields and its elements
bck_holds_loose_type(@nospecialize t) = !isa(t, Const) && bck_holds_loose_type(widenconst(t), IdSet{Any}())
function bck_holds_loose_type(@nospecialize(t), seen::IdSet{Any})
    bck_is_loose_type(t) && return true
    t = unwrap_unionall(t)
    isa(t, Union) && return bck_holds_loose_type(t.a, seen) || bck_holds_loose_type(t.b, seen)
    isa(t, TypeVar) && return bck_holds_loose_type(t.ub, seen)
    isvarargtype(t) && return isdefined(t, :T) && bck_holds_loose_type(t.T, seen)
    (isa(t, DataType) && t !== Bottom && !(t <: Type) && !(t in seen)) || return false
    push!(seen, t)
    length(seen) > 100 && return true
    for p in t.parameters
        isa(p, Union{Type,TypeVar}) && bck_holds_loose_type(p, seen) && return true
    end
    isconcretetype(t) || return false
    for i = 1:fieldcount(t)
        bck_holds_loose_type(fieldtype(t, i), seen) && return true
    end
    return false
end

const BCK_WHY_LOOSE = "a type that is not constant"
# Why the method instance for the arguments of these types is not known, or `nothing`
function bck_loose_operand(@nospecialize(f), types::Vector{Any}, deep::Bool=false)
    for t in types
        (deep ? bck_holds_loose_type(t) : bck_is_loose_type(t)) && return bck_str(BCK_WHY_LOOSE, ": `", f === nothing ? widenconst(types[1]) : f, "` gets a `",
            widenconst(t), "`, and inference takes that for the type of the value itself")
    end
    return nothing
end

# The type of a constant type as an argument, as inference and dispatch see it
bck_type_of_type(@nospecialize T) = has_free_typevars(T) ? Type{T} : Core.TypeEgal{T}

### constants of Base that somebody has bound again

# What is known about a method of Base was read for the constants and functions that its names had when Julia was built. Is there a name in its code that
# has another binding by now, as after `@eval Core const typemax_Int = 0`?
function bck_is_rebound(prog, m::Method)
    known = prog.shared.rebound
    r = get(known, m, nothing)
    r === nothing || return r::Bool
    isdefined(m, :source) || return known[m] = false
    src = bck_source(prog, m)
    world = get_inference_world(prog.interp)
    return known[m] = Base.any(x -> bck_has_rebound(x, src.code, world), src.code)
end
function bck_has_rebound(@nospecialize(x), code::Vector{Any}, world::UInt)
    isa(x, ReturnNode) && return isdefined(x, :val) && bck_has_rebound(x.val, code, world)
    isa(x, GotoIfNot) && return bck_has_rebound(x.cond, code, world)
    if isa(x, Expr)
        if isexpr(x, :call, 3) && isa(x.args[1], GlobalRef) && x.args[1].name === :getproperty && isa(x.args[3], QuoteNode) # `Module.name`
            t = bck_lowered_type(x.args[2], code, world)
            isa(t, Const) && isa(t.val, Module) && isa(x.args[3].value, Symbol) && bck_has_rebound(GlobalRef(t.val, x.args[3].value), code, world) && return true
        end
        for a in x.args
            bck_has_rebound(a, code, world) && return true
        end
        return false
    end
    isa(x, GlobalRef) && bck_is_base(x.mod) || return false
    b = convert(Core.Binding, x)
    return walk_binding_partition(b, lookup_binding_partition(world, b), world, false).first.min_world > BCK_OWN_WORLD[]
end
const BCK_WHY_REBOUND = "a name of Base that was bound again"

######################
# 2. Operations      #
######################

const OP_ALLOC   = 0x01
const OP_COPY    = 0x02
const OP_LOAD    = 0x03
const OP_STORE   = 0x04
const OP_READ    = 0x05
const OP_WRITE   = 0x06
const OP_CALL    = 0x07
const OP_SPAWN   = 0x08
const OP_JOIN    = 0x09
const OP_SEND    = 0x0a
const OP_RECV    = 0x0b
const OP_PRES    = 0x0c
const OP_PTR     = 0x0d
const OP_PACC    = 0x0e
const OP_UNPRES  = 0x0f
const OP_FIN     = 0x10
const OP_RELEASE = 0x11
const OP_GLOBAL  = 0x12 # dst = a shared constant
const OP_TOUCH   = 0x13 # not an operation: keeps `args` alive up to here, for the placement of hints
const OP_TAINT   = 0x14 # not an operation: something that is not understood has seen `args`

const M_BORROW = 0x01
const M_MUT    = 0x02
const M_MOVE   = 0x03
const M_FIN    = 0x04

const RET_NONE   = -1
const RET_SHARED = 0
const RET_NEW    = -2

const V_EXCEPTION = -1 # the caught exception
const V_GLOBAL    = -2 # a tracked value that is not in any region
const V_WILDPTR   = -3 # a pointer that we know nothing about
const V_SPLIT     = -4 # an immutable value that is represented by its parts, see `BckParts`

mutable struct BckOp
    kind::UInt8
    idx::Int            # the statement
    dst::Int            # 0 for none
    args::Vector{Int}
    fn                  # ::Union{Nothing,BckFn}
    a::Int              # offset, the number of the hint, or not 0 if a handler in the function that a model stands for may keep its arguments
    b::Int              # length
    w::Bool             # is it a write?
end

mutable struct BckBlock
    ops::Vector{BckOp}
    succs::Vector{Int}
    handler::Int
    term::UInt8         # 0: goto, 1: ret, 2: throw
    retv::Int
    retidx::Int
    usable::BitSet      # `U` at the start
    live::BitSet
    bb::Int             # set if this is the start of a basic block
end
BckBlock(handler::Int) = BckBlock(BckOp[], Int[], handler, 0x00, 0, 0, BitSet(), BitSet(), 0)

struct BckViolation
    rule::Symbol
    msg::String
    idx::Int
    other::Int          # another statement that has to do with it, or 0
end

struct BckHint
    id::Int
    var::Int
    after::Int          # the statement after which it goes, or 0
    before::Int         # else the one before which it goes, or 0
    bb::Int             # else at the start of this basic block (or edge target if `frombb != 0`)
    fin::Bool
    kind::UInt8         # one of the `HINT_` constants
    path::Vector{Int}   # the field of `var` that holds the array, or the object with finalizers
    frombb::Int         # if non-zero, place on the CFG edge `frombb -> bb`
end
BckHint(id::Int, var::Int, after::Int, before::Int, bb::Int, fin::Bool, kind::UInt8, path::Vector{Int}) =
    BckHint(id, var, after, before, bb, fin, kind, path, 0)

mutable struct BckFn
    const sig                   # with `role` and `number`, this makes the name, see `bck_fn_name`
    const number::Int           # position in `BckProgram.fns`
    const mi::Union{Nothing,MethodInstance}
    const role::Symbol          # :call, :spawn or :fin
    const status::Symbol        # :checked, :library, :model or :trusted
    const reason::String
    const argtypes::Vector{Any}
    const isva::Bool
    const annotated::Bool
    const caller                # ::Union{Nothing,BckFn}
    const calleridx::Int
    ir::Union{Nothing,IRCode}
    # variables
    parent::Vector{Int}
    pgroup::Vector{Int}         # of the root: the group of parameters it contains, or 0
    shared::Vector{Bool}
    token::Vector{Bool}
    ptrk::Vector{Int}           # -1 if it is not a pointer
    ptrn::Vector{Int}
    ssa::Vector{Int}            # where it is defined, minus the number for arguments
    params::Vector{Int}         # first the arguments, then the parts of those that are split
    const parts::Vector{Any}    # for each argument, `nothing` or `BckParts`
    const origin::Vector{Int}   # for each of `params`, the argument that it belongs to
    const partnames::Vector{Symbol}     # of those after the arguments
    const parttypes::Vector{Any}
    const constants::IdDict{Any,Int}    # shared literals and global constants
    vars::Vector{Int}           # for each statement
    blocks::Vector{BckBlock}
    # the signature
    group::Vector{Int}          # for each parameter, the first one in the same region; 0 if it is not tracked
    mode::Vector{UInt8}         # for each group, indexed by its first parameter
    ret::Int                    # RET_NONE, RET_SHARED, RET_NEW or a group
    created::Bool               # a new result was created in here
    tainted::Bool               # has violations or cannot be checked, here or in a callee
    fins::Bool                  # a new result may have finalizers
    keeps::Bool                 # registers a finalizer that may reach an array, here or in a callee
    waits::Bool                 # uses `recv`, `send`, `spawn`, `join`, or a `store` to a shared object
    unsteady::Bool              # a model of a function that relies on its container not being changed while it iterates
    violations::Vector{BckViolation}
    lints::Vector{BckViolation}
    hints::Vector{BckHint}
    done::Bool
    kept::Bool                  # see `BckShared`: everything is known, and nothing may be changed
    names::Vector{Symbol}
end

function BckFn(@nospecialize(sig), number::Int, mi::Union{Nothing,MethodInstance}, role::Symbol, status::Symbol, reason::String,
               argtypes::Vector{Any}, isva::Bool, annotated::Bool, caller, calleridx::Int)
    n = length(argtypes)
    fn = BckFn(sig, number, mi, role, status, reason, argtypes, isva, annotated, caller, calleridx, nothing,
        Int[], Int[], Bool[], Bool[], Int[], Int[], Int[], zeros_int(n), fill!(Vector{Any}(undef, n), nothing),
        Int[i for i = 1:n], Symbol[], Any[], IdDict{Any,Int}(), Int[], BckBlock[],
        zeros_int(n), fill!(Vector{UInt8}(undef, n), M_BORROW), RET_NONE, true, false, false, false, false, false,
        BckViolation[], BckViolation[], BckHint[], false, false, Symbol[])
    return fn
end
zeros_int(n::Int) = fill!(Vector{Int}(undef, n), 0)

# Edges for calls that inference did not resolve, but that were looked up in the method table: a new method for one of them has to invalidate
# each method that was compiled with what was found out with them. Each result that is kept has a record of its own, which leads to those of the
# results that it was made of.
struct BckRecord
    edges::Vector{Any}
    followed::IdSet{Any}        # the methods whose own edges are in there already
    uses::IdSet{BckRecord}
end
BckRecord() = BckRecord(Any[], IdSet{Any}(), IdSet{BckRecord}())

# What was found out about methods, and only depends on the world: every method of a program would find out the same again. See `bck_take_shared!`.
struct BckShared
    world::UInt
    codes::IdDict{MethodInstance,CodeInstance}  # what `BorrowInterpreter` has inferred: its own cache, since the one of the compiler is not for its results
    refused::IdDict{Any,Any}    # see `bck_not_closed`: signature => (reason, record)
    streams::IdDict{Any,Any}    # see `bck_streams_not_closed`
    ofstreams::BckRecord        # the record of all of these
    frames::IdDict{Any,Any}     # see `bck_frame`
    rebound::IdDict{Any,Any}    # see `bck_is_rebound`
    promises::IdDict{Any,Any}   # see `bck_promise`
    callees::IdDict{Any,Any}    # method instance => (BckFn, BckCaught, record, `fns` and `bykey` of the program), for methods with a signature that
                                # were checked for the compiler
    catches::IdDict{Any,Any}    # see `bck_catches`: what was asked => (answer, record), if the answer has nothing to do with the program
    inferred::IdDict{MethodInstance,Any}    # see `bck_inferred`: only for the two programs of one method
    answers::IdDict{Any,Any}    # see `bck_answer_record`: (key of an answer, whether the caller needs all of it) => the record
    keeping::RefValue{Any}      # see `bck_keep_answers!`: the methods that will have an answer, and the one that is looked at now
    # These two are only about the source of a method, which never changes. So they are good for all worlds
    metas::IdDict{Method,Any}   # see `bck_method_meta`
    sources::IdDict{Method,CodeInfo}    # see `bck_source`
end
BckShared(world::UInt, metas::IdDict{Method,Any}=IdDict{Method,Any}(), sources::IdDict{Method,CodeInfo}=IdDict{Method,CodeInfo}()) =
    BckShared(world, IdDict{MethodInstance,CodeInstance}(), IdDict{Any,Any}(), IdDict{Any,Any}(), BckRecord(), IdDict{Any,Any}(), IdDict{Any,Any}(), IdDict{Any,Any}(),
              IdDict{Any,Any}(), IdDict{Any,Any}(), IdDict{MethodInstance,Any}(), IdDict{Any,Any}(), RefValue{Any}(nothing), metas, sources)

struct BckProgram{I<:AbstractInterpreter}
    interp::I
    fns::Vector{BckFn}
    bykey::IdDict{Any,Any}      # (MethodInstance => role => BckFn), or trusted entries, or (BckFn => BckCaught)
    trusted::Vector{Any}        # what is taken for granted: (function or its name, signature type, reason or model)
    views::Vector{Tuple{Any,BckFn,Int}}     # use of a view of a `Vector`, whose type is given
    shrinks::Vector{Tuple{Any,Any}}         # calls that may shrink a `Vector`: (its type, function)
    shared::BckShared
    record::RefValue{BckRecord} # of what is found out now
    compiled::Bool              # is this for the compiler? Then callees that were checked already are taken from `shared`
end
BckProgram(interp::AbstractInterpreter, shared::BckShared=BckShared(get_inference_world(interp)), record::BckRecord=BckRecord(); compiled::Bool=false) =
    BckProgram{typeof(interp)}(interp, BckFn[], IdDict{Any,Any}(), Any[], Tuple{Any,BckFn,Int}[], Tuple{Any,Any}[],
                               shared, RefValue{BckRecord}(record), compiled)

function bck_use!(prog::BckProgram, record::BckRecord)
    record === prog.record[] || push!(prog.record[].uses, record)
    return nothing
end

bck_str(@nospecialize(xs...)) = Base.string(xs...)::String

function bck_newvar!(fn::BckFn, shared::Bool, ssa::Int; token::Bool=false, ptrk::Int=-1, ptrn::Int=0)
    push!(fn.parent, length(fn.parent) + 1)
    push!(fn.pgroup, 0)
    push!(fn.shared, shared)
    push!(fn.token, token)
    push!(fn.ptrk, ptrk)
    push!(fn.ptrn, ptrn)
    push!(fn.ssa, ssa)
    return length(fn.parent)
end

function bck_find(fn::BckFn, v::Int)
    p = fn.parent
    while p[v] != v
        p[v] = p[p[v]]
        v = p[v]
    end
    return v
end
bck_region(fn::BckFn, v::Int) = fn.shared[v] ? 0 : bck_find(fn, v)

function bck_violation!(fn::BckFn, rule::Symbol, idx::Int, msg::String, other::Int=0)
    for v in fn.violations
        v.rule === rule && v.idx == idx && v.msg == msg && return nothing
    end
    push!(fn.violations, BckViolation(rule, msg, idx, other))
    fn.tainted = true
    return nothing
end

# Returns whether anything changed
function bck_union!(fn::BckFn, a::Int, b::Int, idx::Int)
    (fn.shared[a] || fn.shared[b]) && return false
    a = bck_find(fn, a); b = bck_find(fn, b)
    a == b && return false
    ga, gb = fn.pgroup[a], fn.pgroup[b]
    if ga != 0 && gb != 0 && fn.annotated
        bck_violation!(fn, :signature, idx, bck_str("this links ", bck_argname(fn, ga), " with ", bck_argname(fn, gb),
            ", but the signature keeps them apart; declare `", bck_argname(fn, ga, false), "=into(", bck_argname(fn, gb, false),
            ")` or `", bck_argname(fn, gb, false), "=into(", bck_argname(fn, ga, false), ")`"))
    end
    # the group with the smaller number survives
    if gb != 0 && (ga == 0 || gb < ga)
        a, b = b, a
    end
    fn.parent[b] = a
    return true
end

### immutable values as a set of variables
#
# A closure that captures `a` and `b` refers to both, so one variable for it would link their regions for the whole
# method. An immutable value has no identity: a tuple, closure or generator that is only taken apart, called, or passed
# on, is represented by the variables of its fields instead, and a function that gets it has a parameter for each of them.
# Where it is needed as a whole, one variable is made of its parts with a `copy`.

struct BckParts
    type            # the type of the value
    fields::Vector{Any}     # for each field, a variable (0 if it holds no reference) or `BckParts`
end

function bck_splittable(@nospecialize t)
    isa(t, DataType) && isconcretetype(t) && !ismutabletype(t) && bck_kind(t) === BCK_TRACKED || return false
    n = t.name
    (n === Tuple.name || n === Base.Generator.body.body.name || n === Base.Iterators.Filter.body.body.name ||
        Base.startswith(Base.String(n.name), "#")) || return false
    return 1 <= fieldcount(t) <= 16 && bck_count_parts(t) >= 2
end
function bck_count_parts(@nospecialize(t), depth::Int=0)
    c = 0
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        bck_kind(ft) === BCK_PLAIN && continue
        c += depth < 4 && bck_splittable(ft) ? bck_count_parts(ft, depth + 1) : 1
    end
    return c
end

bck_each_part(f, x::BckParts) = (for y in x.fields; bck_each_part(f, y); end; nothing)
bck_each_part(f, v::Int) = (v == 0 || f(v); nothing)

# Parameters for the parts of argument `i`
function bck_split_param!(fn::BckFn, i::Int, @nospecialize(t))
    fields = Any[]
    for k = 1:fieldcount(t)
        ft = fieldtype(t, k)
        kind = bck_kind(ft)
        if kind === BCK_PLAIN
            push!(fields, 0)
        elseif bck_splittable(ft)
            push!(fields, bck_split_param!(fn, i, ft))
        else
            j = length(fn.params) + 1
            v = bck_newvar!(fn, kind === BCK_SHARED, -j)
            push!(fn.params, v)
            push!(fn.origin, i)
            push!(fn.partnames, fieldname(t, k) isa Symbol ? fieldname(t, k)::Symbol : Symbol(""))
            push!(fn.parttypes, ft)
            push!(fn.group, kind === BCK_SHARED ? 0 : j)
            push!(fn.mode, M_BORROW)
            push!(fields, v)
        end
    end
    return BckParts(t, fields)
end

### signatures of methods

struct BckMeta
    parts::Vector{Any}      # name, mode, name, mode, ... as written by `@own`
    names::Vector{Symbol}
end

# The code of a method as it was lowered, which is only for reading. Unpacking it takes time, and many ask for the same methods of Base.
function bck_source(prog::BckProgram, m::Method)
    isa(m.source, CodeInfo) && return m.source::CodeInfo
    src = get(prog.shared.sources, m, nothing)
    src === nothing || return src::CodeInfo
    return prog.shared.sources[m] = _uncompressed_ir(m)
end

function bck_method_meta(prog::BckProgram, m::Method)
    r = get(prog.shared.metas, m, missing)
    r === missing || return r
    r = nothing
    if isdefined(m, :source)
        src = bck_source(prog, m)
        for stmt in src.code
            if isexpr(stmt, :meta) && length(stmt.args) >= 1 && stmt.args[1] === :own
                r = BckMeta(stmt.args[2:end], src.slotnames)
                break
            end
        end
    end
    prog.shared.metas[m] = r
    return r
end

# The calls of a method. The edges of one with a signature are not only calls, but also all that the checker has looked up (`bck_add_lookups!`).
function bck_call_edges(prog::BckProgram, m::Method, mi::MethodInstance, ci::CodeInstance)
    if bck_method_meta(prog, m) !== nothing && get(prog.interp.codes, mi, nothing) !== ci
        frame = bck_frame(prog, mi)
        frame === nothing || return materialize_inference_edges(frame.edges)
    end
    return ci.edges
end

# Apply `@own` to the parameters: sets `group`, `mode` and `ret`
function bck_apply_meta!(fn::BckFn, meta::BckMeta, @nospecialize(rt))
    parts = meta.parts
    n = length(fn.argtypes)
    m = (fn.mi::MethodInstance).def::Method
    declared = bck_param_types(m.sig, m)
    argnum(@nospecialize name) = begin
        for i = 1:min(n, length(meta.names))
            meta.names[i] === name && return i
        end
        # The called object, if no argument has this name. The body of a method with keywords is a function of its own. It gets the
        # keywords first, and then the object with the other arguments.
        return name !== :self ? 0 : m.nkw > 0 ? Int(m.nkw) + 2 : 1
    end
    # Whether an argument has a reference may depend on type parameters, and then its mode has no effect. But if it never has one, then
    # something else was meant.
    needless(i::Int) = fn.group[i] == 0 && bck_kind(declared[i]) !== BCK_TRACKED && !(declared[i] <: Ptr)
    into = zeros_int(n)
    ret = RET_NEW
    for k = 1:2:(length(parts) - 1)
        name, mode = parts[k], parts[k+1]
        isa(name, QuoteNode) && (name = name.value)
        isa(mode, QuoteNode) && (mode = mode.value)
        if name === :trusted
            continue
        elseif name === :ret
            if mode === :static
                ret = RET_SHARED
            elseif mode !== :fresh
                ret = argnum(mode)
                ret == 0 && (bck_violation!(fn, :signature, 0, bck_str("`ret=:", mode, "` names no argument of the method")); ret = RET_NEW)
            end
            continue
        end
        i = argnum(name)
        if i == 0
            bck_violation!(fn, :signature, 0, bck_str("`", name, "` is not an argument of the method"))
        elseif needless(i)
            bck_violation!(fn, :signature, 0, bck_str("`", name, "` has the type `", declared[i], "`, and never refers to anything that a mode applies to"))
        elseif mode === :borrow || mode === :mut || mode === :move
            fn.mode[i] = mode === :borrow ? M_BORROW : mode === :mut ? M_MUT : M_MOVE
        else
            s = Base.String(mode::Symbol)
            j = Base.startswith(s, "into ") ? argnum(Symbol(s[6:end])) : 0
            j == 0 && (bck_violation!(fn, :signature, 0, bck_str("`", name, "=", mode, "` is not a mode, or names no argument")); continue)
            into[i] = j
        end
    end
    # The body of a closure with keywords is another closure, which has the captured variables as well
    if m.nkw > 0 && fn.group[1] != 0
        obj = Int(m.nkw) + 2
        for k = 1:length(parts)
            name = parts[k]
            isa(name, QuoteNode) && (name = name.value)
            (name === :self || name === Symbol("into self")) && argnum(:self) == obj || continue
            fn.group[obj] == 0 && break
            fn.mode[1] = max(fn.mode[1], fn.mode[obj])
            fn.group[obj] = 1
            break
        end
    end
    # `into`: merge the groups, the stronger mode wins
    for i = 1:n
        into[i] == 0 && continue
        gi, gj = fn.group[i], fn.group[into[i]]
        (gi == 0 || gi == gj) && continue
        if gj == 0
            bck_violation!(fn, :signature, 0, bck_str(bck_argname(fn, i), " cannot be linked with a `", fn.argtypes[into[i]],
                "`, which has no tracked reference"))
            continue
        end
        lo, hi = min(gi, gj), max(gi, gj)
        fn.mode[lo] = max(fn.mode[lo], fn.mode[hi], M_MUT)
        for k = 1:n
            fn.group[k] == hi && (fn.group[k] = lo)
        end
    end
    k = bck_kind(rt)
    if k === BCK_PLAIN
        fn.ret = RET_NONE
    elseif k === BCK_SHARED
        fn.ret = RET_SHARED
    elseif ret > 0 && fn.group[ret] == 0
        bck_violation!(fn, :signature, 0, bck_str("the result of type `", rt, "` cannot be in the region of a `", fn.argtypes[ret],
            "`, which has no tracked reference"))
        fn.ret = RET_NEW
    elseif ret > 0
        fn.ret = fn.group[ret]
    elseif ret == RET_SHARED
        bck_violation!(fn, :signature, 0, bck_str("the result of type `", rt, "` is not immutable, so `ret=:static` cannot be true"))
        fn.ret = RET_NEW
    else
        fn.ret = RET_NEW
    end
    return nothing
end

bck_trusted_reason(meta::BckMeta) = begin
    for k = 1:2:(length(meta.parts) - 1)
        name = meta.parts[k]
        (name === :trusted || (isa(name, QuoteNode) && name.value === :trusted)) || continue
        r = meta.parts[k+1]
        return bck_str(isa(r, QuoteNode) ? r.value : r)
    end
    return ""
end

### callees

bck_param_types(mi::MethodInstance) = bck_param_types(mi.specTypes, mi.def::Method)
function bck_param_types(@nospecialize(sig), m::Method)
    ps = (unwrap_unionall(sig)::DataType).parameters
    n = Int(m.nargs)
    ts = Vector{Any}(undef, n)
    for i = 1:n
        if i == n && m.isva
            rest = Any[ps[k] for k = n:length(ps)]
            ts[i] = rewrap_unionall(Tuple{rest...}, sig)
        else
            p = i <= length(ps) ? ps[i] : ps[end]
            ts[i] = rewrap_unionall(unwrapva(p), sig)
        end
    end
    return ts
end

function bck_is_ctor(m::Method)
    t = unwrap_unionall(m.sig)
    isa(t, DataType) && length(t.parameters) >= 1 || return false
    p = unwrap_unionall(t.parameters[1])
    isa(p, TypeVar) && (p = p.ub)
    return isa(p, Type) && p <: Type
end

# Closures, anonymous functions and the methods that lowering generates for keyword and default arguments
function bck_is_generated(m::Method)
    s = Base.String(m.name)
    Base.startswith(s, "#") && return true
    t = unwrap_unionall(m.sig)
    if isa(t, DataType) && length(t.parameters) >= 1
        p = unwrap_unionall(t.parameters[1])
        p === typeof(Core.kwcall) && return true
        isa(p, DataType) && Base.startswith(Base.String(p.name.name), "#") && !issingletontype(p) && return true
    end
    return false
end

# Lowering splits a function with keywords. The body, which has the signature, is a function `b` with the keywords as its first arguments. Calls
# without keywords go to a method that only does `return b(defaults..., self, args...)`. Is `m` that method for a `b` with a signature?
# Then it is checked like other code that lowering makes, as it was not written by anybody.
# (A local function with keywords is in a `Box`, so calls of it are not resolved anyway.)
function bck_is_keywordless(prog::BckProgram, m::Method)
    isdefined(m, :source) && !isdefined(m, :generator) || return false
    src = bck_source(prog, m)
    ret = nothing
    for stmt in src.code
        isa(stmt, ReturnNode) || continue
        ret === nothing && isdefined(stmt, :val) || return false # a single one
        ret = stmt.val
    end
    follow(@nospecialize x) = isa(x, SSAValue) ? src.code[x.id] : x
    call = follow(ret)
    isexpr(call, :call) || return false
    # in the world of the program, not in that of the checker
    value(@nospecialize x) = (t = bck_lowered_type(x, src.code, get_inference_world(prog.interp)); isa(t, Const) ? t.val : nothing)
    args = call.args
    if value(args[1]) === Core._apply_iterate
        # `_apply_iterate(iterate, b, tuple(defaults..., self, args...), varargs)`
        m.isva && length(args) == 5 && value(args[2]) === Base.iterate || return false
        front = follow(args[4])
        isexpr(front, :call) && value(front.args[1]) === Core.tuple || return false
        args = Any[args[3], front.args[2:end]..., args[5]]
    elseif m.isva
        return false
    end
    b = value(args[1])
    b === nothing && return false
    r = findall(Tuple{Core.Typeof(b),Vararg{Any}}, method_table(prog.interp); limit=1)
    (r === nothing || length(r.matches) != 1) && return false
    o = r.matches[1].method
    nkw = Int(o.nkw)
    nkw > 0 && o.module === m.module && o.file === m.file && o.line == m.line && o.isva == m.isva || return false
    length(args) == o.nargs == 1 + nkw + m.nargs || return false
    for i = 1:Int(m.nargs)
        follow(args[1 + nkw + i]) === SlotNumber(i) || follow(args[1 + nkw + i]) === Argument(i) || return false
    end
    return bck_method_meta(prog, o) !== nothing
end

# A method that lowering made for default arguments does not get the signature
function bck_is_default(prog::BckProgram, m::Method)
    t = unwrap_unionall(m.sig)::DataType
    r = findall(rewrap_unionall(Tuple{t.parameters[1],Vararg{Any}}, m.sig), method_table(prog.interp); limit=-1)
    r === nothing && return false
    for match in r
        o = match.method
        o !== m && o.file === m.file && o.line == m.line && o.nargs > m.nargs &&
            (bck_method_meta(prog, o) !== nothing || bck_is_keywordless(prog, o)) && return true
    end
    return false
end

# For messages. It is only made on demand, because printing types takes longer than all of the analysis.
function bck_fn_name(fn::BckFn)
    s = bck_str(fn.sig)
    fn.role === :call || (s = bck_str(fn.role, "_", s))
    s = bck_str(Base.join(Base.split(s), "_"))
    return bck_str(s, "#", fn.number)
end

function bck_init_params!(fn::BckFn, split::BitSet=BitSet())
    for i = 1:length(fn.argtypes)
        t = widenconst(fn.argtypes[i])
        if i in split
            fn.parts[i] = bck_split_param!(fn, i, t)
            continue
        end
        k = bck_kind(t)
        if t !== Bottom && t <: Ptr
            # `N`: a `Ptr{T}` argument is good for one `T`
            u = unwrap_unionall(t)
            T = isa(u, DataType) ? u.parameters[1] : Any
            nb = isa(T, DataType) && isbitstype(T) ? Core.sizeof(T) : 0
            fn.params[i] = bck_newvar!(fn, false, -i; ptrk=0, ptrn=nb)
            fn.group[i] = i
        elseif k !== BCK_PLAIN
            fn.params[i] = bck_newvar!(fn, k === BCK_SHARED, -i)
            fn.group[i] = k === BCK_SHARED ? 0 : i
        end
    end
end

# After the groups are known
function bck_link_params!(fn::BckFn)
    for i = 1:length(fn.params)
        g = fn.group[i]
        g == 0 && continue
        g == i || (fn.parent[bck_find(fn, fn.params[i])] = bck_find(fn, fn.params[g]))
    end
    for i = 1:length(fn.params)
        g = fn.group[i]
        g == i && (fn.pgroup[bck_find(fn, fn.params[i])] = g)
    end
    return nothing
end

function bck_callee!(prog::BckProgram, mi::MethodInstance, role::Symbol, caller, idx::Int; model::Bool=false, split::BitSet=BitSet())
    byrole = get(prog.bykey, mi, nothing)
    if byrole === nothing
        byrole = prog.bykey[mi] = IdDict{Any,Any}()
    end
    key = role
    if !isempty(split)
        key = Symbol(role, "_split_", Base.join(split, "_"))
    end
    r = get(byrole::IdDict{Any,Any}, key, nothing)
    r === nothing || return r::BckFn
    if prog.compiled && key === :call && caller !== nothing && haskey(prog.shared.callees, mi)
        fn, caught, record, _, _ = prog.shared.callees[mi]::SimpleVector
        bck_use!(prog, record::BckRecord)
        prog.bykey[fn] = caught
        push!(prog.fns, fn::BckFn)
        return byrole[key] = fn::BckFn
    end
    m = mi.def::Method
    meta = bck_method_meta(prog, m)
    status = model ? :model : meta !== nothing ? :checked : bck_is_base(m) ? :library : :checked
    reason = ""
    if meta !== nothing
        reason = bck_trusted_reason(meta)
        # With a promise, inference may remove a call of a trusted function, and what it does with it. Then `bck_extract!` refuses it.
        reason == "" || !bck_is_base(m) && bck_has_override(prog, m) || (status = :trusted)
    end
    annotated = meta !== nothing && role === :call
    # The real functions behind these models allocate the result or check the length only once. (`foreach` does not.)
    unsteady = m.module === Base && (m.name === :_model_map || m.name === :_model_sum || m.name === :_model_test || m.name === :_model_anyall ||
                                     m.name === :_model_filter || m.name === :_model_sort!) && m.nargs >= 3
    fn = BckFn(mi.specTypes, length(prog.fns) + 1, mi, role, status, reason, bck_param_types(mi), m.isva,
               annotated, caller, idx)
    fn.unsteady = unsteady
    byrole[key] = fn
    push!(prog.fns, fn)
    bck_init_params!(fn, split)
    if role !== :call
        for i = 1:length(fn.mode)
            fn.mode[i] = role === :spawn ? M_MOVE : M_FIN
        end
    end
    if meta === nothing && status === :checked && !model && role === :call && !bck_is_generated(m) && !bck_is_ctor(m) && !bck_is_default(prog, m) &&
       !bck_is_keywordless(prog, m)
        bck_violation!(fn, :unsupported, 0, bck_str("`", m.name, "` has no signature; define it with `@borrowck` or `@own`"))
    end
    if status === :trusted
        rt = bck_return_type(prog, mi)
        bck_apply_meta!(fn, meta::BckMeta, rt)
        bck_link_params!(fn)
        fn.fins = fn.ret == RET_NEW && bck_is_finalized(rt)
        fn.done = true
        # Those of Base were written for what Base does with their arguments, not for a method of others for `sizeof` or `getproperty`
        why = bck_is_base(m) ? bck_not_closed(prog, mi.specTypes, false) : bck_calls_override(prog, mi)
        why === nothing || bck_violation!(fn, :unsupported, 0, why)
        push!(prog.trusted, (m.name, mi.specTypes, reason))
    end
    return fn
end

function bck_return_type(prog::BckProgram, mi::MethodInstance)
    frame = bck_frame(prog, mi)
    frame === nothing && return Any
    return widenconst(ignorelimited(frame.result.result))
end

### methods of others
#
# Code of Base may call functions for which somebody else defined methods, for a type of element or a function to broadcast. What the
# table says of it holds only if such a method cannot get hold of an array, and does not bring one in. So everything that the function
# can call has to be known:
#
# * Every call in it was resolved by inference. Such a call has an edge to each method that it may reach, also to those of others,
#   and a method that is defined later invalidates the caller.
# * There is no edge for a call that was not resolved, for example because more than three methods match, and a later definition changes
#   nothing. If there are not many methods for the types at this call, they are looked up in the method table, which is recorded as an
#   edge, and each of them is followed. Otherwise the call counts as one that reaches a method of others.
# * Each method that is reached is one of Julia itself, or a function that was given as an argument, which is checked as a call, or a
#   call of `convert` which is checked as one, see `bck_converts`. What it does is of no interest: a method of others that looks
#   harmless could be on this path for a reason that is not seen here.
# * `stdout` and `stderr` are taken to be streams of Julia itself, see `bck_streams`.
#
# All of this is about the code as it was inferred, which is what runs, or what it was inlined from.

# The start of the messages for these cases. They can be counted, to find out which ones are worth a proof.
const BCK_WHY_UNKNOWN    = "code of Base that is not known"
const BCK_WHY_UNRESOLVED = "unresolved call in Base"
const BCK_WHY_OTHERS     = "method of others in Base"

# The result of inference for a method, or `nothing`. Many calls lead to the same methods of Base, so it is kept. It is only for reading:
# who runs passes on the code has to infer it again.
function bck_frame(prog::BckProgram, mi::MethodInstance)
    known = prog.shared.frames
    haskey(known, mi) && return known[mi]::Union{Nothing,InferenceState}
    return known[mi] = typeinf_frame(prog.interp, mi, false)
end

# A `MethodInstance` or `CodeInstance` that a function can get to.
# `looked`: it was looked up in the method table here, so the caller has no edge that leads to it.
# `refined`: inference has resolved everything in the code that calls it. If there is a call in this method that is not resolved for all
# its arguments, then it is for those at hand, and the edges of the caller have what it calls then.
struct BckReached
    code
    looked::Bool
    refined::Bool
end

"""
    bck_not_closed(prog, tt, called, converts=Any[]) -> Union{Nothing,String}

Why a call with the signature `tt` of a function of Base might get to a method of others that was not checked, or `nothing` if it cannot.
With `called`, the functions in the arguments were checked, as a call of each of them. Calls with the signatures `converts` were as well.
"""
function bck_not_closed(prog::BckProgram, @nospecialize(tt), called::Bool, converts::Vector{Any}=Any[])
    known = prog.shared.refused
    key = Tuple{Val{(called, !isempty(converts))},tt}
    if !haskey(known, key)
        caller, record = prog.record[], BckRecord()
        prog.record[] = record
        r = _bck_not_closed(prog, tt, called, converts)
        prog.record[] = caller
        known[key] = Core.svec(r, record)
        r === nothing || BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(tt, r))
    end
    r, record = known[key]::SimpleVector
    bck_use!(prog, record::BckRecord)
    return r::Union{Nothing,String}
end
function _bck_not_closed(prog::BckProgram, @nospecialize(tt), called::Bool, converts::Vector{Any})
    ps = (unwrap_unionall(tt)::DataType).parameters
    if contains_is(ps, IO)
        why = bck_streams_not_closed(prog, tt)
        why === nothing || return why
    end
    r = bck_findall(prog, tt, 16)
    r === nothing && return bck_str(BCK_WHY_UNKNOWN, ": too many methods match ", tt)
    given = called ? bck_given_functions(ps) : Any[]
    # In `g(x, y) for x in xs for y in ys` the functions are results of a function. The model iterates over the same object.
    flattens = called && Base.any(bck_is_flatten, ps)
    later = Pair{Any,String}[] # methods of others that may turn out to be functions that were given
    seen = IdSet{Any}()
    todo = BckReached[]
    for match in r
        bck_is_base(match.method) || return bck_str(BCK_WHY_OTHERS, ": ", match.spec_types, " in ", match.method.module)
        contains_is(ps, IO) && continue # done above
        push!(todo, BckReached(specialize_method(match), false, false))
    end
    why = bck_follow_all!(prog, tt, todo, seen, later, given, converts, flattens, false)
    why === nothing || return why
    for (sig, why) in later
        bck_is_given(given, sig) || return why
    end
    return nothing
end

# Follow everything that these methods can get to. `streams` is for output to `stdout`, which can reach more of them.
function bck_follow_all!(prog::BckProgram, @nospecialize(tt), todo::Vector{BckReached}, seen::IdSet{Any}, later::Vector{Pair{Any,String}},
                         given::Vector{Any}, converts::Vector{Any}, flattens::Bool, streams::Bool)
    followed = prog.record[].followed
    while !isempty(todo)
        (; code, looked, refined) = pop!(todo)
        mi = isa(code, CodeInstance) ? get_ci_mi(code) : code::MethodInstance
        mi in seen && continue
        length(seen) > (streams ? 10000 : 1000) && return bck_str(BCK_WHY_UNKNOWN, ": ", tt, " can reach too many methods")
        m = mi.def
        isa(m, Method) || return bck_str(BCK_WHY_UNKNOWN, ": ", tt)
        if !bck_is_base(m)
            if bck_is_given(given, mi.specTypes)
                flattens && bck_given_functions!(given, bck_result_type(prog, code))
            elseif !Base.any(c -> mi.specTypes <: c, converts)
                push!(later, Pair{Any,String}(mi.specTypes, bck_str(BCK_WHY_OTHERS, ": ", mi.specTypes, " in ", m.module)))
            end
            push!(seen, mi)
            continue
        end
        ci = isa(code, CodeInstance) ? code : get(code_cache(prog.interp), mi, nothing)
        # (Code that was valid before anything else was loaded has the constants of that time.)
        isa(ci, CodeInstance) && ci.min_world <= BCK_OWN_WORLD[] || !bck_is_rebound(prog, m) || return bck_str(BCK_WHY_REBOUND, ": in `", m.name, "`")
        # Is there native code? Then an edge to it is enough, since it has edges itself.
        looked &= !isa(ci, CodeInstance) || get(prog.interp.codes, mi, nothing) === ci
        if !streams && bck_is_answered(prog, mi)
            push!(seen, mi)
            bck_use_answer!(prog, mi, looked)
            continue
        end
        if isa(ci, CodeInstance) && isdefined(ci, :edges)
            if bck_all_resolved(decode_effects(ci.ipo_purity_bits))
                push!(seen, mi)
                edges = bck_call_edges(prog, m, mi, ci)
                looked && !(mi in followed) && bck_follow!(prog, mi, edges)
                # The range of worlds covers everything that it calls. If it starts before anything else was loaded, then there are only
                # methods of Julia itself.
                ci.min_world <= BCK_OWN_WORLD[] && !streams && continue
                bck_push_edges!(todo, prog, edges, looked) || return bck_str(BCK_WHY_UNKNOWN, ": in the edges of `", m.name, "`")
                continue
            elseif refined
                continue
            end
        end
        # The task of the scheduler. It has nothing of the program, except for the tasks that it switches to. Only if it fails, it prints its
        # own error to `stderr`.
        m.name === :wait_forever && m.module === Base && continue
        frame = bck_frame(prog, mi)
        frame === nothing && return bck_str(BCK_WHY_UNKNOWN, ": ", mi.specTypes, " cannot be inferred")
        refined && !bck_all_resolved(frame.result.ipo_effects) && continue
        push!(seen, mi)
        sigs = Any[]
        why = bck_calls!(todo, sigs, prog, frame, given, looked)
        why === nothing || return bck_str(BCK_WHY_UNRESOLVED, ": `", m.name, "` calls ", why, ", which may be a method of others")
        for sig in sigs
            if contains_is(sig.parameters, IO)
                why = bck_streams_not_closed(prog, sig)
                why === nothing || return why
                continue
            end
            ms = bck_lookup!(prog, sig)
            bck_all_found(prog, sig, ms, true) || return bck_str(BCK_WHY_UNRESOLVED, ": `", m.name, "` calls ", sig, ", which may be a method of others")
            for match in ms
                bck_is_base(match.method) || return bck_str(BCK_WHY_OTHERS, ": ", match.method.sig, " in ", match.method.module,
                                                            ", for the unresolved call ", sig, " in `", m.name, "`")
                push!(todo, BckReached(specialize_method(match), true, false))
            end
        end
        looked && !(mi in followed) && bck_follow!(prog, mi, materialize_inference_edges(frame.edges))
    end
    return nothing
end

### answers that are kept in the system image
#
# Most of the time of a check goes to functions of Base: they are inferred once more, to find the calls that are not resolved. The answer is the same
# for each program, until somebody defines a method or a constant that matters for it. So the answers for what many programs use are found when
# the system image is built, see `bck_keep_answers!`, and only good ones are kept: nothing that the function can get to is a method of others, no
# matter what it was given.
#
# What an answer relies on are the same edges that a method gets which was checked. They are the edges of a `CodeInstance`, so that the runtime ends its
# range of worlds when one of them changes. It belongs to a method that is never called, `BckAnswers.answer`, so this has no effect on native code.
# An answer has only the edges of one method, and one to each answer that it relies on.

struct BckAnswer
    # What a caller has to rely on: edges, and other answers, each as its key and whether all of it is needed. First for a caller that has an edge to this
    # method, and then for others, which need all the edges of the `CodeInstance`.
    edges::Vector{Any}
    uses::Vector{Any}
    alluses::Vector{Any}
    handlers::UInt8     # see `bck_catches`: what is known about the handlers in there
    closed::Bool        # is this an answer for `bck_not_closed`? If not, then it is only about handlers
    rt::Any             # the type of the result
end
const ANSWER_QUIET   = 0x01 # no handler in there can keep an exception, if the search looks at what may get an object, whatever object that is
const ANSWER_ALL     = 0x02 # the same if it looks at everything
const ANSWER_HANDLER = 0x04 # there is a handler
const ANSWER_SKIPPED = 0x08 # there is a call that is not resolved, before an error
# Method instance, or signature with a stream that is not known, see `bck_streams_not_closed` => code instance with the answer. There is one for all of
# these signatures, also as `IO`, and `BckAnswers` => one for all names. This is only written for the system image
const BCK_ANSWERS = IdDict{Any,CodeInstance}()
const BCK_USE_ANSWERS = RefValue{Bool}(true)    # for tests
# In a module of its own, since the runtime does not use edges for names of the module that a method belongs to
baremodule BckAnswers
    answer(key) = nothing
end

function bck_known_answer(prog::BckProgram, @nospecialize key)
    BCK_USE_ANSWERS[] || return nothing
    ci = get(BCK_ANSWERS, key, nothing)
    ci === nothing && return nothing
    world = get_inference_world(prog.interp)
    return bck_holds_in(ci, world) && bck_holds_in(BCK_ANSWERS[BckAnswers], world) ? ci : nothing
end
function bck_is_answered(prog::BckProgram, mi::MethodInstance)
    keeping = prog.shared.keeping[]
    keeping === nothing || return mi in (keeping[1]::IdSet{Any}) && mi !== keeping[2]
    ci = bck_known_answer(prog, mi)
    return ci !== nothing && bck_answer(ci).closed
end
bck_answer(ci::CodeInstance) = ci.analysis_results::BckAnswer
bck_holds_in(ci::Core.CodeInstance, world::UInt) = ci.min_world <= world <= ci.max_world

# All global names in the lowered code of a method. There is no edge for most of them: the runtime looks for a name in the code of all methods
# when it is bound again. See `bck_is_rebound`, which does not have to be asked for an answer.
function bck_bindings!(names::IdSet{Any}, @nospecialize(x), code::Vector{Any}, world::UInt)
    isa(x, ReturnNode) && return isdefined(x, :val) ? bck_bindings!(names, x.val, code, world) : nothing
    isa(x, GotoIfNot) && return bck_bindings!(names, x.cond, code, world)
    if isa(x, Expr)
        if isexpr(x, :call, 3) && isa(x.args[1], GlobalRef) && x.args[1].name === :getproperty && isa(x.args[3], QuoteNode) # `Module.name`
            t = bck_lowered_type(x.args[2], code, world)
            isa(t, Const) && isa(t.val, Module) && isa(x.args[3].value, Symbol) && bck_bindings!(names, GlobalRef(t.val, x.args[3].value), code, world)
        end
        for a in x.args
            bck_bindings!(names, a, code, world)
        end
    elseif isa(x, GlobalRef)
        push!(names, convert(Core.Binding, x))
    end
    return nothing
end

# Rely on the answer for `key`. `looked`: the caller has no edge to this method
bck_use_answer!(prog::BckProgram, @nospecialize(key), looked::Bool) = bck_use!(prog, bck_answer_record(prog, key, looked))
function bck_answer_record(prog::BckProgram, @nospecialize(key), looked::Bool)
    known = prog.shared.answers
    id = Core.svec(key, looked)
    record = get(known, id, nothing)
    record === nothing || return record::BckRecord
    record = known[id] = BckRecord()
    ci = BCK_ANSWERS[key]
    answer = bck_answer(ci)
    bck_copy_edges!(record.edges, record.followed, looked ? ci.edges : answer.edges)
    empty!(record.followed)
    uses = looked ? answer.alluses : answer.uses
    for i = 1:2:length(uses)
        push!(record.uses, bck_answer_record(prog, uses[i], uses[i+1]::Bool))
    end
    return record
end

# Find answers for these signatures, and for all methods that they lead to which need one. Called once, when the system image is built
const BCK_LONG_SEARCH = 20  # for a method that is resolved, there is only an answer about handlers, if as many methods have to be looked at
function bck_keep_answers!(sigs::Vector{Any}, world::UInt)
    shared = BckShared(world)
    prog = BckProgram(BorrowInterpreter(shared), shared)
    roots = IdSet{MethodInstance}()
    for sig in sigs
        ms = findall(sig, method_table(prog.interp); limit=16)
        ms === nothing && continue
        for match in ms
            bck_is_base(match.method) && push!(roots, specialize_method(match))
        end
    end
    closed(mi::MethodInstance, looked::Bool, seen::IdSet{Any}) = begin
        prog.record[] = BckRecord()
        later = Pair{Any,String}[]
        why = bck_follow_all!(prog, mi.specTypes, BckReached[BckReached(mi, looked, false)], seen, later, Any[], Any[], false, false)
        (why === nothing && isempty(later), prog.record[])
    end
    BCK_USE_ANSWERS[] = false
    found = IdSet{Any}()
    for mi in roots
        seen = IdSet{Any}()
        mi in found || closed(mi, true, seen)[1] || continue
        for x in seen
            haskey(shared.frames, x) && push!(found, x) # else it was resolved, and nothing has to be found out again
        end
    end
    # Each of them as it is, with the others as known. Their records are empty, and stand for an edge to the answer. Output to `stdout` has one record
    # for all.
    known = shared.answers
    stands = IdDict{BckRecord,Any}(shared.ofstreams => Core.svec(IO, true))
    for mi in found, looked in (false, true)
        id = Core.svec(mi, looked)
        empty_ = known[id] = BckRecord()
        stands[empty_] = id
    end
    alone = IdDict{Any,Any}()
    for mi in found
        shared.keeping[] = (found, mi)
        ok1, record = closed(mi, false, IdSet{Any}())
        ok2, full = closed(mi, true, IdSet{Any}())
        ok1 && ok2 || error("borrowck: an answer is not as it was")
        alone[mi] = (record, full)
    end
    shared.keeping[] = nothing
    for mi in found
        record, full = alone[mi]::Tuple{BckRecord,BckRecord}
        # what `full` has an edge to already, also through other answers
        todo = Any[mi]
        while !isempty(todo)
            r = (alone[pop!(todo)]::Tuple{BckRecord,BckRecord})[2]
            for u in r.uses
                x = get(stands, u, nothing)
                (x === nothing || x[1] === IO || x[1] in full.followed) && continue
                push!(full.followed, x[1])
                push!(todo, x[1])
            end
        end
        prog.record[] = BckRecord()
        flags, _ = bck_handlers_of(prog, mi, full)
        push!(full.edges, mi) # If there is native code, then only this leads to what it relies on
        push!(full.uses, prog.record[])
        push!(record.uses, prog.record[])
        bck_keep_answer!(prog, mi, stands, record, full, flags, true, bck_return_type(prog, mi))
    end
    native = InternalCodeCache(nothing, WorldRange(world))
    for mi in roots
        ci = get(native, mi, nothing)
        (ci === nothing || mi in found || !isdefined(ci, :rettype)) && continue
        prog.record[], full = BckRecord(), BckRecord()
        flags, n = bck_handlers_of(prog, mi, full)
        (flags & (ANSWER_QUIET | ANSWER_ALL) == 0x00 || n < BCK_LONG_SEARCH) && continue
        push!(full.edges, mi)
        push!(full.uses, prog.record[])
        bck_keep_answer!(prog, mi, stands, prog.record[], full, flags, false, ci.rettype)
    end
    delete!(stands, shared.ofstreams)
    bck_keep_answer!(prog, IO, stands, BckRecord(), shared.ofstreams, 0x00, true, Any)
    for (tt, why) in shared.streams
        why === nothing && (BCK_ANSWERS[tt] = BCK_ANSWERS[IO])
    end
    names = IdSet{Any}()
    for (mi, _) in shared.frames
        m = mi.def::Method
        isdefined(m, :source) || continue
        code = bck_source(prog, m).code
        for x in code
            bck_bindings!(names, x, code, world)
        end
    end
    bck_keep_answer!(prog, BckAnswers, stands, BckRecord(), BckRecord(Any[names...], IdSet{Any}(), IdSet{BckRecord}()), 0x00, false, Any)
    BCK_USE_ANSWERS[] = true
    return length(BCK_ANSWERS)
end
function bck_keep_answer!(prog::BckProgram, @nospecialize(key), stands::IdDict{BckRecord,Any}, record::BckRecord, full::BckRecord, flags::UInt8, closed::Bool,
                          @nospecialize(rt))
    # The edges of a record and those that it uses, each one once. Those that stand for an answer are collected in `uses`
    function collect_(r::BckRecord)
        own, others, done = Any[], Any[], IdSet{Any}()
        seen, todo = IdSet{BckRecord}(), BckRecord[r]
        while !isempty(todo)
            r = pop!(todo)
            r in seen && continue
            push!(seen, r)
            x = get(stands, r, nothing)
            x === nothing || (push!(others, x[1], x[2]); continue)
            bck_copy_edges!(own, done, r.edges)
            for u in r.uses
                push!(todo, u)
            end
        end
        return own, others
    end
    world = get_inference_world(prog.interp)
    edges, uses = collect_(record)
    all_, alluses = collect_(full)
    # The native code itself, and not only its method, so that it stays in the system image, with its own edges
    native = InternalCodeCache(nothing, WorldRange(world))
    for i = 1:length(all_)
        e = all_[i]
        isa(e, MethodInstance) && (all_[i] = get(native, e, e))
    end
    for i = 1:2:length(alluses)
        push!(all_, bck_answer_instance(prog, alluses[i]))
    end
    forward = Core.svec(all_...)
    ci = CodeInstance(bck_answer_instance(prog, key), :borrowck, Nothing, Any, nothing, nothing, Int32(0), world, typemax(UInt), zero(UInt32),
                      BckAnswer(edges, uses, alluses, flags, closed, rt), nothing, forward)
    store_backedges(ci, forward)
    BCK_ANSWERS[key] = ci
    return
end
function bck_answer_instance(prog::BckProgram, @nospecialize key)
    T = isa(key, MethodInstance) ? key.specTypes : key
    f = BckAnswers.answer
    m = (findall(Tuple{typeof(f),Any}, method_table(prog.interp))::MethodLookupResult)[1].method
    return specialize_method(m, Tuple{typeof(f),Core.Typeof(T)}, Core.svec())
end

# `stdout` and `stderr` are global variables of the type `IO`. The guarantee assumes that they are streams of Julia itself that have a
# lock, and they cannot be changed in checked code. So a call with one of them is followed for each kind of such streams.
const BCK_STREAMS = Any[]

function bck_streams()
    if isempty(BCK_STREAMS)
        # An `IOContext` passes everything on to a stream of these kinds
        push!(BCK_STREAMS, Base.TTY, Base.PipeEndpoint, Base.BufferStream, Base.IOStream, Base.Pipe, Base.DevNull,
              Core.CoreSTDOUT, Core.CoreSTDERR, Base.IOContext{Base.TTY})
    end
    return BCK_STREAMS
end

function bck_streams_not_closed(prog::BckProgram, @nospecialize(tt))
    # One of these calls leads to many others, and none of them is looked at twice. So there is one record for all
    caller, record = prog.record[], prog.shared.ofstreams
    bck_use!(prog, record)
    prog.record[] = record
    why = _bck_streams_not_closed(prog, tt)
    prog.record[] = caller
    return why
end
function _bck_streams_not_closed(prog::BckProgram, @nospecialize(tt))
    known = prog.shared.streams
    haskey(known, tt) && return known[tt]::Union{Nothing,String}
    if bck_known_answer(prog, tt) !== nothing
        bck_use_answer!(prog, IO, true)
        return nothing
    end
    seen = get!(IdSet{Any}, known, IO)::IdSet{Any}
    known[tt] = nothing # it may get here again
    ps = (unwrap_unionall(tt)::DataType).parameters
    todo = BckReached[]
    for T in bck_streams()
        sig = Tuple{Any[p === IO ? T : p for p in ps]...}
        for match in bck_lookup!(prog, sig)
            push!(todo, BckReached(specialize_method(match), true, false))
        end
    end
    others = Pair{Any,String}[]
    why = bck_follow_all!(prog, tt, todo, seen, others, Any[], Any[], false, true)
    why === nothing && !isempty(others) && (why = others[1].second)
    if why !== nothing
        # What was accepted on the way here may depend on this call
        filter!(kv -> kv.second isa String, known)
        known[tt] = why
    end
    return why
end

function bck_push_edges!(todo::Vector{BckReached}, prog::BckProgram, edges::SimpleVector, looked::Bool)
    i = 1
    while i <= length(edges)
        e = edges[i]
        i += 1
        if isa(e, CodeInstance) || isa(e, MethodInstance)
            push!(todo, BckReached(e, looked, true))
        elseif isa(e, Int)
            sig = edges[i]
            n = Base.abs(e)
            methods = false
            for k = i+1:i+n
                q = edges[k]
                isa(q, Method) ? (methods = true) : push!(todo, BckReached(q, looked, true))
            end
            i += n + 1
            if methods
                ms = bck_findall(prog, sig, n, true)
                ms === nothing && return false
                for match in ms
                    push!(todo, BckReached(specialize_method(match), looked, true))
                end
            end
        elseif !isa(e, Union{Type,MethodTable,Core.Binding,PossiblyAmbiguous})
            return false
        end
    end
    return true
end

# Take over the edges of a method that was looked up, and has no native code
function bck_follow!(prog::BckProgram, mi::MethodInstance, edges::SimpleVector, record::BckRecord=prog.record[])
    push!(record.followed, mi)
    return bck_copy_edges!(record.edges, record.followed, edges)
end
function bck_copy_edges!(to::Vector{Any}, done::IdSet{Any}, edges::Union{SimpleVector,Vector{Any}})
    i = 1
    while i <= length(edges)
        e = edges[i]
        # the edge is one element, or a type and what it leads to, or a number, a type, and that many methods
        n = isa(e, Type) ? 2 : isa(e, Int) ? 2 + Base.abs(e) : 1
        if isa(e, MethodInstance) && (m = e.def; isa(m, Method) && m.module === BckAnswers)
            i += 1 # it stands for another answer
            continue
        end
        key = n == 1 ? Core.svec(isa(e, CodeInstance) ? get_ci_mi(e) : e) : Core.svec(edges[i], edges[i+1])
        if !(key in done) # many methods have the same ones
            push!(done, key)
            for k = i:i+n-1
                push!(to, isa(edges[k], CodeInstance) ? get_ci_mi(edges[k]) : edges[k])
            end
        end
        i += n
    end
    return
end

# A lookup for types that are not those of one object takes intersections of types, and these can be wrong: then a method is missing in the result, or it is there
# for too few types. Nobody notices this when the program is compiled, but the call goes to the method when it runs. So these are the only ways to be sure that `found`
# is everything that a call with the signature `sig` can get to: each method of the function is in it, for all values that are in both signatures, or cannot be for
# any of these values, or one that is for all of them is chosen before it.
# If the caller is a method of a program, then a method that is defined later has to be found out about as well. The runtime uses the same intersections to
# decide what is invalid, so there is an edge to all methods of the function. In Base, only the methods of others that are there now are looked at.
function bck_all_found(prog::BckProgram, @nospecialize(sig), found::MethodLookupResult, inbase::Bool=false)
    isdispatchtuple(sig) && return true
    known = prog.shared.refused
    key = Tuple{Val{inbase ? :found_in_base : :found},sig}
    if !haskey(known, key)
        caller, record = prog.record[], BckRecord()
        prog.record[] = record
        r = _bck_all_found(prog, sig, found, inbase)
        prog.record[] = caller
        known[key] = Core.svec(r, record)
    end
    r, record = known[key]::SimpleVector
    bck_use!(prog, record::BckRecord)
    return r::Bool
end
const BCK_MAX_METHODS = 200
function _bck_all_found(prog::BckProgram, @nospecialize(sig), found::MethodLookupResult, inbase::Bool)
    F = (unwrap_unionall(sig)::DataType).parameters[1]
    isa(F, Type) && !has_free_typevars(F) || return false
    if isType(F)
        # a constructor: all methods for types with this name, whatever their parameters
        W = unwrap_unionall(type_parameter(F))
        isa(W, DataType) || return false
        every = Tuple{Type{<:W.name.wrapper},Vararg{Any}}
    else
        is_no_type(F) || return false
        every = Tuple{F,Vararg{Any}}
    end
    all_ = findall(every, method_table(prog.interp); limit=inbase ? -1 : BCK_MAX_METHODS)
    all_ === nothing && return false
    for x in all_
        inbase && bck_is_base(x.method) && continue
        some = false
        for y in found
            some |= x.method === y.method || sig <: y.method.sig && morespecific(y.method, x.method)
        end
        some || disjoint(x.method.sig, sig) || return false
    end
    for x in found
        inbase && bck_is_base(x.method) && continue
        x.spec_types == sig || meets(sig, x.method.sig, x.spec_types) || return false
    end
    if !inbase
        edges = prog.record[].edges
        push!(edges, every, Core.methodtable)
        push!(edges, Base.any(m -> m.fully_covers, all_) ? length(all_) : -length(all_), every)
        for x in all_
            push!(edges, x.method)
        end
    end
    return true
end
# The same for what inference found out about a call
function bck_all_found(prog::BckProgram, @nospecialize(info::CallInfo), inbase::Bool=false)
    if isa(info, UnionSplitInfo)
        for x in info.split
            bck_all_found(prog, x.atype, x.results, inbase) || return false
        end
        return true
    elseif isa(info, MethodMatchInfo)
        return bck_all_found(prog, info.atype, info.results, inbase)
    elseif isa(info, Union{ModifyOpInfo,TaskCallInfo,MethodResultPure,VirtualMethodMatchInfo})
        return bck_all_found(prog, info.info, inbase)
    end
    return isa(info, InvokeCallInfo) # one method, that somebody named
end
bck_unsure_msg(@nospecialize(f)) =
    bck_str("dynamic dispatch: it is not certain which methods of `", f, "` this call can get to, as the types of the arguments are not known exactly")

# `findall`, or `nothing` if it is not certain that these are all
function bck_findall(prog::BckProgram, @nospecialize(sig), limit::Int, inbase::Bool=false)
    r = findall(sig, method_table(prog.interp); limit)
    return r !== nothing && bck_all_found(prog, sig, r, inbase) ? r : nothing
end

# All methods for this signature, with an edge as if inference had resolved a call of it
function bck_lookup!(prog::BckProgram, @nospecialize sig)
    ms = findall(sig, method_table(prog.interp); limit=-1)::MethodLookupResult
    edges = prog.record[].edges
    if !contains_is(edges, sig)
        n = length(ms)
        push!(edges, sig, Core.methodtable)
        push!(edges, Base.any(m -> m.fully_covers, ms) ? n : -n, sig)
        for match in ms
            push!(edges, specialize_method(match))
        end
    end
    return ms
end

# The only method for this signature, with an edge as above, or `nothing`
function bck_one_method(prog::BckProgram, @nospecialize sig)
    r = bck_findall(prog, sig, 1)
    r !== nothing && length(r) == 1 && r[1].fully_covers || return nothing
    bck_lookup!(prog, sig)
    return r[1]
end

# What the checker knows about a function holds for the methods that Julia itself has for it. A program can define more of them, for its own
# types. So each place that recognizes a function by its identity has to ask first whether this call can only get to a method of Julia. If not,
# then it is a call like any other, and the methods are a part of the program.
# `info` is what inference found out about the call. If it resolved the call, then it made an edge, so that a method which is defined later
# invalidates the code that was checked. Else the methods are looked up, with an edge.
function bck_is_own_call(prog::BckProgram, argtypes::Vector{Any}, @nospecialize(info::CallInfo))
    isa(info, MethodResultPure) && (info = info.info)
    n = isa(info, NoCallInfo) ? nothing : nsplit(info)
    if n === nothing
        sig = Tuple{argtypes...}
        r = bck_findall(prog, sig, 16)
        (r === nothing || length(r) == 0) && return false
        for match in r
            bck_is_base(match.method) || return false
        end
        bck_lookup!(prog, sig)
        return true
    end
    found = false
    for i = 1:n, match in getsplit(info, i)
        bck_is_base(match.method) || return false
        found = true
    end
    return found && bck_all_found(prog, info)
end
function bck_result_type(prog::BckProgram, @nospecialize x)
    ci = isa(x, CodeInstance) ? x : get(code_cache(prog.interp), x::MethodInstance, nothing)
    isa(ci, CodeInstance) && isdefined(ci, :rettype) && return ci.rettype
    return bck_return_type(prog, isa(x, CodeInstance) ? get_ci_mi(x) : x::MethodInstance)
end
function bck_is_flatten(@nospecialize(t), depth::Int=0)
    t = unwrap_unionall(t)
    isa(t, DataType) && depth <= 8 || return false
    t.name === Base.Iterators.Flatten.body.name && return true
    for p in t.parameters
        isa(p, Type) && bck_is_flatten(p, depth + 1) && return true
    end
    return false
end

# Did inference resolve every call in the code with these effects, and in all that it calls? A call that was not has the effects `Effects()`,
# and so has a builtin function that may call anything. Among them is `nonoverlayed`, which nothing else has (a foreign call for example has
# not), which is passed on to all callers, and which cannot be overridden by `@assume_effects`. The code of a new task does not count, but
# that taints `notaskstate`.
bck_all_resolved(e::Effects) = e.nonoverlayed === ALWAYS_TRUE && is_notaskstate(e)

# Look at each call in a method. Those that inference resolved are added to `todo`. For others, if the types of all arguments are Julia's own,
# or the abstract type `IO` such as that of `stdout`, or if there are only a few methods, then the signature is added to `sigs`, and has to be
# looked up. The types are those at this very call: what the caller got does not matter, since the value may come from a global. Returns a
# description of the first call for which this is not so, or `nothing`.
function bck_calls!(todo::Vector{BckReached}, sigs::Vector{Any}, prog::BckProgram, frame::InferenceState, given::Vector{Any}, looked::Bool)
    src = frame.src
    for i = 1:length(src.code)
        stmt = src.code[i]
        isexpr(stmt, :(=)) && (stmt = stmt.args[2])
        isa(stmt, Expr) || continue
        head = stmt.head
        if head === :new_opaque_closure
            return "an unknown function (`new_opaque_closure`)"
        elseif head === :cfunction
            sig = bck_callback(stmt, frame.linfo)
            sig === nothing && return "an unknown function (`cfunction`)"
            push!(sigs, sig)
        elseif head === :foreigncall
            n = Base.String(bck_foreign_name(stmt))
            for x in ("jl_apply", "jl_call", "jl_invoke", "jl_eval", "jl_toplevel_eval")
                Base.startswith(n, x) && return bck_str("`", n, "`")
            end
        end
        head === :call && was_reached(frame, i) || continue
        info = frame.stmt_info[i]
        types = Any[widenconst(argextype(a, src, frame.sptypes)) for a in stmt.args]
        contains_is(types, Bottom) && continue # not executed
        f = singleton_type(argextype(stmt.args[1], src, frame.sptypes))
        call = types
        if contains_is(types, IO) && !isa(f, Builtin)
            # the stream may be one of others
        elseif f === Core._apply_iterate
            # Inference sometimes forgets a call of `iterate` that it looked at. `_apply_iterate` does not call it for these types.
            t = bck_iterated(types)
            t === nothing || return bck_str("`iterate` for (", t, ")")
            bck_resolved!(todo, prog, info, looked) && continue
            g = length(types) >= 3 ? singleton_type(types[3]) : nothing
            if isa(g, Builtin)
                # What is `iterate` called for?
                bck_calls_nothing(g) && Base.all(t -> t <: Union{Tuple,NamedTuple,SimpleVector,Array,GenericMemory}, types[4:end]) && continue
                call = nothing
            else
                call = bck_applied(types)
            end
        elseif length(types) >= 4 && bck_known_field!(sigs, f, types, argextype(stmt.args[3], src, frame.sptypes), info)
            continue
        elseif bck_resolved!(todo, prog, info, looked)
            continue
        elseif f === (!==) || is_return_type(f) # only infers
            continue
        elseif f === Core.finalizer && length(types) == 3
            call = types[2:3] # this is called later
        elseif f === Core._task && length(types) >= 2
            call = types[2:2]
        elseif f === Core.invoke_in_world && length(types) >= 3
            call = types[3:end] # Base does this for the world of the task, to hide it from inference
        elseif isa(f, Builtin)
            bck_calls_nothing(f) && continue
            call = nothing
        end
        if call !== nothing
            sig = Tuple{call...}
            bck_is_given(given, sig) && continue
            if Base.all(t -> bck_own_type(t) || t === IO, call) || bck_few_methods(prog, sig)
                push!(sigs, sig)
                continue
            end
        end
        return bck_str("`", f === nothing ? types[1] : f, "` for (", Base.join(types[2:end], ", "), ")")
    end
    return nothing
end

# Are there so few methods for these types that it is worth to look at each of them? If one is of others, then the call is refused.
function bck_few_methods(prog::BckProgram, @nospecialize sig)
    ms = findall(sig, method_table(prog.interp); limit=16)
    return ms !== nothing && !isempty(ms)
end

# The signature of the function in `@cfunction(f, R, (T...,))`, which C code may call
function bck_callback(stmt::Expr, mi::MethodInstance)
    f, types = stmt.args[2], stmt.args[4]
    isa(f, QuoteNode) && isa(types, SimpleVector) || return nothing
    f = isa(f.value, Symbol) ? nothing : f.value # a symbol is a name
    f === nothing && return nothing
    sig = Any[Core.Typeof(f)]
    for t in types
        t = sp_type_rewrap(t, mi, false)
        isa(t, DataType) && isconcretetype(t) || return nothing # also for `Ref{T}`, this is `T`
        push!(sig, t)
    end
    return Base.all(bck_own_type, sig) ? Tuple{sig...} : nothing
end

# Add everything that a call with this information may reach. Returns `false` if there may be more.
function bck_resolved!(todo::Vector{BckReached}, prog::BckProgram, @nospecialize(info::CallInfo), looked::Bool)
    if isa(info, ApplyCallInfo)
        ok = true
        for a in info.arginfo
            a === nothing && continue
            for c in a.each
                ok &= bck_resolved!(todo, prog, c.info, looked)
            end
        end
        return bck_resolved!(todo, prog, info.call, looked) && ok
    elseif isa(info, UnionSplitApplyCallInfo)
        ok = true
        for x in info.infos
            ok &= bck_resolved!(todo, prog, x, looked)
        end
        return ok
    elseif isa(info, ModifyOpInfo) || isa(info, TaskCallInfo) || isa(info, MethodResultPure) || isa(info, VirtualMethodMatchInfo)
        return bck_resolved!(todo, prog, info.info, looked)
    elseif isa(info, InvokeCICallInfo)
        push!(todo, BckReached(info.edge, looked, false))
        return true
    end
    isa(info, Union{MethodMatchInfo,UnionSplitInfo,InvokeCallInfo}) || return isa(info, GlobalAccessInfo)
    bck_all_found(prog, info, true) || return false
    k = 0
    for i = 1:nsplit(info)::Int, match in getsplit(info, i)
        k += 1
        edge = getedge(info, k)
        code = edge === nothing ? specialize_method(match) : edge
        result = getresult(info, k)
        effects = isa(result, LocalInferenceResult) ? result.result.ipo_effects :
            isa(result, Union{ConcreteResult,SemiConcreteResult}) ? result.effects : Effects()
        # Were all calls in it resolved for the constants among these arguments?
        refined = result !== nothing && bck_all_resolved(effects) &&
            bck_push_edges!(todo, prog, materialize_inference_edges(Core.svec(inference_proof(result))), looked)
        push!(todo, BckReached(code, looked, refined))
    end
    return true
end

# The types in the call of `f` that `_apply_iterate(iterate, f, xs...)` makes, if all of `xs` are tuples of known length
function bck_applied(types::Vector{Any})
    call = Any[types[3]]
    for i = 4:length(types)
        t = types[i]
        isa(t, DataType) && t.name === Tuple.name && !isvatuple(t) || return nothing
        append!(call, t.parameters)
    end
    return call
end

# Inference knows the field in `x.f = v` or `@atomic x.f += v`, but the method that these call has code for any field, with calls that are
# not resolved. If the only call that it makes for this field is known, then its signature is added to `sigs`.
function bck_known_field!(sigs::Vector{Any}, @nospecialize(f), types::Vector{Any}, @nospecialize(field), @nospecialize(info::CallInfo))
    k = f === Base.setproperty! || f === Base.swapproperty! ? 4 : f === Base.modifyproperty! || f === Base.replaceproperty! ? 5 : return false
    length(types) >= k && isa(field, Const) && isa(field.val, Symbol) && isa(info, Union{MethodMatchInfo,UnionSplitInfo}) || return false
    for i = 1:nsplit(info)::Int, match in getsplit(info, i)
        # The method for all types, or that for a `Task`, which only checks the field
        P = (unwrap_unionall(match.method.sig)::DataType).parameters[2]
        bck_is_base(match.method) && (P === Any || P === Task) || return false
    end
    calls = Any[]
    for X in uniontypes(types[2])
        isa(X, DataType) && isconcretetype(X) || return false
        n = fieldindex(X, field.val, false)
        n == 0 && return false
        T, V = fieldtype(X, n), types[k]
        call = f === Base.modifyproperty! ? Tuple{types[4],T,V} : V <: T ? continue : Tuple{typeof(convert),bck_type_of_type(T),V}
        Base.all(bck_own_type, call.parameters) || return false
        push!(calls, call)
    end
    append!(sigs, calls)
    return true
end

# The first operand of `_apply_iterate(iterate, f, xs...)` for which this calls `iterate` and that may have a method of others
function bck_iterated(types::Vector{Any})
    for i = 4:length(types)
        t = types[i]
        t <: Union{Tuple,NamedTuple,SimpleVector,Array,GenericMemory} || bck_own_type(t) || return t
    end
    return nothing
end

# Builtin functions that do not call any other function. Not in the list: those that call something or take a function
# (`_apply_iterate`, `_call_latest`, `invoke`, `invoke_in_world`, `_call_in_world_total`, `modifyfield!`, `memoryrefmodify!`, `modifyglobal!`,
# `finalizer`, `_task`), those that define something, and what nobody looked at yet.
bck_calls_nothing(@nospecialize f) = isa(f, IntrinsicFunction) ? f !== Intrinsics.atomic_pointermodify : contains_is(BCK_CALLS_NOTHING, f)
const BCK_CALLS_NOTHING = Any[<:, ===, Core._expr, Core._svec_len, Core._svec_ref, svec, Core._typevar, apply_type, compilerbarrier, donotdelete,
    Core.ifelse, tuple, typeassert, typeof, isa, isdefined, fieldtype, nfields, has_free_typevars, applicable, Core.sizeof, Core.bitsizeof,
    throw, Core.throw_methoderror, Core.current_scope, Core.cancellation_point!, Core._new_cancel_source, Core.task_result_type,
    getfield, setfield!, swapfield!, replacefield!, Core.setfieldonce!,
    getglobal, Core.setglobal!, Core.swapglobal!, Core.replaceglobal!, Core.setglobalonce!, Core.isdefinedglobal, Core.get_binding_type,
    Core.memorynew, memoryrefnew, memoryrefoffset, memoryrefget, memoryrefset!, memoryref_isassigned, memoryrefunset!,
    const_memoryrefget, unsafe_memoryrefload, unsafe_memoryrefstore!, Core.memoryrefswap!, Core.memoryrefreplace!, Core.memoryrefsetonce!]

# Is this value one of a type of Julia itself, and also everything that it refers to? It is not if somebody else has a type that fits.
# A task and its entries in queues have fields of the type `Any`, but locks and the scheduler do not call functions for what is in there,
# except for the code of the task. That was checked when it was made. They compare the owner of an entry with `===`.
bck_own_type(@nospecialize(t)) = bck_own_type(t, IdSet{Any}())
function bck_own_type(@nospecialize(t), seen::IdSet{Any})
    (t === Bottom || contains_is(BCK_WAITING, t) || t in seen) && return true
    isa(t, Union) && return bck_own_type(t.a, seen) && bck_own_type(t.b, seen)
    isType(t) && return bck_base_types(type_parameter(t))
    isa(t, DataType) && bck_is_base(t.name.module) || return false
    isconcretetype(t) && length(seen) < 100 && !(t <: Union{Module,SimpleVector}) || return false
    push!(seen, t) # for a recursive type, what is left to look at decides
    for p in t.parameters
        # An object without fields is what its type says, whatever the parameters are
        (isa(p, Type) ? bck_own_type(p, seen) || issingletontype(t) && bck_base_types(p) :
            isa(p, Module) ? bck_is_base(p) : bck_own_type(typeof(p), seen)) || return false
    end
    for i = 1:fieldcount(t)
        bck_own_type(fieldtype(t, i), seen) || return false
    end
    return true
end

# The functions in the arguments: they are checked as calls. This includes any object that is called.
function bck_given_functions(ps::SimpleVector)
    given = Any[]
    for p in ps
        bck_given_functions!(given, p)
    end
    length(ps) >= 2 || return given
    F = ps[2]
    if ps[1] === typeof(Core.kwcall)
        F = isa(F, DataType) && F <: Base.NamedTuple && isconcretetype(F) && hasfield(F, :by) ? fieldtype(F, :by) : nothing
    end
    (isa(F, DataType) || isType(F)) && push!(given, F)
    return given
end
function bck_given_functions!(given::Vector{Any}, @nospecialize(t), depth::Int=0)
    t = unwrap_unionall(t)
    if isType(t) # not always a `DataType`
        push!(given, t)
        return
    end
    (depth > 8 || !isa(t, DataType)) && return
    if t <: Function
        push!(given, t)
        t.name === Base.ComposedFunction.body.body.name && append!(given, t.parameters)
    elseif t.name === Base.Generator.body.body.name
        push!(given, t.parameters[2])
    elseif t.name === Base.Iterators.Filter.body.body.name || t.name === Base.Order.By.body.body.name
        push!(given, t.parameters[1])
    end
    for p in t.parameters
        isa(p, Type) && bck_given_functions!(given, p, depth + 1)
    end
    if t <: Function && isconcretetype(t)
        for i = 1:fieldcount(t)
            bck_given_functions!(given, fieldtype(t, i), depth + 1)
        end
    end
    return
end
function bck_is_given(given::Vector{Any}, @nospecialize sig)
    ps = (unwrap_unionall(sig)::DataType).parameters
    isempty(ps) && return false
    F = ps[1]
    F === typeof(Core.kwcall) && length(ps) >= 3 && (F = ps[3])
    if isType(F) # a constructor, which can be written in two ways
        G = type_parameter(F)
        isa(G, DataType) && !bck_is_base(G.name.module) || return false
        return Base.any(t -> isType(t) && type_parameter(t) === G, given)
    end
    return isa(F, DataType) && !bck_is_base(F.name.module) && contains_is(given, F)
end

# An entry of the table that covers these argument types. The first one wins. Or the reason why it does not hold, as a string.
function bck_table_entry(prog::BckProgram, @nospecialize(f), argtypes::Vector{Any})
    key = isa(f, Type) ? unwrap_unionall(f) : f
    isa(key, DataType) && (key = key.name)
    entries = get(BCK_TRUSTED, key, nothing)
    entries === nothing && return nothing
    sig = Tuple{argtypes[2:end]...}
    for e in entries
        (isa(f, Type) ? Tuple{argtypes...} : sig) <: e.sig || continue
        # Nobody else may have defined a method for these types
        full = Tuple{argtypes...}
        r = bck_findall(prog, full, 16)
        r === nothing && return nothing
        for m in r
            bck_is_base(m.method) || return nothing
        end
        converts = Any[c.second.spec_types for c in bck_converts(prog, f, argtypes)]
        why = bck_not_closed(prog, full, e.model !== nothing, converts)
        return why === nothing ? e : why
    end
    return nothing
end

# `put!(c, x)`, and `push!(a, x, y)` or `pushfirst!(a, x, y)` with more than one value, call `convert(T, x)` once for each value, in this
# order and before anything else, even if it has the type `T` already. The arguments for which this is a method of others, with the match.
# The call is made explicit by `bck_converts!`, so that it is checked like any other. All other functions convert only what has another type.
function bck_converts(prog::BckProgram, @nospecialize(f), argtypes::Vector{Any})
    found = Pair{Int,MethodMatch}[]
    (f === Base.put! && length(argtypes) == 3 || (f === push! || f === Base.pushfirst!) && length(argtypes) >= 4) || return found
    T = bck_converted_to(argtypes[2])
    T === nothing && return found
    for i = 3:length(argtypes)
        X = argtypes[i]
        isvarargtype(X) && return Pair{Int,MethodMatch}[]
        sig = Tuple{typeof(convert),bck_type_of_type(T),X}
        r = X <: T ? bck_findall(prog, sig, 1) : nothing
        r !== nothing && length(r) == 1 && r[1].fully_covers || return Pair{Int,MethodMatch}[] # not known, so it is refused
        bck_is_base(r[1].method) && continue
        bck_lookup!(prog, sig)
        push!(found, Pair{Int,MethodMatch}(i, r[1]))
    end
    return found
end
function bck_converted_to(@nospecialize c)
    isa(c, DataType) && isconcretetype(c) && (c <: Base.Channel || c <: Vector) || return nothing
    T = c.parameters[1]
    return isa(T, Type) ? T : nothing
end

function bck_table_fn!(prog::BckProgram, e::BckTrusted, argtypes::Vector{Any}, @nospecialize(rt), caller, idx::Int)
    k = bck_kind(rt)
    byrole = get(prog.bykey, e, nothing)
    byrole === nothing && (byrole = prog.bykey[e] = IdDict{Any,Any}())
    key = Tuple{argtypes..., k === BCK_PLAIN ? Nothing : k === BCK_SHARED ? String : Any}
    fn = get(byrole::IdDict{Any,Any}, key, nothing)
    fn === nothing || return fn::BckFn
    fn = BckFn(Tuple{argtypes...}, length(prog.fns) + 1, nothing, :call, :trusted, e.reason, copy(argtypes), false, true, caller, idx)
    byrole[key] = fn
    push!(prog.fns, fn)
    push!(prog.trusted, (bck_callee_name(argtypes[1]), Tuple{argtypes...}, e.reason))
    bck_init_params!(fn)
    n = length(argtypes)
    modes = e.modes
    linked = 0
    modeof(i::Int) = isempty(modes) ? :borrow : modes[min(i - 1, length(modes))]
    for i = 2:n
        fn.group[i] == 0 && continue
        m = modeof(i)
        if m === :link
            linked == 0 ? (linked = i) : (fn.group[i] = linked)
        elseif isa(m, Int)
            j = m > 0 ? m : -m
            if m > 0 || bck_elements_tracked(argtypes[j+1])
                # argument `i` goes into the region of argument `j`
                j + 1 == i && continue
                if fn.group[j+1] != 0
                    g = fn.group[j+1]
                    lo, hi = min(g, i), max(g, i)
                    fn.mode[lo] = max(fn.mode[lo], fn.mode[hi], modeof(j + 1) === :mut ? M_MUT : M_BORROW)
                    for q = 1:n
                        fn.group[q] == hi && (fn.group[q] = lo)
                    end
                end
            end
        else
            g = fn.group[i]
            fn.mode[g] = max(fn.mode[g], m === :borrow ? M_BORROW : m === :mut ? M_MUT : M_MOVE)
        end
    end
    r = e.ret
    if k === BCK_PLAIN
        fn.ret = RET_NONE
    elseif k === BCK_SHARED
        fn.ret = RET_SHARED
    elseif r === :link
        fn.ret = linked == 0 ? RET_NEW : linked
    elseif isa(r, Int)
        j = r > 0 ? r : -r
        fn.ret = j < n && (r > 0 || bck_elements_tracked(argtypes[j+1])) && fn.group[j+1] != 0 ? fn.group[j+1] : RET_NEW
    else
        fn.ret = RET_NEW
    end
    fn.fins = fn.ret == RET_NEW && bck_is_finalized(rt)
    # The result of `take!` may be the array that somebody made the buffer from, so it does not count as created here
    singleton_type(argtypes[1]) === Base.take! && (fn.created = false)
    bck_link_params!(fn)
    fn.done = true
    return fn
end

function bck_is_finalized(@nospecialize t)
    for u in uniontypes(unwrap_unionall(widenconst(t)))
        u = unwrap_unionall(u)
        isa(u, DataType) && contains_is(BCK_FINALIZED, u.name) && return true
    end
    return false
end

bck_callee_name(@nospecialize ft) = begin
    f = singleton_type(ft)
    f === nothing && isa(ft, DataType) && isType(ft) && (f = type_parameter(ft))
    return f === nothing ? widenconst(ft) : f
end

### extraction

mutable struct BckExtract{P<:BckProgram}
    const prog::P
    const fn::BckFn
    const ir::IRCode
    const vars::Vector{Int}     # for each statement
    const start::Vector{Int}    # for each basic block
    const handlers::Any
    const wild::IdDict{Int,String}      # why a pointer is not usable
    const globals::IdDict{Int,Any}
    const upsilons::IdDict{Int,Vector{Int}} # for upsilon nodes and `PhiCNode`s: the variables of the slots that they write or read
    const preserves::Vector{Tuple{Int,Any,Int}} # statement, value, token
    const parts::IdDict{Int,BckParts}   # statements whose value is split
    domtree::Union{Nothing,DomTree}
    cur::Int
    idx::Int
end

bck_cur(st::BckExtract) = st.fn.blocks[st.cur]
function bck_newblock!(st::BckExtract, handler::Int)
    push!(st.fn.blocks, BckBlock(handler))
    return length(st.fn.blocks)
end

const NO_ARGS = Int[]
function bck_emit!(st::BckExtract, kind::UInt8, dst::Int, args::Vector{Int}; fn=nothing, a::Int=0, b::Int=0, w::Bool=false)
    op = BckOp(kind, st.idx, dst, args, fn, a, b, w)
    push!(bck_cur(st).ops, op)
    return nothing
end

function bck_bad!(st::BckExtract, rule::Symbol, msg::String, args::Vector{Any}=Any[], dst::Int=st.vars[st.idx])
    bck_violation!(st.fn, rule, st.idx, msg)
    vs = Int[]
    for x in args
        bck_variables!(vs, st, x)
    end
    dst > 0 && push!(vs, dst)
    dst > 0 && bck_emit!(st, OP_ALLOC, dst, NO_ARGS)
    isempty(vs) || bck_emit!(st, OP_TAINT, 0, vs)
    return nothing
end

# Is there nothing in this value that can change? Its type may allow for more, as in `Tree(nothing, nothing)`.
function bck_immutable_value(@nospecialize(val), depth::Int=0)
    t = Core.Typeof(val)
    bck_kind(t) === BCK_PLAIN && return true
    (depth > 8 || ismutabletype(t)) && return false
    for i = 1:fieldcount(t)
        isdefined(val, i) && !bck_immutable_value(getfield(val, i), depth + 1) && return false
    end
    return true
end

function bck_constvar(st::BckExtract, @nospecialize val)
    # A tracked value that is a literal, or a global constant, can be reached by everyone
    k = bck_kind(Core.Typeof(val))
    k === BCK_PLAIN && return 0
    k === BCK_TRACKED && return bck_immutable_value(val) ? 0 : V_GLOBAL
    fn = st.fn
    v = get(fn.constants, val, 0)
    v == 0 || return v
    v = fn.constants[val] = bck_newvar!(fn, true, 0)
    push!(fn.blocks[1].ops, BckOp(OP_GLOBAL, 0, v, NO_ARGS, nothing, 0, 0, false))
    return v
end

# The parts of a value that is split, or nothing
function bck_parts(st::BckExtract, @nospecialize x)
    isa(x, SSAValue) && return get(st.parts, x.id, nothing)
    isa(x, Argument) && return st.fn.parts[x.n]::Union{Nothing,BckParts}
    return nothing
end

# The variables that represent an operand
function bck_variables!(vs::Vector{Int}, st::BckExtract, @nospecialize x)
    p = bck_parts(st, x)
    if p !== nothing
        bck_each_part(v -> push!(vs, v), p)
    else
        v = bck_lookup(st, x)
        v > 0 && push!(vs, v)
    end
    return vs
end

# The variable for an operand, 0 if it holds no reference, or one of the `V_` constants
function bck_lookup(st::BckExtract, @nospecialize x)
    if isa(x, SSAValue)
        haskey(st.parts, x.id) && return V_SPLIT
        return st.vars[x.id]
    elseif isa(x, Argument)
        st.fn.parts[x.n] === nothing || return V_SPLIT
        return st.fn.params[x.n]
    elseif isa(x, GlobalRef)
        t = argextype(x, st.ir)
        isa(t, Const) && return bck_constvar(st, t.val)
        return bck_kind(t) === BCK_PLAIN && issingletontype(widenconst(t)) ? 0 : V_GLOBAL
    elseif isa(x, QuoteNode)
        return bck_constvar(st, x.value)
    elseif isa(x, Expr) || isa(x, SlotNumber)
        return 0
    else
        return bck_constvar(st, x)
    end
end

# The same for an operand that is used. Reports what may not be used.
function bck_use!(st::BckExtract, @nospecialize x)
    v = bck_lookup(st, x)
    v >= 0 && return v
    if v == V_SPLIT
        vs = bck_variables!(Int[], st, x)
        t = bck_newvar!(st.fn, false, isa(x, SSAValue) ? x.id : -(x::Argument).n)
        bck_copy!(st, t, vs)
        return t
    end
    if v == V_EXCEPTION
        bck_violation!(st.fn, :unsupported, st.idx, "the caught exception is used; it may refer to anything")
    elseif v == V_GLOBAL
        what = isa(x, SSAValue) ? get(st.globals, x.id, x) : x
        isa(what, GlobalRef) && (what = bck_str("the global `", what.name, "`"))
        isa(what, Union{Bool,String}) || (what = "a literal in the code")
        bck_violation!(st.fn, :shared_state, st.idx,
            bck_str(what, " is used, but it is neither constant and immutable nor synchronized, and every task can reach it"))
    else
        return V_WILDPTR
    end
    return 0
end

function bck_uses!(st::BckExtract, args::Vector{Any}, from::Int=1, to::Int=length(args))
    vs = Int[]
    for i = from:to
        v = bck_use!(st, args[i])
        v > 0 && st.fn.ptrk[v] == -1 && push!(vs, v)
    end
    return vs
end

bck_type(st::BckExtract, @nospecialize x) = argextype(x, st.ir)

# `dst` refers to a new object that is independent of all others
bck_fresh!(st::BckExtract, dst::Int) = (dst > 0 && bck_emit!(st, OP_ALLOC, dst, NO_ARGS); nothing)

# `dst` is one of `vs`, or an immutable value that consists of them
function bck_copy!(st::BckExtract, dst::Int, vs::Vector{Int})
    dst > 0 || return nothing
    if isempty(vs)
        bck_emit!(st, OP_ALLOC, dst, NO_ARGS)
    else
        bck_emit!(st, OP_COPY, dst, vs)
    end
    return nothing
end

function bck_reads!(st::BckExtract, args::Vector{Any}, from::Int, dst::Int)
    for i = from:length(args)
        bck_lookup(st, args[i]) == V_EXCEPTION && continue # its type may be asked for
        v = bck_use!(st, args[i])
        v > 0 && st.fn.ptrk[v] == -1 && bck_emit!(st, OP_READ, 0, Int[v])
    end
    bck_fresh!(st, dst)
end

# Is this `boundscheck` argument on? `Expr(:boundscheck)` is, unless a caller has `@inbounds`, which is a violation there.
function bck_checked(st::BckExtract, @nospecialize x)
    x === true && return true
    c = bck_type(st, x)
    isa(c, Const) && return c.val === true
    while isa(x, SSAValue)
        s = st.ir[x][:stmt]
        isexpr(s, :boundscheck) && return isempty(s.args) || s.args[1] !== false
        isa(s, PhiNode) && return false
        isa(s, SSAValue) || isa(s, Bool) || return false
        x = s
    end
    return x === true
end

# Each instance of a method is inferred on its own, without the limits that inference has for a recursion. In one like `f(x) = f((x,))`
# each call has a new type.
function bck_is_endless(prog::BckProgram, fn::BckFn)
    length(prog.fns) > 5000 && return true
    is_large_type((fn.mi::MethodInstance).specTypes) && return true
    m = (fn.mi::MethodInstance).def
    n = 0
    c = fn.caller
    while c !== nothing
        mi = (c::BckFn).mi
        mi !== nothing && mi.def === m && (n += 1)
        c = c.caller
    end
    return n > 40
end

# The code that is checked: after inference, as the source has it, with every call that can be reached. The passes would remove a call whose
# effects say that nobody sees it, and `BorrowInterpreter` evaluates none. So what is wrong with such a call is found, too.
function bck_infer(interp::AbstractInterpreter, mi::MethodInstance)
    frame = typeinf_frame(interp, mi, false)
    frame === nothing && return nothing, Any
    opt = OptimizationState(frame, interp)
    ir = run_passes_ipo_safe(opt.src, opt, "CC: SLOT2REG")
    for i = 1:length(ir.stmts)
        isa(ir.stmts[i][:stmt], Expr) && (ir.stmts[i][:flag] &= ~IR_FLAGS_REMOVABLE)
    end
    return compact!(ir), widenconst(ignorelimited(frame.result.result))
end

# The compiler checks a method twice, as it was written and as it runs, and what it calls is the same in both. The code is copied, since the
# analysis changes it.
function bck_inferred(prog::BckProgram, mi::MethodInstance)
    prog.compiled || return bck_infer(prog.interp, mi)
    known = prog.shared.inferred
    r = get(known, mi, nothing)
    if r === nothing
        ir, rt = bck_infer(prog.interp, mi)
        known[mi] = Core.svec(ir === nothing ? nothing : bck_copy_ir(ir), rt)
        return ir, rt
    end
    ir, rt = r::SimpleVector
    return ir === nothing ? nothing : bck_copy_ir(ir::IRCode), rt
end

function bck_extract!(prog::BckProgram, fn::BckFn, given::Union{Nothing,IRCode}=nothing, @nospecialize(givenrt=Any))
    fn.done = true
    mi = fn.mi::MethodInstance
    m = mi.def::Method
    if given === nothing && bck_is_endless(prog, fn)
        bck_violation!(fn, :unsupported, 0, bck_str("`", m.name, "` is called for too many types: the functions of this program are too many, or have no end"))
        return bck_giveup!(fn)
    end
    if isdefined(m, :generator)
        bck_violation!(fn, :unsupported, 0, bck_str("`", m.name, "` is a generated function"))
        return bck_giveup!(fn)
    end
    if !bck_is_base(m) && bck_has_override(prog, m)
        bck_violation!(fn, :unsupported, 0, bck_str(BCK_WHY_PROMISE, ": `", m.name, "` has one, and nothing shows that it is true"))
        return bck_giveup!(fn)
    end
    if bck_is_base(m) && bck_is_rebound(prog, m)
        bck_violation!(fn, :unsupported, 0, bck_str(BCK_WHY_REBOUND, ": in `", m.name, "`"))
        return bck_giveup!(fn)
    end
    for p in (unwrap_unionall(mi.specTypes)::DataType).parameters
        # (An entry point, for example. Go on, so that what it calls is found.)
        bck_is_loose_type(p) && bck_violation!(fn, :unsupported, 0, bck_str(BCK_WHY_LOOSE, ": an argument of `", m.name, "` is only known as a `", p,
            "`. The type of a type `T` is `Core.Typeof(T)`"))
    end
    if isdefined(m, :ccallable) || !isdefined(m, :source)
        bck_violation!(fn, :unsupported, 0, bck_str("`", m.name, "` has no Julia code"))
        return bck_giveup!(fn)
    end
    ir, rt = given, givenrt
    if ir === nothing
        ir, rt = bck_inferred(prog, mi)
        if ir === nothing
            bck_violation!(fn, :unsupported, 0, bck_str("`", m.name, "` cannot be inferred"))
            return bck_giveup!(fn)
        end
    end
    fn.ir = ir
    meta = fn.annotated ? bck_method_meta(prog, m)::BckMeta : nothing
    if meta === nothing
        k = bck_kind(rt)
        fn.ret = k === BCK_PLAIN ? RET_NONE : k === BCK_SHARED ? RET_SHARED : RET_NEW
    else
        bck_apply_meta!(fn, meta, rt)
    end
    bck_link_params!(fn)

    n = length(ir.stmts)
    nb = length(ir.cfg.blocks)
    st = BckExtract(prog, fn, ir, zeros_int(n), zeros_int(nb), compute_trycatch(ir), IdDict{Int,String}(),
        IdDict{Int,Any}(), IdDict{Int,Vector{Int}}(), Tuple{Int,Any,Int}[],
        IdDict{Int,BckParts}(), nothing, 1, 0)
    fn.vars = st.vars
    push!(fn.blocks, BckBlock(0)) # defines the constants
    for b = 1:nb
        st.start[b] = bck_newblock!(st, 0)
        fn.blocks[st.start[b]].bb = b
    end
    push!(fn.blocks[1].succs, st.start[1])
    # a variable for each statement that may hold a reference
    for idx = 1:n
        stmt = ir.stmts[idx][:stmt]
        t = widenconst(ir.stmts[idx][:type])
        if stmt === nothing || isa(stmt, Union{GotoNode,GotoIfNot,ReturnNode,EnterNode,UpsilonNode})
            continue
        elseif isexpr(stmt, :the_exception)
            st.vars[idx] = V_EXCEPTION
        elseif isa(stmt, GlobalRef)
            st.vars[idx] = bck_lookup(st, stmt)
            st.globals[idx] = stmt
        elseif isa(stmt, QuoteNode)
            st.vars[idx] = bck_lookup(st, stmt)
        elseif isa(stmt, SSAValue) || isa(stmt, Argument)
            st.vars[idx] = bck_lookup(st, stmt)
        elseif isa(stmt, PiNode) && bck_lookup(st, stmt.val) < 0
            st.vars[idx] = bck_lookup(st, stmt.val)
        elseif t !== Bottom && t <: Ptr
            st.vars[idx] = V_WILDPTR
            st.wild[idx] = "the pointer has no known origin"
        elseif isa(stmt, Expr) && (stmt.head === :gc_preserve_begin || stmt.head === :enter)
        elseif !isa(stmt, Union{Expr,PiNode,PhiNode,PhiCNode})
            st.vars[idx] = bck_lookup(st, stmt) # a literal, which everyone can reach
            st.globals[idx] = "a literal in the code"
        else
            k = bck_kind(t)
            k === BCK_PLAIN || (st.vars[idx] = bck_newvar!(fn, k === BCK_SHARED, idx))
            if isa(stmt, PhiCNode) && st.vars[idx] > 0
                # A `PhiCNode` has two variables. Upsilon nodes write to its slot, and its value is what the slot has when the
                # handler is entered. If the handler is also a loop, an upsilon node may read the value after another has
                # written to the slot.
                slot = bck_newvar!(fn, k === BCK_SHARED, idx)
                st.upsilons[idx] = Int[slot]
                for i = 1:length(stmt.values)
                    u = isassigned(stmt.values, i) ? stmt.values[i] : nothing
                    isa(u, SSAValue) && push!(get!(Vector{Int}, st.upsilons, u.id), slot)
                end
            end
        end
    end
    # A result that nobody uses needs no variable. (Inference gives it the type `Any`.)
    used = falses(n)
    for idx = 1:n
        x = ir.stmts[idx][:stmt]
        isa(x, GlobalRef) && bck_proper_global!(st, idx, x)
    end
    for idx = 1:n, u in userefs(ir.stmts[idx][:stmt])
        x = u[]
        if isa(x, SSAValue)
            used[x.id] = true
        elseif isa(x, GlobalRef)
            bck_proper_global!(st, idx, x)
        elseif !(isa(x, Argument) || isa(x, Expr))
            isa(x, QuoteNode) && (x = x.value)
            bck_proper_value(x) || bck_violation!(fn, :unsupported, idx, bck_bits_msg(typeof(x)))
        end
    end
    for idx = 1:n
        used[idx] || !isexpr(ir.stmts[idx][:stmt], :call) || (st.vars[idx] = 0)
    end
    for b = 1:nb
        bck_extract_block!(st, b)
    end
    # A few operations fix regions that are not changed any more
    bck_ret_regions!(fn)
    return nothing
end

# A constant global of others may have been made with bits that no constructor checked, just like a literal
function bck_proper_global!(st::BckExtract, idx::Int, x::GlobalRef)
    bck_is_base(x.mod) && return nothing
    t = argextype(x, st.ir)
    isa(t, Const) && !bck_proper_value(t.val) &&
        bck_violation!(st.fn, :unsupported, idx, bck_str(bck_bits_msg(typeof(t.val)), ", in the global `", x.name, "`"))
    return nothing
end

# Nothing is known about this function. It is only used in programs that are rejected.
function bck_giveup!(fn::BckFn)
    bck_link_params!(fn)
    push!(fn.blocks, BckBlock(0))
    fn.blocks[1].term = 0x02
    fn.ret == RET_NONE && fn.role === :call && (fn.ret = RET_NEW)
    return nothing
end

function bck_ret_regions!(fn::BckFn)
    fn.ret == RET_NEW && !fn.annotated || return
    first_ = 0
    for b in fn.blocks
        (b.term == 0x01 && b.retv > 0 && !fn.shared[b.retv]) || continue
        first_ == 0 ? (first_ = b.retv) : bck_union!(fn, first_, b.retv, b.retidx)
    end
end

function bck_handler(st::BckExtract, idx::Int)
    h = st.handlers === nothing ? nothing : gethandler(st.handlers, idx)
    h === nothing && return 0
    dest = (st.ir.stmts[h.enter_idx][:stmt]::EnterNode).catch_dest
    return dest == 0 ? 0 : st.start[dest]
end

function bck_extract_block!(st::BckExtract, bb::Int)
    ir = st.ir
    fn = st.fn
    range = ir.cfg.blocks[bb].stmts
    st.cur = st.start[bb]
    bck_cur(st).handler = isempty(range) ? 0 : bck_handler(st, first(range))
    for idx in range
        st.idx = idx
        h = bck_handler(st, idx)
        if h != bck_cur(st).handler
            nxt = bck_newblock!(st, h)
            push!(bck_cur(st).succs, nxt)
            st.cur = nxt
        end
        stmt = ir.stmts[idx][:stmt]
        if isa(stmt, GotoNode)
            bck_edge!(st, bb, stmt.label)
            return
        elseif isa(stmt, GotoIfNot)
            c = bck_use!(st, stmt.cond)
            c > 0 && bck_emit!(st, OP_READ, 0, Int[c])
            if stmt.dest != bb + 1
                bck_branch!(st, bb, Int[bb + 1, stmt.dest])
            else
                bck_edge!(st, bb, bb + 1)
            end
            return
        elseif isa(stmt, ReturnNode)
            b = bck_cur(st)
            b.retidx = idx
            if isdefined(stmt, :val)
                b.term = 0x01
                v = bck_use!(st, stmt.val)
                bck_return!(st, v)
            else
                b.term = 0x02
            end
            return
        elseif isa(stmt, EnterNode)
            isdefined(stmt, :scope) && bck_bad!(st, :unsupported, "dynamic scopes are not supported", Any[stmt.scope])
            if stmt.catch_dest != 0
                # What the handler gets from inside of the block has to exist from its first operation on
                for q in ir.cfg.blocks[stmt.catch_dest].stmts
                    isa(ir.stmts[q][:stmt], PhiCNode) || continue
                    for slot in get(st.upsilons, q, NO_ARGS)
                        bck_fresh!(st, slot)
                    end
                end
            end
        else
            bck_statement!(st, idx, stmt)
        end
    end
    bb < length(ir.cfg.blocks) ? bck_edge!(st, bb, bb + 1) : (bck_cur(st).term = 0x02)
    return
end

function bck_return!(st::BckExtract, v::Int)
    fn = st.fn
    b = bck_cur(st)
    fn.ret == RET_NONE && return
    v == V_WILDPTR && (v = 0)
    if v == 0
        v = bck_newvar!(fn, true, st.idx)
        bck_emit!(st, OP_ALLOC, v, NO_ARGS)
    end
    if fn.ret == RET_SHARED && !fn.shared[v]
        t = bck_newvar!(fn, true, st.idx)
        bck_emit!(st, OP_COPY, t, Int[v])
        v = t
    end
    b.retv = v
    return
end

# The assignments of the phi nodes of `to`, at the end of the current block
function bck_phi_copies!(st::BckExtract, from::Int, to::Int)
    ir = st.ir
    fn = st.fn
    dsts = Int[]; srcs = Int[]
    for idx in ir.cfg.blocks[to].stmts
        stmt = ir.stmts[idx][:stmt]
        isa(stmt, PhiNode) || (stmt === nothing && continue; break)
        d = st.vars[idx]
        d > 0 || continue
        st.idx = idx
        v = 0
        for k = 1:length(stmt.edges)
            stmt.edges[k] == from && isassigned(stmt.values, k) && (v = bck_use!(st, stmt.values[k]))
        end
        v == V_WILDPTR && (v = 0)
        push!(dsts, d); push!(srcs, v)
    end
    parallel = false
    for s in srcs, d in dsts
        s == d && (parallel = true)
    end
    if parallel
        for k = 1:length(srcs)
            srcs[k] == 0 && continue
            t = bck_newvar!(fn, fn.shared[srcs[k]], fn.ssa[srcs[k]])
            bck_emit!(st, OP_COPY, t, Int[srcs[k]])
            srcs[k] = t
        end
    end
    for k = 1:length(srcs)
        bck_copy!(st, dsts[k], srcs[k] == 0 ? NO_ARGS : Int[srcs[k]])
    end
    return !isempty(dsts)
end

function bck_edge!(st::BckExtract, from::Int, to::Int)
    bck_phi_copies!(st, from, to)
    push!(bck_cur(st).succs, st.start[to])
    return
end

function bck_branch!(st::BckExtract, from::Int, tos::Vector{Int})
    src = st.cur
    for to in tos
        h = bck_handler(st, first(st.ir.cfg.blocks[to].stmts))
        e = bck_newblock!(st, h)
        st.cur = e
        push!(st.fn.blocks[src].succs, e)
        bck_edge!(st, from, to)
    end
    return
end

function bck_statement!(st::BckExtract, idx::Int, @nospecialize(stmt))
    dst = st.vars[idx]
    if isa(stmt, GlobalRef)
        # Pure functions do not count as a use, but the global can change
        t = bck_type(st, stmt)
        isa(t, Const) || issingletontype(widenconst(t)) ||
            bck_violation!(st.fn, :shared_state, idx, bck_str("the global `", stmt.name, "` is not constant"))
        return
    elseif isa(stmt, Union{SSAValue,Argument}) || isa(stmt, PiNode) && bck_parts(st, stmt.val) !== nothing
        p = bck_parts(st, isa(stmt, PiNode) ? stmt.val : stmt)
        p === nothing || (st.parts[idx] = p)
        return
    elseif stmt === nothing || isa(stmt, Union{PhiNode,QuoteNode})
        return
    elseif isa(stmt, PhiCNode)
        dst > 0 && bck_copy!(st, dst, st.upsilons[idx])
    elseif isa(stmt, PiNode)
        dst > 0 || return
        v = bck_use!(st, stmt.val)
        v == V_WILDPTR && return
        if v > 0 && st.fn.ptrk[v] != -1
            st.vars[idx] = v
            return
        end
        bck_copy!(st, dst, v > 0 ? Int[v] : NO_ARGS)
    elseif isa(stmt, UpsilonNode)
        for d in get(st.upsilons, idx, NO_ARGS)
            v = isdefined(stmt, :val) ? bck_use!(st, stmt.val) : 0
            bck_copy!(st, d, v > 0 ? Int[v] : NO_ARGS)
        end
    elseif isa(stmt, Expr)
        bck_expr!(st, idx, stmt, dst)
    elseif isa(stmt, BCK_NOT_LITERAL)
        bck_bad!(st, :unsupported, bck_str(BCK_WHY_STATEMENT, ": `", typeof(stmt), "`"))
    end
    return
end

function bck_expr!(st::BckExtract, idx::Int, stmt::Expr, dst::Int)
    head, args = stmt.head, stmt.args
    ir = st.ir
    if head === :call
        bck_call!(st, idx, args, ir.stmts[idx][:info], dst)
    elseif head === :new
        t = widenconst(bck_type(st, args[1]))
        T = isType(t) ? type_parameter(t) : Any
        bck_new!(st, T, args, dst)
    elseif head === :splatnew
        vs = bck_uses!(st, args, 2)
        T = ir.stmts[idx][:type]
        bck_may_create(st, unwrap_unionall(widenconst(T))) ||
            return bck_bad!(st, :unsupported, bck_str("a `", T, "` is created without its constructor"), args)
        ts = widenconst(bck_type(st, args[2]))
        U = unwrap_unionall(widenconst(T))
        if !(isa(ts, DataType) && ts.name === Tuple.name && !isvatuple(ts) && isa(U, DataType) && length(ts.parameters) >= length(U.types))
            bck_undef_fields_fine(U, 0) || return bck_bad!(st, :unsupported, bck_undef_msg(bck_str("a new `", T, "`")), args)
        end
        if ismutabletype(U)
            dst > 0 && bck_emit!(st, OP_ALLOC, dst, vs)
        else
            bck_copy!(st, dst, vs)
        end
    elseif head === :gc_preserve_begin
        for a in args
            v = bck_use!(st, a)
            (v > 0 && st.fn.ptrk[v] == -1) || continue
            k = bck_newvar!(st.fn, st.fn.shared[v], idx; token=true)
            bck_emit!(st, OP_PRES, k, Int[v])
            push!(st.preserves, (idx, bck_base(st, a), k))
        end
    elseif head === :gc_preserve_end
        tok = args[1]
        for (i, _, k) in st.preserves
            isa(tok, SSAValue) && i == tok.id && bck_emit!(st, OP_UNPRES, 0, Int[k])
        end
    elseif head === :isdefined || head === :throw_undef_if_not || head === :static_parameter ||
           head === :boundscheck || head === :leave || head === :pop_exception ||
           head === :loopinfo && Base.all(a -> a === nothing || a === Symbol("julia.simdloop"), args) ||
           head === :meta || head === :inbounds || head === :code_coverage_effect || head === :aliasscope ||
           head === :popaliasscope || head === :latestworld
        bck_fresh!(st, dst)
    elseif head === :the_exception && bck_is_only_asked(st, idx)
        # as if it was not there
    elseif head === :loopinfo
        bck_bad!(st, :unsupported, bck_str("a promise about a loop: `", Base.join(args, " "), "` may be wrong. `@simd` without `ivdep` is supported"))
    elseif head === :foreigncall
        name = args[1]
        isa(name, QuoteNode) && (name = name.value)
        isexpr(name, :tuple) && (name = name.args[1])
        isa(name, QuoteNode) && (name = name.value)
        bck_bad!(st, :unsupported, bck_str("`ccall` of `", name, "` is not checked; wrap it in a function with `@own trusted=:reason`"),
                 args[6:end])
    elseif head === :cfunction
        bck_bad!(st, :unsupported, "`@cfunction` is not supported")
    elseif head === :new_opaque_closure
        bck_bad!(st, :unsupported, "opaque closures are not supported", args)
    else
        bck_bad!(st, :unsupported, bck_str(BCK_WHY_STATEMENT, ": `", head, "` expressions are not supported"), args)
    end
    return
end

# Represent the immutable value of type `T` with the fields `args[2:end]` by its parts, if that makes sense
function bck_split!(st::BckExtract, @nospecialize(T), args::Vector{Any}, dst::Int)
    (dst > 0 && dst == st.vars[st.idx] && !st.fn.shared[dst] && bck_splittable(T)) || return false
    length(args) - 1 <= fieldcount(T) || return false
    fields = Any[]
    for i = 1:fieldcount(T)
        x = i < length(args) ? args[i+1] : nothing
        p = i < length(args) ? bck_parts(st, x) : nothing
        if p !== nothing
            push!(fields, p)
        else
            v = i < length(args) ? bck_use!(st, x) : 0
            push!(fields, v > 0 && st.fn.ptrk[v] == -1 ? v : 0)
        end
    end
    st.parts[st.idx] = BckParts(T, fields)
    return true
end

function bck_new!(st::BckExtract, @nospecialize(T), args::Vector{Any}, dst::Int)
    U = unwrap_unionall(T)
    if isa(U, DataType) && !isabstracttype(U) && !bck_undef_fields_fine(U, length(args) - 1)
        return bck_bad!(st, :unsupported, bck_undef_msg(bck_str("a new `", T, "`")), args)
    end
    bck_split!(st, T, args, dst) && return
    vs = bck_uses!(st, args, 2)
    # This is also for plain types, which have no variable. Functions of Base rely on what is in a range, for example.
    if !isa(U, DataType) || isabstracttype(U)
        return bck_bad!(st, :unsupported, "the type of a new object is not known", args)
    end
    if bck_has_pointer(U)
        return bck_bad!(st, :unsupported, bck_str("a `", T, "` is created. It has a pointer, so only functions with `@own trusted=:reason` may do that"), args)
    end
    if !bck_may_create(st, U)
        return bck_bad!(st, :unsupported, bck_str("a `", T, "` is created without its constructor"), args)
    end
    if dst <= 0
        bck_reads!(st, args, 2, 0) # a `TypeError` could refer to them
        contains_is(BCK_SYNC, U.name) || return
        dst = bck_newvar!(st.fn, true, st.idx)
    end
    if contains_is(BCK_SYNC, U.name) && !isempty(vs)
        return bck_bad!(st, :unsupported, bck_str("a `", T, "` is created without its constructor"), args)
    end
    if st.fn.shared[dst]
        # a shared object cannot refer to a tracked one
        for v in vs
            st.fn.shared[v] || return bck_bad!(st, :unsupported, bck_str("a tracked value is stored in a new `", T, "`, which tasks can share"), args)
        end
    end
    if ismutabletype(U)
        bck_emit!(st, OP_ALLOC, dst, vs)
    else
        bck_copy!(st, dst, vs)
    end
    return
end

# A mutable object with a pointer in it belongs to the trusted functions that use this pointer. Only they create and change
# such objects, so that they can rely on what they put there. (This does not help for types that are plain bits: anybody
# can make these, for example by reading memory that is not initialized.)
function bck_has_pointer(@nospecialize U)
    U = unwrap_unionall(U)
    isa(U, DataType) && !isabstracttype(U) && !bck_is_base(U.name.module) || return false
    (isbitstype(U) || Base.startswith(Base.String(U.name.name), "#")) && return false
    return bck_type_has_pointer(U, Any[])
end

function bck_type_has_pointer(@nospecialize(t), seen::Vector{Any})
    t = unwrap_unionall(t isa TypeVar ? t.ub : widenconst(t))
    t === Bottom && return false
    isa(t, Union) && return bck_type_has_pointer(t.a, seen) || bck_type_has_pointer(t.b, seen)
    isa(t, DataType) || return false
    (t.name === Ptr.body.name || t.name === Core.LLVMPtr.body.body.name) && return true
    contains_is(seen, t) && return false
    length(seen) < 200 || return true
    push!(seen, t)
    base = bck_is_base(t.name.module)
    base && (t.name.name === :Cstring || t.name.name === :Cwstring || t.name.name === :LLVMPtr) && return true
    types = base ? t.parameters : Base.datatype_fieldtypes(t)
    for u in types
        u = Base.unwrapva(u)
        (isa(u, Type) || isa(u, TypeVar)) && bck_type_has_pointer(u, seen) && return true
    end
    return false
end

# Types of Base have invariants, so only their constructors may create objects
function bck_may_create(st::BckExtract, @nospecialize U)
    isa(U, DataType) || return false
    U.name === Tuple.name && return true
    bck_has_pointer(U) && return false
    m = (st.fn.mi::MethodInstance).def::Method
    return !contains_is(BCK_GUARDED, U.name) && (!bck_is_base(U.name.module) || bck_is_base(m))
end

# Memory that is not initialized holds any bits. Is each pattern of bits a proper value of type `t`? References are, as they are
# null at first, and reading that throws. Types of Base may have an invariant that functions of Base rely on without a check,
# as the ranges do, so only those that are known not to have one are listed. (Not `Bool`: code that counts or selects
# elements relies on 0 and 1.) Trusted functions of others cannot rely on types that are plain bits, see `bck_has_pointer`.
function bck_undef_fine(@nospecialize(t), depth::Int=0)
    depth > 20 && return false
    if isa(t, Union)
        allocatedinline(t) || return true
        return bck_undef_fine(t.a, depth + 1) && bck_undef_fine(t.b, depth + 1) # the first type, if nothing was stored
    end
    isa(t, DataType) || return isa(t, UnionAll) && !allocatedinline(t)
    (isType(t) || isabstracttype(t) || !allocatedinline(t)) && return true
    datatype_pointerfree(t) || return true # one of its references is null
    issingletontype(t) && return true
    t === Bool && return false
    if Base.isprimitivetype(t)
        return t <: Base._BNum || t === Char || !bck_is_base(t.name.module)
    end
    n = t.name
    n === Tuple.name || n === Core.NamedTuple.body.body.name || contains_is(BCK_PLAIN_TYPES, n) || !bck_is_base(n.module) || return false
    return bck_undef_fields_fine(t, 0, depth + 1)
end
# The same for the fields after the first `n`
function bck_undef_fields_fine(t::DataType, n::Int, depth::Int=0)
    n >= length(t.types) && return true
    isconcretetype(t) || return false
    for i = n+1:fieldcount(t)
        bck_undef_fine(fieldtype(t, i), depth) || return false
    end
    return true
end
bck_undef_msg(what::String) =
    bck_str("values that are not initialized: ", what, " may hold bits that are not a proper value, on which functions of Base rely")

# The value behind a `PiNode`
function bck_base(st::BckExtract, @nospecialize x)
    while isa(x, SSAValue)
        s = st.ir[x][:stmt]
        if isa(s, PiNode)
            x = s.val
        elseif isa(s, SSAValue) || isa(s, Argument)
            x = s
        else
            break
        end
    end
    return x
end

# Is the caught exception only used in `isa`, with a result that is known from its type?
function bck_is_only_asked(st::BckExtract, idx::Int)
    for i = 1:length(st.ir.stmts)
        used = false
        for u in userefs(st.ir.stmts[i][:stmt])
            u[] === SSAValue(idx) && (used = true)
        end
        used || continue
        s = st.ir.stmts[i][:stmt]
        isexpr(s, :call) && singleton_type(bck_type(st, s.args[1])) === isa && isa(st.ir.stmts[i][:type], Const) || return false
    end
    return true
end

### field and memory access

function bck_object_type(st::BckExtract, @nospecialize x)
    t = unwrap_unionall(widenconst(bck_type(st, x)))
    return isa(t, DataType) && !isabstracttype(t) ? t : nothing
end

function bck_getfield!(st::BckExtract, args::Vector{Any}, dst::Int)
    # getfield(x, name, [order], [boundscheck])
    x = args[2]
    bck_lookup(st, x) == V_EXCEPTION && return bck_bad!(st, :unsupported, "the caught exception is used; it may refer to anything")
    fc = length(args) >= 3 ? bck_type(st, args[3]) : Any
    for i = 4:length(args)
        t = bck_type(st, args[i])
        if (widenconst(t) === Bool) && !isa(fc, Const) && !bck_checked(st, args[i])
            bck_violation!(st.fn, :bounds, st.idx, "a field or tuple element is accessed without a bounds check")
        end
    end
    xt = widenconst(bck_type(st, x))
    bck_order_fine(st, xt, args, 4, :acquire) || return bck_bad!(st, :unsupported, bck_order_msg("read", "acquire"), args)
    p = bck_parts(st, x)
    if p !== nothing && isa(fc, Const)
        f = try_compute_fieldidx(p.type, fc.val)
        if f !== nothing
            y = p.fields[f]
            if isa(y, BckParts)
                st.parts[st.idx] = y
            elseif dst > 0
                if y > 0 && st.fn.shared[y] == st.fn.shared[dst]
                    st.vars[st.idx] = y
                else
                    bck_copy!(st, dst, y > 0 ? Int[y] : NO_ARGS)
                end
            end
            return
        end
    end
    xt === Module && return bck_global!(st, dst) # the same as `getglobal`
    xt !== Bottom && hasintersect(xt, Module) && return bck_bad!(st, :unsupported, "a field of an object that may be a module is accessed", args)
    ts = uniontypes(unwrap_unionall(xt))
    if !isa(bck_type(st, SSAValue(st.idx)), Const)
        for t in ts
            bck_is_field(st, t, args[3]) || return bck_bad!(st, :unsupported, bck_field_msg(t, fc, "used"), args)
        end
    end
    v = bck_use!(st, x)
    v > 0 || return bck_fresh!(st, dst)
    st.fn.ptrk[v] == -1 || return bck_fresh!(st, dst)
    for t in ts
        t = unwrap_unionall(t)
        isa(t, DataType) && !isabstracttype(t) || return bck_bad!(st, :unsupported, "a field of an object of unknown type is accessed", args)
        bck_kind(t) === BCK_PLAIN && continue
        if contains_is(BCK_GUARDED, t.name) && !(bck_is_array(t) || bck_is_memoryref(t) || t <: Base.SubArray)
            f = isa(fc, Const) ? try_compute_fieldidx(t, fc.val) : nothing
            f !== nothing && bck_kind(fieldtype(t, f)) !== BCK_TRACKED && !hasintersect(fieldtype(t, f), Ptr) ||
                return bck_bad!(st, :unsupported, bck_field_msg(t, fc, "used"), args)
        end
        t === Task && return bck_bad!(st, :unsupported, "a field of a task is read; use `fetch`, `wait` or `istaskdone`", args)
        if st.fn.shared[v] && ismutabletype(t) && t !== String
            f = isa(fc, Const) ? try_compute_fieldidx(t, fc.val) : nothing
            f === nothing && return bck_bad!(st, :unsupported, bck_str("an unknown field of a `", t, "` is accessed, which tasks can share"), args)
            if !isfieldatomic(t, f) && !isconst(t, f)
                return bck_bad!(st, :unsupported, bck_str("the field `", fieldname(t, f), "` of a `", t, "` is accessed without synchronization"), args)
            end
            # Without an order, the load is `:unordered`. That is enough for plain bits.
            if isfieldatomic(t, f) && !isbitstype(fieldtype(t, f)) && (length(args) < 4 || widenconst(bck_type(st, args[4])) !== Symbol)
                return bck_bad!(st, :unsupported, bck_str(bck_order_msg("read", "acquire"), ". Use `@atomic x.", fieldname(t, f), "`"), args)
            end
        end
    end
    if dst > 0
        if st.fn.shared[v] && !st.fn.shared[dst]
            return bck_bad!(st, :unsupported, "a tracked value is taken out of an object that tasks can share", args)
        end
        bck_emit!(st, OP_LOAD, dst, Int[v])
    else
        bck_emit!(st, OP_READ, 0, Int[v])
    end
    return
end

# What a synchronized object refers to is only complete for another task if the store releases it and the load acquires it. So the operands from
# `from` on, except for the one about bounds, have to be such an order if there is an atomic field. Without one, the access throws.
function bck_order_fine(st::BckExtract, @nospecialize(xt), args::Vector{Any}, from::Int, order::Symbol)
    for i = from:length(args)
        t = bck_type(st, args[i])
        widenconst(t) === Bool || isa(t, Const) && (t.val === order || t.val === :sequentially_consistent) && continue
        for u in uniontypes(xt)
            u = unwrap_unionall(u)
            isa(u, DataType) && !isabstracttype(u) || return false
            ismutabletype(u) || continue
            for f = 1:fieldcount(u)
                isfieldatomic(u, f) && return false
            end
        end
    end
    return true
end
bck_order_msg(how::String, order::String) = bck_str("the order of an atomic access: a field is ", how, " with a weaker order than `:", order,
    "`, so a task may see an object that another one has not finished")

# The current statement reads a global
function bck_global!(st::BckExtract, dst::Int)
    t = st.ir.stmts[st.idx][:type]
    isa(t, Const) || return bck_bad!(st, :shared_state, "a global that is not constant is read")
    bck_proper_value(t.val) || return bck_bad!(st, :unsupported, bck_bits_msg(typeof(t.val)))
    c = bck_constvar(st, t.val)
    c == V_GLOBAL || return bck_fresh!(st, dst)
    st.vars[st.idx] = V_GLOBAL
    return
end

# Objects of Base that can change have fields that belong together, and functions of Base rely on that. Code of others uses only
# those fields that are listed, as nothing depends on them.
function bck_is_field(st::BckExtract, @nospecialize(t), @nospecialize(name_), write::Bool=false)
    t = unwrap_unionall(t)
    isa(t, DataType) && !isabstracttype(t) && ismutabletype(t) && bck_is_base(t.name.module) || return true
    fc = bck_type(st, name_)
    f = isa(fc, Const) ? try_compute_fieldidx(t, fc.val) : nothing
    known = f === nothing ? nothing : fieldname(t, f)
    if known !== nothing
        for (n, name) in BCK_FIELDS
            n === t.name && name === known && return true
        end
        # There is only one way to use a `Locked`
        contains_is(BCK_SYNC, t.name) && (write || t.name === Base.Locked.body.name) && return false
        # Base knows what it does if the name is in its code, and was not given to it
        bck_is_base((st.fn.mi::MethodInstance).def::Method) && (isa(name_, QuoteNode) || isa(name_, Int)) && return true
    end
    return false
end
bck_field_msg(@nospecialize(t), @nospecialize(fc), how::String) = bck_str("a field of an object of Base: ",
    isa(fc, Const) ? bck_str("`", fc.val, "`") : "an unknown one", " of a `", t, "` is ", how, ", and functions of Base may rely on it")

# The effect of writing the value `w` to a location in `x`
function bck_write_effect!(st::BckExtract, @nospecialize(x), @nospecialize(w), atomic::Bool, args::Vector{Any})
    v = bck_use!(st, x)
    v > 0 || return
    q = bck_use!(st, w)
    q > 0 && st.fn.ptrk[q] != -1 && (q = 0) # it is plain data once it is in memory
    if st.fn.shared[v]
        atomic || return bck_bad!(st, :shared_state, "an object that tasks can share is changed without synchronization", args, 0)
        q > 0 && !st.fn.shared[q] && return bck_bad!(st, :unsupported, "a tracked value is stored in an object that tasks can share", args, 0)
        q > 0 ? bck_emit!(st, OP_STORE, 0, Int[v, q]) : bck_emit!(st, OP_READ, 0, Int[v])
    elseif q > 0
        bck_emit!(st, OP_STORE, 0, Int[v, q])
    else
        bck_emit!(st, OP_WRITE, 0, Int[v])
    end
    return
end

# Why this code may not change the field `args[3]` of `args[2]`, or `nothing`
function bck_not_settable(st::BckExtract, args::Vector{Any})
    t = bck_object_type(st, args[2])
    fc = bck_type(st, args[3])
    f = t !== nothing && isa(fc, Const) ? try_compute_fieldidx(t, fc.val) : nothing
    f === nothing && return "an unknown field, or one of an object of unknown type, is changed"
    (!bck_is_field(st, t, args[3], true) || contains_is(BCK_GUARDED, (t::DataType).name)) && return bck_field_msg(t, fc, "changed")
    bck_has_pointer(t) &&
        return bck_str("a field of a `", t, "` is changed. It has a pointer, so only functions with `@own trusted=:reason` may do that")
    if t === Task
        fieldname(t, f) === :sticky || return "a field of a task is changed"
        bck_unstarted(st, st.idx, args[2]) || return "a task that may have been started: its field `sticky` is changed"
    end
    return nothing
end

function bck_setfield!(st::BckExtract, args::Vector{Any}, dst::Int)
    x, w = args[2], args[4]
    why = bck_not_settable(st, args)
    why === nothing || return bck_bad!(st, :unsupported, why, args)
    bck_order_fine(st, widenconst(bck_type(st, x)), args, 5, :release) || return bck_bad!(st, :unsupported, bck_order_msg("changed", "release"), args)
    t = bck_object_type(st, x)::DataType
    f = try_compute_fieldidx(t, (bck_type(st, args[3])::Const).val)::Int
    bck_write_effect!(st, x, w, isfieldatomic(t, f), args)
    if dst > 0
        q = bck_use!(st, w)
        bck_copy!(st, dst, q > 0 ? Int[q] : NO_ARGS)
    end
    return
end

### builtins

# The intrinsic functions that only compute a number, or an address, from their operands. All others access memory or run other code.
const BCK_ARITHMETIC = Any[]
for name in (:abs_float, :add_float, :add_float_fast, :add_int, :add_ptr, :and_int, :ashr_int, :atomic_fence, :bitcast, :bswap_int, :ceil_llvm,
             :checked_sadd_int, :checked_sdiv_int, :checked_smul_int, :checked_srem_int, :checked_ssub_int, :checked_uadd_int, :checked_udiv_int,
             :checked_umul_int, :checked_urem_int, :checked_usub_int, :copysign_float, :cpu_supports, :ctlz_int, :ctpop_int, :cttz_int,
             :div_float, :div_float_fast, :eq_float, :eq_float_fast, :eq_int, :flipsign_int, :floor_llvm, :fma_float, :fpext, :fpiseq, :fptosi,
             :fptoui, :fptrunc, :have_fma, :le_float, :le_float_fast, :lshr_int, :lt_float, :lt_float_fast, :max_float, :max_float_fast,
             :min_float, :min_float_fast, :mul_float, :mul_float_fast, :mul_int, :muladd_float, :ne_float, :ne_float_fast, :ne_int, :neg_float,
             :neg_float_fast, :neg_int, :not_int, :or_int, :rint_llvm, :sext_int, :shl_int, :sitofp, :sle_int, :slt_int, :sqrt_llvm,
             :sqrt_llvm_fast, :sub_float, :sub_float_fast, :sub_int, :sub_ptr, :trunc_int, :trunc_llvm, :uitofp,
             :ule_int, :ult_int, :xor_int, :zext_int)
    push!(BCK_ARITHMETIC, getglobal(Intrinsics, name))
end
# These check nothing: LLVM takes it for granted that the divisor is not 0, and not -1 if the number is the smallest one
const BCK_DIVISION = Any[Intrinsics.sdiv_int, Intrinsics.udiv_int, Intrinsics.srem_int, Intrinsics.urem_int]
bck_divides_fine(@nospecialize divisor) = isa(divisor, Const) && isa(divisor.val, Base.BitInteger) &&
    divisor.val != 0 && divisor.val != ~zero(divisor.val) # the signed functions take an unsigned number with all bits set for -1

function bck_builtin!(st::BckExtract, idx::Int, @nospecialize(f), args::Vector{Any}, @nospecialize(info::CallInfo), dst::Int)
    if isa(f, IntrinsicFunction)
        if contains_is(BCK_DIVISION, f)
            length(args) == 3 && bck_divides_fine(bck_type(st, args[3])) || return bck_bad!(st, :unsupported,
                bck_str("`", f, "` does not check the divisor, which is only fine for a constant other than 0 and -1"), args)
        elseif !contains_is(BCK_ARITHMETIC, f)
            return bck_bad!(st, :unsupported, bck_str("`", f, "` is not supported"), args)
        elseif f === Intrinsics.bitcast && length(args) == 3
            v = bck_lookup(st, args[3])
            t = widenconst(st.ir.stmts[idx][:type])
            v > 0 && st.fn.ptrk[v] != -1 && t !== Bottom && t <: Ptr && bck_cast!(st, idx, args[3])
            bck_any_bits_fine(t) || bck_is_named(st, args[2]) || return bck_bad!(st, :unsupported, bck_bits_msg(t), args)
        end
        return bck_fresh!(st, dst)
    elseif f === Core.getfield && length(args) >= 3
        return bck_getfield!(st, args, dst)
    elseif f === Core.setfield! && length(args) >= 4
        return bck_setfield!(st, args, dst)
    elseif f === Core.tuple
        bck_split!(st, widenconst(st.ir.stmts[idx][:type]), args, dst) && return
        return bck_copy!(st, dst, bck_uses!(st, args, 2))
    elseif (f === typeassert || f === compilerbarrier) && length(args) == 3
        x = args[f === typeassert ? 2 : 3]
        if bck_lookup(st, x) == V_EXCEPTION
            return bck_bad!(st, :unsupported, "the caught exception is used; it may refer to anything")
        end
        dst > 0 || return bck_reads!(st, Any[x], 1, 0) # the `TypeError` refers to it
        return bck_copy!(st, dst, bck_uses!(st, Any[x]))
    elseif f === Core.ifelse && length(args) == 4
        bck_reads!(st, args[2:2], 1, 0)
        return bck_copy!(st, dst, bck_uses!(st, args, 3))
    elseif f === (===) || f === isa || f === typeof || f === isdefined || f === nfields || f === Core.sizeof ||
           f === donotdelete || f === throw || f === memoryrefoffset || f === fieldtype || f === apply_type || f === (<:) ||
           f === Core.throw_methoderror || f === memoryref_isassigned || f === Core._typevar || f === Core.isdefinedglobal ||
           f === Core.get_binding_type
        if f === memoryref_isassigned && !bck_checked(st, args[end])
            bck_violation!(st.fn, :bounds, idx, "an element is accessed without a bounds check")
        end
        return bck_reads!(st, args, 2, dst)
    elseif f === getglobal
        return bck_global!(st, dst)
    elseif f === setglobal! || f === Core.swapglobal! || f === Core.modifyglobal! || f === Core.replaceglobal! || f === Core.setglobalonce!
        return bck_bad!(st, :shared_state, "a global is changed", args)
    elseif f === Core.memorynew
        t = widenconst(st.ir.stmts[idx][:type])
        t === Bottom && return bck_fresh!(st, dst) # throws
        n = length(args) >= 3 ? bck_type(st, args[3]) : Any
        isa(n, Const) && n.val === 0 || isa(t, DataType) && bck_is_memory(t) && bck_undef_fine(t.parameters[2]) ||
            return bck_bad!(st, :unsupported, bck_undef_msg(bck_str("the elements of a new `", t, "`")), args)
        return dst > 0 ? bck_emit!(st, OP_ALLOC, dst, NO_ARGS) : nothing
    elseif f === memoryrefnew
        if length(args) >= 4 && !bck_checked(st, args[4])
            bck_violation!(st.fn, :bounds, idx, "a reference to an element is made without a bounds check")
        end
        return bck_copy!(st, dst, bck_uses!(st, args, 2, 2))
    elseif f === memoryrefget && length(args) == 4
        bck_checked(st, args[4]) || bck_violation!(st.fn, :bounds, idx, "an element is read without a bounds check")
        v = bck_use!(st, args[2])
        v > 0 || return bck_fresh!(st, dst)
        return dst > 0 ? bck_emit!(st, OP_LOAD, dst, Int[v]) : bck_emit!(st, OP_READ, 0, Int[v])
    elseif f === memoryrefset! && length(args) == 5
        bck_checked(st, args[5]) || bck_violation!(st.fn, :bounds, idx, "an element is changed without a bounds check")
        bck_write_effect!(st, args[2], args[3], false, args)
        return dst > 0 ? bck_copy!(st, dst, bck_uses!(st, args, 3, 3)) : nothing
    elseif f === Core._apply_iterate
        return bck_apply!(st, idx, args, info, dst)
    elseif f === Core.invoke
        if isa(info, InvokeCallInfo)
            why = bck_loose_operand(nothing, Any[bck_type(st, args[i]) for i = 2:length(args) if i != 3])
            why === nothing || return bck_bad!(st, :unsupported, why, args)
            return bck_match_call!(st, idx, args[2:2] => args[4:end], info.match, info.edge, dst, false)
        end
    elseif f === Core._task || f === Core.finalizer
        return bck_bad!(st, :unsupported, bck_str("`", f, "` is only supported through its wrapper in Base"), args)
    end
    return bck_bad!(st, :unsupported, bck_str("the builtin `", f, "` is not supported"), args)
end

# Can these bits be made a value of type `t`? (That a `Bool` is made from a number is common, and they are 0 or 1 in practice.)
function bck_any_bits_fine(@nospecialize t)
    for u in uniontypes(t)
        u = unwrap_unionall(u)
        u === Bool || isa(u, DataType) && (u <: Ptr || !isabstracttype(u)) && (u <: Ptr || bck_undef_fine(u)) || return false
    end
    return true
end

# Is the operand `x` the name of a constant of Base in the code of a method of Base? Then whoever wrote this method knows which function
# or type it is, and what to give to it. It is not if it comes from an argument, a captured value or a type parameter.
function bck_is_named(st::BckExtract, @nospecialize x)
    bck_is_base((st.fn.mi::MethodInstance).def::Method) || return false
    x = bck_base(st, x)
    isa(x, SSAValue) && (x = st.ir[x][:stmt])
    # `F{T}(...)` names the type, whatever `T` is
    isexpr(x, :call) && length(x.args) >= 2 && singleton_type(bck_type(st, x.args[1])) === Core.apply_type && return bck_is_named(st, x.args[2])
    return isa(x, GlobalRef) && bck_is_base(x.mod) && isa(bck_type(st, x), Const)
end

# Is a value of this type proper whatever is in its fields, as long as these are proper values of their types? Unlike `bck_undef_fine`
# this is about values that some function made, so a `Bool` is one, and references are not null.
function bck_is_free(@nospecialize(t), depth::Int=0)
    depth > 20 && return false
    t === Bottom && return true
    isa(t, Union) && return bck_is_free(t.a, depth + 1) && bck_is_free(t.b, depth + 1)
    isType(t) && return true
    isa(t, DataType) || return false
    (t === DataType || t === Bool || t === Symbol || t === String || t === Char || t <: Ptr || issingletontype(t)) && return true
    isconcretetype(t) && !ismutabletype(t) || return false
    n = t.name
    isprimitivetype(t) && return t <: Base._BNum || !bck_is_base(n.module)
    n === Tuple.name || n === Core.NamedTuple.body.body.name || contains_is(BCK_PLAIN_TYPES, n) || contains_is(BCK_FREE_TYPES, n) || !bck_is_base(n.module) || return false
    for i = 1:fieldcount(t)
        bck_is_free(fieldtype(t, i), depth + 1) || return false
    end
    return true
end

# Is the call of this signature, with the operands `args`, one of a function of Base that is known to return proper values, for any
# arguments that are proper values? Some need in addition that the length of a range in the arguments does not wrap around.
# Returns `nothing` for one that is not listed, or whether what it needs is known.
function bck_is_maker(st::BckExtract, @nospecialize(sig), args::Vector{Any})
    listed = false
    for (s, _) in BCK_MAKERS
        sig <: s && (listed = true; break)
    end
    # If one entry needs more, then all that overlap with it do
    for (s, counted) in BCK_MAKERS
        counted && hasintersect(sig, s) || continue
        ps = (unwrap_unionall(sig)::DataType).parameters
        for i = 2:length(ps)
            p = ps[i]
            hasintersect(isvarargtype(p) ? unwrapva(p) : p, Base.AbstractRange) || continue
            i <= length(args) && !isvarargtype(p) && bck_range_counted(st, args[i], p, true) || return false
        end
        return listed
    end
    return listed ? true : nothing
end

# Why the result of this call of a method of Base need not be a proper value, or `nothing`. If the call is `pure`, then nobody looks at
# the code of the method, else it is checked as a part of the program.
function bck_not_proper(st::BckExtract, idx::Int, args::Vector{Any}, match::MethodMatch, edge, pure::Bool)
    t = st.ir.stmts[idx][:type]
    isa(t, Const) && return bck_proper_value(t.val) ? nothing : bck_bits_msg(typeof(t.val))
    t = widenconst(t)
    bck_is_free(t) && return nothing
    isa(edge, CodeInstance) && isdefined(edge, :rettype) && (t = widenconst(edge.rettype); bck_is_free(t)) && return nothing
    sig = match.spec_types
    known = bck_is_maker(st, sig, args)
    known === true && return nothing
    name = match.method.name
    known === false && return bck_str(BCK_WHY_LENGTH, ": it may be too long to be counted, and then `", name, "` makes a range with a negative length")
    # A method of Base that names the function knows what to give to it, unless that is computed by a method of others, such as `size` for
    # their type of array in `axes(A) = map(unchecked_oneto, size(A))`. If the code is checked, then what it calls is what matters. Without
    # a check of the code, the same is needed for each function in the arguments. The parts of models take the arguments as they are.
    bck_is_named(st, args[1]) &&
        (!pure || !bck_asks_others(Base.startswith(Base.String(name), "_model_") ? sig : (st.fn.mi::MethodInstance).specTypes) &&
            Base.all(a -> bck_is_named(st, a), bck_given_operands(args, sig))) && return nothing
    bck_is_for_all(match.method) || return bck_str(BCK_WHY_INTERNAL, ": `", name, "` makes a `", t, "`, and may not check it")
    return pure ? bck_str(BCK_WHY_UNLISTED, ": `", name, "` makes a `", t, "`, and is not known to return only proper ones") : nothing
end
# Can a method for these arguments get a size, a length or an element of an object of others? That of an array of Base with elements of
# others is known, and a function has none.
function bck_asks_others(@nospecialize(t), depth::Int=0)
    depth > 20 && return true
    t = unwrap_unionall(t)
    isa(t, Union) && return bck_asks_others(t.a, depth + 1) || bck_asks_others(t.b, depth + 1)
    isa(t, TypeVar) && return bck_asks_others(t.ub, depth + 1)
    isvarargtype(t) && return bck_asks_others(unwrapva(t), depth + 1)
    (t === Bottom || isType(t)) && return false
    isa(t, DataType) || return true
    (t <: Function || t <: Array || t <: GenericMemory) && return false
    bck_is_base(t.name.module) && (t === DataType || !isabstracttype(t)) || return true
    for p in t.parameters
        isa(p, Union{Type,TypeVar}) && bck_asks_others(p, depth + 1) && return true
    end
    return false
end
const BCK_WHY_INTERNAL = "an internal function of Base"
const BCK_WHY_UNLISTED = "a function of Base that is not listed"
# The operands that are or may hold functions, except for the one that is called
function bck_given_operands(args::Vector{Any}, @nospecialize(sig))
    fs = Any[]
    ps = (unwrap_unionall(sig)::DataType).parameters
    for i = 2:max(length(args), length(ps))
        p = ps[min(i, length(ps))]
        bck_may_hold_function(isvarargtype(p) ? unwrapva(p) : p) && push!(fs, i <= length(args) ? args[i] : nothing)
    end
    return fs
end
function bck_may_hold_function(@nospecialize(t), depth::Int=0)
    depth > 8 && return true
    t === Bottom && return false
    isa(t, Union) && return bck_may_hold_function(t.a, depth + 1) || bck_may_hold_function(t.b, depth + 1)
    (isa(t, DataType) && isconcretetype(t)) || return true # includes `Type{T}`
    t <: Union{Function,Type} && return true
    (isprimitivetype(t) || t === String || t === Symbol) && return false
    for p in t.parameters
        isa(p, Type) || isa(p, Union{Int,Bool,Symbol}) || bck_is_field_names(p) || return true
    end
    for i = 1:fieldcount(t)
        bck_may_hold_function(fieldtype(t, i), depth + 1) && return true
    end
    return false
end
bck_is_field_names(@nospecialize p) = isa(p, Tuple{Vararg{Symbol}})

# Inference may have called such functions already. Do the ranges in this constant have the fields that their constructors make?
function bck_proper_value(@nospecialize(x), depth::Int=0)
    if isa(x, Base.OneTo)
        return isa(x.stop, Base._BInt) && x.stop >= 0
    elseif isa(x, UnitRange)
        return isa(x.start, Base._BInt) && (x.stop >= x.start || x.stop === Base.unitrange_last(x.start, x.stop))
    elseif isa(x, StepRange{Int,Int})
        x.step == 0 && return false
        return x.stop === Base.steprange_last(x.start, x.step, x.stop)
    elseif isa(x, SubString)
        n = ncodeunits(x.string)
        return x.offset >= 0 && x.ncodeunits >= 0 && x.offset <= n && x.ncodeunits <= n - x.offset
    end
    t = typeof(x)
    (depth > 8 || ismutabletype(t) || isa(x, Type)) && return true
    for i = 1:fieldcount(t)
        isdefined(x, i) && !bck_proper_value(getfield(x, i), depth + 1) && return false
    end
    return true
end
bck_bits_msg(@nospecialize t) = bck_str("bits as a value: they may not be a proper `", t, "`, on which functions of Base rely")

### calls

bck_inbounds(st::BckExtract, idx::Int) = has_flag(st.ir.stmts[idx][:flag], IR_FLAG_INBOUNDS)

function bck_call!(st::BckExtract, idx::Int, args::Vector{Any}, @nospecialize(info::CallInfo), dst::Int)
    ft = bck_type(st, args[1])
    f = singleton_type(ft)
    f === nothing && isa(ft, Const) && (f = ft.val)
    if isa(f, Union{Builtin,IntrinsicFunction})
        return bck_builtin!(st, idx, f, args, info, dst)
    end
    isa(info, MethodResultPure) && (info = info.info)
    argtypes = Any[bck_type(st, a) for a in args]
    why = bck_loose_operand(f, argtypes)
    why === nothing || return bck_bad!(st, :unsupported, why, args)
    argtypes = Any[widenconst(t) for t in argtypes]
    f === nothing && isType(argtypes[1]) && (f = type_parameter(argtypes[1]))
    if f !== nothing && bck_is_known(f) && bck_is_own_call(st.prog, argtypes, info)
        # their constructors do nothing else
        if (f === Base.Generator && length(args) == 3 || f === Base.Iterators.Filter && length(args) == 3) &&
                bck_split!(st, widenconst(st.ir.stmts[idx][:type]), args, dst)
            return
        end
        if f === getindex && length(args) == 3 && (p = bck_parts(st, args[2]); p !== nothing && (p::BckParts).type <: Tuple)
            i = bck_type(st, args[3])
            isa(i, Const) && isa(i.val, Int) && 1 <= i.val <= fieldcount((bck_parts(st, args[2])::BckParts).type) &&
                return bck_getfield!(st, args, dst)
        end
        if f === (!==)
            bck_reads!(st, args, 2, dst)
            return
        end
        if isa(f, Type) && f <: Ptr && length(args) == 2 && argtypes[2] <: Ptr # Ptr{T}(p)
            return bck_cast!(st, idx, args[2])
        end
        if f === reinterpret && !(argtypes[end] <: AbstractArray)
            t = widenconst(st.ir.stmts[idx][:type])
            bck_any_bits_fine(t) || length(args) == 3 && bck_is_named(st, args[1]) && bck_is_named(st, args[2]) ||
                return bck_bad!(st, :unsupported, bck_bits_msg(t), args)
        end
        if f === Base.getproperty && length(args) == 3 && argtypes[2] === Module && isa(st.ir.stmts[idx][:type], Const) &&
                isa(bck_type(st, args[3]), Const)
            return bck_global!(st, dst) # `Module.name`
        end
        s = get(BCK_SPECIAL, f, nothing)
        s === nothing || (bck_special!(st, idx, s, f, args, argtypes, info, dst) && return)
    end
    return bck_generic!(st, idx, f, args, argtypes, info, dst)
end

# Is there a case for this function in `bck_call!`?
bck_is_known(@nospecialize f) = f === Base.Generator || f === Base.Iterators.Filter || f === getindex || f === (!==) || f === reinterpret ||
    isa(f, Type) && f <: Ptr || haskey(BCK_SPECIAL, f)

# The function that statement `i` calls, if it is a builtin function, or if only methods of Julia itself can be called
function bck_called(st::BckExtract, i::Int)
    s = st.ir.stmts[i][:stmt]
    isexpr(s, :call) || return nothing
    ft = bck_type(st, s.args[1])
    f = singleton_type(ft)
    f === nothing && isa(ft, Const) && (f = ft.val)
    f === nothing && isType(ft) && (f = type_parameter(ft))
    (f === nothing || isa(f, Union{Builtin,IntrinsicFunction})) && return f
    argtypes = Any[widenconst(bck_type(st, a)) for a in s.args]
    return bck_is_own_call(st.prog, argtypes, st.ir.stmts[i][:info]) ? f : nothing
end

function bck_generic!(st::BckExtract, idx::Int, @nospecialize(f), args::Vector{Any}, argtypes::Vector{Any},
                      @nospecialize(info::CallInfo), dst::Int)
    prog = st.prog
    if f !== nothing
        e = bck_table_entry(prog, f, argtypes)
        isa(e, String) && return bck_bad!(st, :unsupported, e, args)
        # Without an edge, nothing invalidates this method when somebody else defines one: this is reported as dynamic dispatch below
        isa(info, NoCallInfo) && (e = nothing)
        if e !== nothing
            bck_inbounds(st, idx) && bck_violation!(st.fn, :bounds, idx,
                bck_str("`@inbounds` turns off the bounds check of `", f, "`, and nothing else shows that the index is valid"))
            return bck_trusted_call!(st, idx, e, args, argtypes, dst)
        end
    end
    n = isa(info, NoCallInfo) ? nothing : nsplit(info)
    if n === nothing || n == 0
        return bck_bad!(st, :unsupported, bck_str("dynamic dispatch: the method of `", f === nothing ? argtypes[1] : f,
            "` for (", Base.join(argtypes[2:end], ", "), ") is only known at run time"), args)
    end
    bck_all_found(prog, info) || return bck_bad!(st, :unsupported, bck_unsure_msg(f === nothing ? argtypes[1] : f), args)
    matches = Tuple{MethodMatch,Union{Nothing,CodeInstance}}[]
    k = 0
    for i = 1:n
        for match in getsplit(info, i)
            k += 1
            push!(matches, (match, getedge(info, k)))
        end
    end
    isempty(matches) && return bck_reads!(st, args, 1, dst) # throws a `MethodError`, which refers to them
    if length(matches) == 1
        return bck_match_call!(st, idx, args[1:1] => args[2:end], matches[1][1], matches[1][2], dst)
    end
    h = bck_cur(st).handler
    src = st.cur
    join = bck_newblock!(st, h)
    for (match, edge) in matches
        b = bck_newblock!(st, h)
        push!(st.fn.blocks[src].succs, b)
        st.cur = b
        bck_match_call!(st, idx, args[1:1] => args[2:end], match, edge, dst)
        push!(bck_cur(st).succs, join)
    end
    st.cur = join
    touched = Int[]
    for a in args
        bck_variables!(touched, st, a)
    end
    isempty(touched) || bck_emit!(st, OP_TOUCH, 0, touched)
    return
end

# Calls that cannot touch anything tracked, and are not part of the program
function bck_is_pure(st::BckExtract, idx::Int, match::MethodMatch, edge::Union{Nothing,CodeInstance})
    bck_is_base(match.method) || return false
    edge === nothing && return false
    isdefined(edge, :rettype) && bck_kind(edge.rettype) === BCK_TRACKED && return false
    e = decode_effects(edge.ipo_purity_bits)
    is_inaccessiblememonly(e) || return false
    (is_noub(e) || (e.noub === NOUB_IF_NOINBOUNDS && !bck_inbounds(st, idx))) || return false
    t = unwrap_unionall(match.spec_types)::DataType
    for p in t.parameters
        bck_kind(p) === BCK_TRACKED && return false
        q = isvarargtype(p) ? unwrapva(p) : p
        isa(q, Type) && hasintersect(q, Ptr) && return false
        bck_kind(q) === BCK_SHARED && bck_may_change(q) && return false # it may read a field of it, such as the lock
        bck_base_types(p) || return false
    end
    # The effects can come from a promise of a method that somebody else defined for types of Base
    return edge.min_world <= BCK_OWN_WORLD[] || bck_not_closed(st.prog, match.spec_types, false) === nothing
end

# Are there objects in a shared value of type `t` that have fields to be changed or synchronized?
function bck_may_change(@nospecialize(t), depth::Int=0)
    depth > 8 && return true
    t = unwrap_unionall(t)
    isa(t, Union) && return bck_may_change(t.a, depth + 1) || bck_may_change(t.b, depth + 1)
    isa(t, DataType) || return true
    (t === String || bck_kind(t) === BCK_PLAIN) && return false
    (isabstracttype(t) || ismutabletype(t) || !isconcretetype(t)) && return true
    for i = 1:fieldcount(t)
        bck_may_change(fieldtype(t, i), depth + 1) && return true
    end
    return false
end

# Is it a method of a function that a module of Base exports or declares public, or one that lowering calls?
function bck_is_for_all(m::Method)
    t = unwrap_unionall(m.sig)::DataType
    F = unwrap_unionall(t.parameters[1])
    F === typeof(Core.kwcall) && length(t.parameters) >= 3 && (F = unwrap_unionall(t.parameters[3]))
    isType(F) && (F = unwrap_unionall(type_parameter(F)))
    return isa(F, DataType) && bck_is_public(F)
end
# The same for a type, or the type of a function
function bck_is_public(F::DataType)
    n = F.name
    name = F <: Function ? n.singletonname : n.name
    (contains_is(BCK_LOWERED, name) || Base.ispublic(n.module, name)) && return true
    # The name can be public in Base only
    n.module !== Base && bck_is_base(n.module) && Base.ispublic(Base, name) && isdefined(Base, name) || return false
    x = getglobal(Base, name)
    F <: Function && return isdefined(F, :instance) && x === F.instance
    x = unwrap_unionall(x)
    return isa(x, DataType) && x.name === n
end
const BCK_LOWERED = Symbol[:indexed_iterate, :literal_pow, :structdiff, :broadcasted, :materialize, :materialize!, :dotgetproperty,
                           :Generator, :Filter, :Flatten, :Box]

# Can a value of type `t` bring in a function of Base that is not public? A call of a function whose type is not known is refused anyway.
# With `INTERNAL_NAMED` only those count that have a name in Base, and with `INTERNAL_OBJECT` only closures and other objects.
const INTERNAL_ANY, INTERNAL_NAMED, INTERNAL_OBJECT = 0x00, 0x01, 0x02
bck_has_internal(@nospecialize(t), which::UInt8=INTERNAL_ANY) = bck_has_internal(t, which, IdSet{Any}())
function bck_has_internal(@nospecialize(t), which::UInt8, seen::IdSet{Any})
    t = unwrap_unionall(t)
    isa(t, Union) && return bck_has_internal(t.a, which, seen) || bck_has_internal(t.b, which, seen)
    isa(t, TypeVar) && return bck_has_internal(t.ub, which, seen)
    isvarargtype(t) && return isdefined(t, :T) && bck_has_internal(t.T, which, seen)
    if isType(t)
        T = unwrap_unionall(type_parameter(t))
        return which !== INTERNAL_OBJECT && isa(T, DataType) && bck_is_base(T.name.module) && !bck_is_public(T)
    end
    (isa(t, DataType) && t !== Bottom) || return false
    t in seen && return false
    push!(seen, t)
    length(seen) > 100 && return true
    if t <: Function && t !== typeof(Core.kwcall) && bck_is_base(t.name.module) && !bck_is_public(t)
        name = t.name.singletonname
        named = isdefined(t, :instance) && isdefined(t.name.module, name) && getglobal(t.name.module, name) === t.instance
        (which === INTERNAL_ANY || named === (which === INTERNAL_NAMED)) && return true
    end
    for p in t.parameters
        isa(p, Union{Type,TypeVar}) && bck_has_internal(p, which, seen) && return true
        isa(p, Function) && bck_has_internal(typeof(p), which, seen) && return true
    end
    isconcretetype(t) || return false
    for i = 1:fieldcount(t)
        bck_has_internal(fieldtype(t, i), which, seen) && return true
    end
    return false
end

# Inference takes `@assume_effects :noub` for granted. In Base, functions that are not public have such promises although they do not check their
# arguments, since those that call them do. So what the effects of a method say is only good for anybody who calls it if no such promise is
# behind them. This follows the edges, but not into functions that are for all: those check what they get.
# Returns why the effects cannot be believed, or `nothing`.
function bck_promise(prog::BckProgram, @nospecialize(start))
    known = prog.shared.promises
    first_ = isa(start, CodeInstance) ? get_ci_mi(start) : start::MethodInstance
    haskey(known, first_) && return known[first_]::Union{Nothing,String}
    return known[first_] = _bck_promise(prog, start, first_, known)
end
function _bck_promise(prog::BckProgram, @nospecialize(start), first_::MethodInstance, known::IdDict{Any,Any})
    seen = IdSet{Any}()
    todo = BckReached[BckReached(start, false, false)]
    while !isempty(todo)
        code = pop!(todo).code
        mi = isa(code, CodeInstance) ? get_ci_mi(code) : code::MethodInstance
        mi in seen && continue
        push!(seen, mi)
        length(seen) > 1000 && return bck_str(BCK_WHY_INTERNAL, ": ", first_.specTypes, " can reach too many methods")
        m = mi.def
        isa(m, Method) || return bck_str(BCK_WHY_INTERNAL, ": ", first_.specTypes, " runs code that is not known")
        bck_is_base(m) || continue # it is checked as a call, or refused
        ps = (unwrap_unionall(mi.specTypes)::DataType).parameters
        mi !== first_ && bck_is_for_all(m) && !Base.any(bck_has_internal, ps) && continue
        (get!(() -> bck_has_promise(prog, m), known, m)::Bool) &&
            return bck_str(BCK_WHY_INTERNAL, ": `", first_.def.name, "` relies on `@assume_effects :noub` in `", m.name,
                           "`, which may be wrong for arguments that Base does not give to it")
        ci = isa(code, CodeInstance) ? code : get(code_cache(prog.interp), mi, nothing)
        if isa(ci, CodeInstance) && isdefined(ci, :edges)
            edges = bck_call_edges(prog, m, mi, ci)
        else
            frame = bck_frame(prog, mi)
            frame === nothing && return bck_str(BCK_WHY_INTERNAL, ": ", mi.specTypes, " cannot be inferred")
            edges = materialize_inference_edges(frame.edges)
        end
        bck_push_edges!(todo, prog, edges, false) || return bck_str(BCK_WHY_INTERNAL, ": the edges of `", m.name, "` are not known")
    end
    return nothing
end
# Does this method have an `@assume_effects` that turns off a check, for all of it or for a statement, or an unchecked division?
function bck_has_promise(prog::BckProgram, m::Method)
    bck_is_harmless(m) && return false
    promises(o::EffectsOverride) = o.noub || o.noub_if_noinbounds
    promises(decode_effects_override(m.purity)) && return true
    isdefined(m, :source) || return isdefined(m, :generator)
    src = bck_source(prog, m)
    for i = 1:length(src.code)
        i <= length(src.ssaflags) && promises(decode_statement_effects_override(src.ssaflags[i])) && return true
        stmt = src.code[i]
        bck_names_division(stmt) && return true
        isexpr(stmt, :(=)) && (stmt = stmt.args[2])
        isexpr(stmt, :foreigncall) || continue
        cc = stmt.args[5]
        isa(cc, QuoteNode) && (cc = cc.value)
        isa(cc, SimpleVector) && length(cc) >= 3 && (cc = cc[3])
        isa(cc, Tuple) || continue
        for x in cc
            isa(x, UInt16) && promises(decode_effects_override(x)) && return true
        end
    end
    return false
end

# These functions about names and types were read: nothing in them needs more of the arguments than that they have the right types, and they return
# symbols, types or a `Bool`
const BCK_HARMLESS = Any[Base.diff_names, Base.merge_names, Base.sym_in, Core._typeof_captured_variable, supertype]
bck_is_harmless(m::Method) = bck_is_base(m) &&
    contains_is(BCK_HARMLESS, singleton_type(unwrap_unionall((unwrap_unionall(m.sig)::DataType).parameters[1])))

# Does lowered code name an intrinsic function that divides without a check? The effects do not show that these need another divisor than 0,
# and than -1 for the smallest number. The public functions of Base that use them check this.
function bck_names_division(@nospecialize x)
    isa(x, Expr) && return Base.any(bck_names_division, x.args)
    isa(x, ReturnNode) && return isdefined(x, :val) && bck_names_division(x.val)
    isa(x, QuoteNode) && (x = x.value)
    isa(x, IntrinsicFunction) && return contains_is(BCK_DIVISION, x)
    return isa(x, GlobalRef) && isdefined(Intrinsics, x.name) && contains_is(BCK_DIVISION, getglobal(Intrinsics, x.name))
end
# Does this method have any promise of `@assume_effects`, for all of it or for a statement? `m.purity` does not show the latter. The flags in
# the source are those of the promises, as inference adds its own to a copy.
function bck_has_override(prog::BckProgram, m::Method)
    m.purity == 0x0000 || return true
    isdefined(m, :source) || return isdefined(m, :generator)
    src = bck_source(prog, m)
    mask = (one(UInt32) << NUM_EFFECTS_OVERRIDES - one(UInt32)) << NUM_IR_FLAGS
    return Base.any(flag -> flag & mask != 0, src.ssaflags)
end
# Why a promise of others may be behind this method, which nobody checks, or `nothing`. This follows the edges, but not from code that was
# valid before there were any methods of others.
function bck_calls_override(prog::BckProgram, start::MethodInstance)
    seen = IdSet{Any}()
    todo = BckReached[BckReached(start, false, false)]
    while !isempty(todo)
        code = pop!(todo).code
        mi = isa(code, CodeInstance) ? get_ci_mi(code) : code::MethodInstance
        mi in seen && continue
        push!(seen, mi)
        length(seen) > 1000 && return bck_str(BCK_WHY_PROMISE, ": `", (start.def::Method).name, "` can reach too many methods to look for one")
        m = mi.def
        isa(m, Method) || continue
        bck_is_base(m) || !bck_has_override(prog, m) || return bck_str(BCK_WHY_PROMISE, ": `", m.name,
            "` has one, and nothing shows that it is true. The trusted `", (start.def::Method).name, "` calls it")
        # Then the type of the result that inference has found may be wrong
        Base.any(v -> isa(v, Union{Type,TypeVar}) && bck_is_loose_type(v), mi.sparam_vals) && return bck_str(BCK_WHY_LOOSE, ": the trusted `", (start.def::Method).name, "` gives one to `", m.name, "`")
        ci = isa(code, CodeInstance) ? code : get(code_cache(prog.interp), mi, nothing)
        if isa(ci, CodeInstance) && isdefined(ci, :edges)
            ci.min_world <= BCK_OWN_WORLD[] && continue
            edges = bck_call_edges(prog, m, mi, ci)
        else
            frame = bck_frame(prog, mi)
            frame === nothing && continue
            edges = materialize_inference_edges(frame.edges)
        end
        bck_push_edges!(todo, prog, edges, false)
    end
    return nothing
end
const BCK_WHY_PROMISE = "a promise of `@assume_effects`"

# Why this call of a method of Base may break a precondition that nobody checks, or `nothing`. A method of Base that names the function, and
# all internal functions that it passes on, knows what to do with it. It may also pass on closures: it made them, or this was asked when code of
# others gave them to Base.
function bck_not_for_all(st::BckExtract, args::Vector{Any}, match::MethodMatch, edge)
    ps = (unwrap_unionall(match.spec_types)::DataType).parameters
    if bck_is_named(st, args[1])
        Base.startswith(Base.String(match.method.name), "_model_") && return nothing
        knows = true
        for i = 2:max(length(args), length(ps))
            i > length(ps) && !(length(ps) > 0 && isvarargtype(ps[end])) && break
            bck_has_internal(ps[min(i, length(ps))], INTERNAL_NAMED) && !(i <= length(args) && bck_is_named(st, args[i])) && (knows = false; break)
        end
        knows && return nothing
    end
    bck_is_for_all(match.method) && !Base.any(bck_has_internal, ps) && return nothing
    return bck_promise(st.prog, isa(edge, CodeInstance) ? edge : specialize_method(match))
end

# `direct` is false for `invoke`, which may select another method than a call would
function bck_match_call!(st::BckExtract, idx::Int, call::Pair, match::MethodMatch, edge, dst::Int, direct::Bool=true)
    prog = st.prog
    args = Any[call.first..., call.second...]
    bck_is_harmless(match.method) && return bck_fresh!(st, dst)
    why = bck_is_base(match.method) && bck_method_meta(prog, match.method) === nothing ? bck_not_for_all(st, args, match, edge) : nothing
    # A public function that is given an internal one is not pure, but its code can be checked
    if why === nothing && bck_is_pure(st, idx, match, edge)
        why = bck_not_proper(st, idx, args, match, edge, true)
        why === nothing && (why = bck_loose_result(st, idx, match.method.name, Any[(unwrap_unionall(match.spec_types)::DataType).parameters...]))
        why === nothing || return bck_bad!(st, :unsupported, why, args)
        return bck_fresh!(st, dst)
    end
    # One case of a union split may be in the table
    ps = (unwrap_unionall(match.spec_types)::DataType).parameters
    if !isempty(ps) && !isvarargtype(ps[end]) && length(ps) == length(args) && !isa(match.spec_types, UnionAll) &&
            (direct || (r = bck_one_method(prog, match.spec_types); r !== nothing && r.method === match.method))
        f = singleton_type(ps[1])
        types = Any[ps...]
        e = f === nothing ? nothing : bck_table_entry(prog, f, types)
        isa(e, String) && return bck_bad!(st, :unsupported, e, args, dst)
        e === nothing || return bck_trusted_call!(st, idx, e, args, types, dst)
    end
    bck_inbounds(st, idx) && bck_violation!(st.fn, :bounds, idx,
        bck_str("`@inbounds` may turn off bounds checks in `", match.method.name, "`"))
    if bck_is_base(match.method) && bck_method_meta(prog, match.method) === nothing
        why === nothing || bck_is_for_all(match.method) && (bck_is_base((st.fn.mi::MethodInstance).def::Method) ||
            !Base.any(t -> bck_has_internal(t, INTERNAL_OBJECT), ps)) || return bck_bad!(st, :unsupported, why, args)
        why = bck_not_proper(st, idx, args, match, edge, false)
        why === nothing || return bck_bad!(st, :unsupported, why, args)
    end
    mi = specialize_method(match)
    callee = bck_callee!(prog, mi, :call, st.fn, idx; split=bck_split_args(st, mi, args))
    if callee.status === :trusted
        why = bck_loose_result(st, idx, match.method.name, Any[ps...])
        why === nothing || return bck_bad!(st, :unsupported, why, args)
    end
    return bck_emit_call!(st, idx, OP_CALL, callee, args, dst)
end
# Nobody looks at the code of this function, so it may give a type that it takes out of its arguments to another one, and then the type of the result is wrong
bck_loose_result(st::BckExtract, idx::Int, @nospecialize(f), argtypes::Vector{Any}) =
    bck_loose_operand(f, Any[argtypes..., st.ir.stmts[idx][:type]], true)

# Returns the arguments with the results of these calls instead, or `nothing` if one of them may have another type
function bck_converts!(st::BckExtract, idx::Int, @nospecialize(f), args::Vector{Any}, argtypes::Vector{Any})
    converts = bck_converts(st.prog, f, argtypes)
    isempty(converts) && return args
    args = copy(args)
    for (i, match) in converts
        X = argtypes[i]
        rt = typeinf_type(st.prog.interp, match)
        rt !== nothing && rt <: X || return nothing
        k = bck_kind(X)
        tmp = k === BCK_PLAIN ? 0 : bck_newvar!(st.fn, k === BCK_SHARED, idx)
        callee = bck_callee!(st.prog, specialize_method(match), :call, st.fn, idx)
        bck_emit_call!(st, idx, OP_CALL, callee, Any[convert, bck_converted_to(argtypes[2]), args[i]], tmp)
        args[i] = tmp == 0 ? nothing : BckVar(tmp)
    end
    return args
end

function bck_trusted_call!(st::BckExtract, idx::Int, e::BckTrusted, args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    prog = st.prog
    f = singleton_type(argtypes[1])
    msg = bck_not_for_arguments(st, idx, f, args, argtypes)
    msg === nothing && (msg = bck_loose_result(st, idx, f, argtypes))
    msg === nothing || return bck_bad!(st, :unsupported, msg, args)
    if e.model !== nothing
        push!(prog.trusted, (bck_callee_name(argtypes[1]), Tuple{argtypes...}, e.model))
        caught = bck_catches(prog, Tuple{argtypes...}, GIVEN_CHECKED)
        mt = Any[argtypes...]
        mt[1] = Core.Typeof(e.model)
        r = bck_one_method(prog, Tuple{mt...})
        (r === nothing || !bck_is_base(r.method)) && return bck_bad!(st, :unsupported, bck_str("no model of `", bck_callee_name(argtypes[1]), "` for these types"), args)
        mi = specialize_method(r)
        callee = bck_callee!(prog, mi, :call, st.fn, idx; model=true, split=bck_split_args(st, mi, args))
        return bck_emit_call!(st, idx, OP_CALL, callee, args, dst, caught)
    end
    for t in argtypes
        bck_views!(prog, t, st.fn, idx)
    end
    # Without a model, nothing looks at the calls of functions in the arguments
    for i = 2:length(argtypes)
        bck_has_internal(argtypes[i]) && !(i <= length(args) && bck_is_named(st, args[i])) &&
            return bck_bad!(st, :unsupported, bck_str(BCK_WHY_INTERNAL, ": one is given to `", f, "`"), args)
    end
    contains_is(BCK_SHRINK, f) && push!(prog.shrinks, (argtypes[2], f))
    if f === iterate && length(argtypes) == 3 && !(argtypes[2] <: Union{AbstractArray,Base.AbstractString}) && !bck_is_state(st, args[2], args[3])
        return bck_bad!(st, :unsupported, "the state for `iterate` does not come from `iterate` of the same object", args)
    end
    converted = bck_converts!(st, idx, f, args, argtypes)
    converted === nothing && return bck_bad!(st, :unsupported, bck_str("`convert` for an argument of `", f, "` returns another type"), args)
    args = converted
    rt = dst == 0 ? Nothing : dst > 0 && st.fn.shared[dst] ? String : dst > 0 ? Any : Nothing
    fn = bck_table_fn!(prog, e, argtypes, rt, st.fn, idx)
    return bck_emit_call!(st, idx, OP_CALL, fn, args, dst)
end

# Remember the arrays below the views that a value of type `t` may be
function bck_views!(prog::BckProgram, @nospecialize(t), fn::BckFn, idx::Int)
    for u in uniontypes(unwrap_unionall(t))
        hasintersect(u, Base.SubArray) || continue
        u = unwrap_unionall(u)
        P = isa(u, DataType) && u.name === Base.SubArray.body.body.body.body.body.name ? u.parameters[3] : Any
        isa(P, TypeVar) && (P = P.ub)
        P <: Base.Matrix || push!(prog.views, (P, fn, idx))
    end
    return
end

# What entries of the table need of their arguments, besides the types. Returns why that is not known to hold.
function bck_not_for_arguments(st::BckExtract, idx::Int, @nospecialize(f), args::Vector{Any}, argtypes::Vector{Any})
    f === nothing && isType(argtypes[1]) && (f = type_parameter(argtypes[1]))
    if isa(f, Type)
        T = f
        if T <: Array && length(argtypes) >= 2 && hasintersect(argtypes[2], UndefInitializer)
            for i = 3:length(args)
                n = bck_type(st, args[i])
                isa(n, Const) && n.val === 0 && return nothing
            end
            bck_undef_eltype_fine(T) || bck_filled_next(st, idx, T) || return bck_undef_msg(bck_str("the elements of a new `", T, "`"))
        end
    elseif f === Base.similar
        T = widenconst(st.ir.stmts[idx][:type])
        T === Bottom || bck_undef_eltype_fine(T) || return bck_undef_msg(bck_str("the elements of a new `", T, "`"))
    elseif f === Base.resize!
        n = bck_type(st, args[3])
        isa(n, Const) && n.val === 0 || bck_undef_eltype_fine(argtypes[2]) ||
            return bck_undef_msg(bck_str("the elements that `resize!` adds to a `", argtypes[2], "`"))
    elseif f === Base.collect && hasintersect(argtypes[2], Base.AbstractRange)
        bck_range_counted(st, args[2], argtypes[2], false) ||
            return bck_str(BCK_WHY_LENGTH, ": it may be too long to be counted, and then `collect` writes outside of its result; ",
                           "write `[i for i in r]`, or give it a constant start")
    elseif f === Base.schedule || f === Threads._spawn_set_thrpool
        bck_unstarted(st, idx, args[2]) || return "a task that may have been started: only the method that created it can start it, once"
    end
    return nothing
end
function bck_undef_eltype_fine(@nospecialize T)
    T = unwrap_unionall(T)
    return isa(T, DataType) && bck_is_array(T) && bck_undef_fine(T.parameters[1])
end
# Is the new array filled with a `Bool` by the next statement? That cannot throw, so nobody sees what was in the memory.
function bck_filled_next(st::BckExtract, idx::Int, @nospecialize T)
    T <: Base.Array{Bool} || return false
    for i = idx+1:last(st.ir.cfg.blocks[block_for_inst(st.ir, idx)].stmts)
        s = st.ir.stmts[i][:stmt]
        (s === nothing || isa(s, GlobalRef)) && continue
        return isexpr(s, :call, 3) && bck_called(st, i) === Base.fill! && s.args[2] === SSAValue(idx) &&
            widenconst(bck_type(st, s.args[3])) === Bool
    end
    return false
end

const BCK_WHY_LENGTH = "the length of a range"

# `length` of a range of `Int` is computed modulo 2^64. Is it known that this one has not exactly 2^64 elements, which gives 0, or with
# `strict`, that it has less than 2^63, so that the result is right? A wrong result that is negative is good enough for a function that
# checks it.
function bck_range_counted(st::BckExtract, @nospecialize(r), @nospecialize(t), strict::Bool)
    t <: Base.OneTo{Int} && return true
    t <: Union{UnitRange{Int},StepRange{Int,Int}} || return false
    c = bck_type(st, r)
    if isa(c, Const)
        r = c.val
        isa(r, Union{UnitRange{Int},StepRange{Int,Int}}) && bck_proper_value(r) || return false
        return bck_few(r.start, r.start, r.stop, r.stop, isa(r, UnitRange{Int}) ? 1 : r.step, strict)
    end
    r = bck_base(st, r)
    isa(r, SSAValue) || return false
    s = st.ir[r][:stmt]
    isexpr(s, :call) && bck_called(st, r.id) === (:) || return false
    n = length(s.args) - 1
    (n == 2 || n == 3) || return false
    for i = 1:n
        widenconst(bck_type(st, s.args[i+1])) === Int || return false
    end
    lo, hi = bck_bounds(st, s.args[2])
    lo2, hi2 = bck_bounds(st, s.args[n+1])
    n == 2 && return bck_few(lo, hi, lo2, hi2, 1, strict)
    step = bck_type(st, s.args[3])
    isa(step, Const) && return bck_few(lo, hi, lo2, hi2, step.val::Int, strict)
    # A longer step gives fewer elements
    return !strict && bck_few(lo, hi, lo2, hi2, 1, strict) && bck_few(lo, hi, lo2, hi2, -1, strict)
end
# The same for all ranges with this step, a start in `lo:hi` and an end in `lo2:hi2`
function bck_few(lo::T, hi::T, lo2::T, hi2::T, step::T, strict::Bool) where T<:Union{Int,Int8}
    step == 0 && return true # throws
    step == typemin(T) && return !strict
    a, b = step > 0 ? (lo, hi2) : (lo2, hi)
    b < a && return true # empty
    d = Core.bitcast(unsigned(T), Core.Intrinsics.sub_int(b, a)) # the largest difference
    strict || return !(d == typemax(d) && (step == 1 || step == -1))
    return div(d, Core.bitcast(unsigned(T), step > 0 ? step : -step)) < Core.bitcast(unsigned(T), typemax(T))
end

# The smallest and the largest integer that `x`, an `Int`, may be
function bck_bounds(st::BckExtract, @nospecialize(x))
    all_ = (typemin(Int), typemax(Int))
    c = bck_type(st, x)
    isa(c, Const) && return (c.val::Int, c.val::Int)
    x = bck_base(st, x)
    isa(x, SSAValue) || return all_
    s = st.ir[x][:stmt]
    isexpr(s, :call) && length(s.args) >= 2 || return all_
    f = bck_called(st, x.id)
    if f === Base.length || f === Base.lastindex || f === Base.ncodeunits || f === Base.size
        t = widenconst(bck_type(st, s.args[2]))
        return t !== Bottom && t <: Union{Base._BArr,Base._BStr} ? (0, typemax(Int)) : all_
    elseif length(s.args) == 3 && (f === (*) || f === Base.div || f === Base.rem || f === Base.mod)
        a, b = bck_type(st, s.args[2]), bck_type(st, s.args[3])
        widenconst(a) === Int && widenconst(b) === Int || return all_
        f === (*) && isa(a, Const) && ((a, b) = (b, a))
        isa(b, Const) || return all_
        return bck_bounds_by(f === (*) ? :* : f === Base.div ? :div : f === Base.rem ? :rem : :mod, b.val::Int)
    end
    return all_
end
# What `x * c`, `div(x, c)`, `rem(x, c)` and `mod(x, c)` can be, for any `x`
function bck_bounds_by(f::Symbol, c::T) where T<:Union{Int,Int8}
    m, n = typemin(T), typemax(T)
    if f === :*
        return c & T(1) == T(0) ? (m, n - T(1)) : (m, n) # an even number, also if it wraps around; the largest one is odd
    elseif c == 0 # throws
        return (m, n)
    elseif f === :div
        c == -1 && return (m, n) # for the smallest one it throws
        x, y = div(m, c), div(n, c) # monotonic
        return x < y ? (x, y) : (y, x)
    elseif f === :rem # it has the sign of `x`, and is nearer to 0 than `c`
        c == m && return (-n, n)
        k = (c < 0 ? -c : c) - T(1)
        return (-k, k)
    else # it has the sign of `c`
        return c < 0 ? (c + T(1), T(0)) : (T(0), c - T(1))
    end
end

# Is `x` a task that this method creates, and is it certain that it was not started before the statement `idx`, which starts it or
# changes it? So everything that this method does with it before, which includes a loop back to `idx`, has to be known.
function bck_unstarted(st::BckExtract, idx::Int, @nospecialize(x))
    ir = st.ir
    x = bck_base(st, x)
    isa(x, SSAValue) || return false
    s = ir[x][:stmt]
    isexpr(s, :call) && length(s.args) == 2 && bck_called(st, x.id) === Task || return false
    made = block_for_inst(ir, x.id)
    here = block_for_inst(ir, idx)
    caught = nothing
    for i = 1:length(ir.stmts)
        s = ir.stmts[i][:stmt]
        (isa(s, PiNode) || isa(s, SSAValue)) && continue # the same task, see `bck_base`
        used = false
        for u in userefs(s)
            y = u[]
            isa(y, SSAValue) && bck_base(st, y) === x && (used = true)
        end
        used && !bck_is_task_setup(st, i, x) || continue
        # Can this run after the task was made and before the statement `idx`?
        b = block_for_inst(ir, i)
        i < idx && b == here && return false
        caught === nothing && (caught = bck_catch_blocks(st))
        for j in ir.cfg.blocks[b].succs
            bck_leads_to(ir.cfg, caught, j, here, made) && return false
        end
        for j in caught[b]
            bck_leads_to(ir.cfg, caught, j, here, made) && return false
        end
    end
    return true
end
# Does statement `k` only look at the new task `x`, or change how it is started?
function bck_is_task_setup(st::BckExtract, k::Int, x::SSAValue)
    s = st.ir.stmts[k][:stmt]
    isexpr(s, :call) && length(s.args) >= 2 && bck_base(st, s.args[2]) === x || return false
    for i = 1:length(s.args)
        i == 2 || bck_base(st, s.args[i]) !== x || return false
    end
    f = bck_called(st, k)
    if f === Core.setfield! || f === Base.setproperty!
        name = length(s.args) >= 4 ? bck_type(st, s.args[3]) : nothing
        return isa(name, Const) && name.val === :sticky
    end
    return f !== nothing && contains_is(BCK_TASK_SETUP, f)
end
# For each block, the handlers that an exception in it may lead to
function bck_catch_blocks(st::BckExtract)
    to = Vector{Int}[Int[] for _ = 1:length(st.ir.cfg.blocks)]
    st.handlers === nothing && return to
    for b = 1:length(to), i in st.ir.cfg.blocks[b].stmts
        h = gethandler(st.handlers, i)
        h === nothing && continue
        dest = (st.ir.stmts[h.enter_idx][:stmt]::EnterNode).catch_dest
        dest == 0 || dest in to[b] || push!(to[b], dest)
    end
    return to
end
# Is there a path from the start of block `a` to block `b` that does not go through `through`?
function bck_leads_to(cfg::CFG, caught::Vector{Vector{Int}}, a::Int, b::Int, through::Int)
    seen = BitSet()
    work = Int[a]
    while !isempty(work)
        x = pop!(work)
        (x == through || x in seen) && continue
        x == b && return true
        push!(seen, x)
        append!(work, cfg.blocks[x].succs)
        append!(work, caught[x])
    end
    return false
end

# Some iterators do not check the position that they are given. Is `x` a result of `iterate` for the same object `c`?
function bck_is_state(st::BckExtract, @nospecialize(c), @nospecialize(x))
    ir = st.ir
    c = bck_base(st, c)
    # `c` can be a new object each time that its statement is executed. A value whose definition is strictly dominated by
    # that statement is newer than the object.
    isa(c, Argument) || isa(c, SSAValue) || return false
    cb = isa(c, SSAValue) ? block_for_inst(ir, c.id) : 0
    cb != 0 && st.domtree === nothing && (st.domtree = construct_domtree(ir))
    x = bck_base(st, x)
    isa(x, SSAValue) || return false
    s = ir[x][:stmt]
    isexpr(s, :call) && length(s.args) >= 3 || return false
    f = bck_called(st, x.id)
    (f === Core.getfield || f === getindex || f === getproperty) || return false
    i = bck_type(st, s.args[3])
    isa(i, Const) && i.val === 2 || return false
    todo = Any[bck_base(st, s.args[2])]
    seen = BitSet()
    while !isempty(todo)
        y = pop!(todo)
        isa(y, SSAValue) || return false
        y.id in seen && continue
        push!(seen, y.id)
        s = ir[y][:stmt]
        if isa(s, PhiNode)
            if cb != 0
                pb = block_for_inst(ir, y.id)
                (pb != cb && dominates(st.domtree::DomTree, cb, pb)) || return false
            end
            for k = 1:length(s.values)
                isassigned(s.values, k) || continue
                push!(todo, bck_base(st, s.values[k]))
            end
        else
            isexpr(s, :call) && length(s.args) >= 2 && bck_called(st, y.id) === iterate && bck_base(st, s.args[2]) === c || return false
        end
    end
    return true
end

# The arguments that are passed in parts
function bck_split_args(st::BckExtract, mi::MethodInstance, args::Vector{Any})
    split = BitSet()
    m = mi.def::Method
    bck_method_meta(st.prog, m) === nothing || return split # signatures are about whole arguments
    ts = nothing
    for i = 1:min(length(args), Int(m.nargs) - m.isva)
        p = bck_parts(st, args[i])
        p === nothing && continue
        ts === nothing && (ts = bck_param_types(mi))
        ts[i] === p.type && push!(split, i)
    end
    return split
end

# The variables that are passed for the parameters of `fn`
function bck_arguments!(st::BckExtract, idx::Int, fn::BckFn, args::Vector{Any})
    n = length(fn.argtypes)
    vs = zeros_int(length(fn.params))
    given = Int[]
    for (i, a) in enumerate(args)
        push!(given, i <= n && fn.parts[i] !== nothing ? 0 : bck_use!(st, a))
    end
    k = n
    for i = 1:n
        fn.parts[i] === nothing && continue
        k = bck_pair_parts!(vs, st, fn, k, fn.parts[i]::BckParts, bck_parts(st, args[i])::BckParts)
    end
    if fn.isva && !(fn.mi === nothing)
        rest = Int[]
        for i = n:length(given)
            v = given[i]
            v > 0 && st.fn.ptrk[v] == -1 && push!(rest, v)
        end
        resize!(given, min(length(given), n - 1))
        while length(given) < n - 1
            push!(given, 0)
        end
        if isempty(rest)
            push!(given, 0)
        else
            sh = bck_kind(fn.argtypes[n]) !== BCK_TRACKED
            t = bck_newvar!(st.fn, sh, idx)
            bck_emit!(st, OP_COPY, t, rest)
            push!(given, t)
        end
    end
    for i = 1:n
        p = fn.params[i]
        p == 0 && continue
        v = i <= length(given) ? given[i] : 0
        if fn.ptrk[p] != -1
            if v <= 0 || st.fn.ptrk[v] == -1
                a = i <= length(args) ? args[i] : nothing
                why = isa(a, SSAValue) ? get(st.wild, a.id, "it has no known origin") : "it has no known origin"
                bck_violation!(st.fn, :dangling_pointer, idx, bck_str("a pointer is passed on, but ", why))
                return nothing
            end
            vs[i] = v
            continue
        end
        v == V_WILDPTR && (v = 0)
        v > 0 && st.fn.ptrk[v] != -1 && (v = 0)
        if v == 0
            vs[i] = 0
        elseif fn.shared[p] && !st.fn.shared[v]
            t = bck_newvar!(st.fn, true, idx)
            bck_emit!(st, OP_COPY, t, Int[v])
            vs[i] = t
        else
            vs[i] = v
        end
    end
    return vs
end

# The parameters `k+1`, `k+2`, ... are the parts in `p`, and `x` has the variables for them. Returns the last one.
function bck_pair_parts!(vs::Vector{Int}, st::BckExtract, fn::BckFn, k::Int, p::BckParts, x::BckParts)
    for i = 1:length(p.fields)
        a, b = p.fields[i], x.fields[i]
        if isa(a, BckParts)
            if !isa(b, BckParts)
                # the caller has one variable for all of them
                qs = Int[]
                bck_each_part(q -> push!(qs, q), a)
                for q in qs
                    k += 1
                    vs[k] = bck_part_of!(st, b, fn.shared[q])
                end
                continue
            end
            k = bck_pair_parts!(vs, st, fn, k, a, b)
        elseif a != 0
            k += 1
            if isa(b, BckParts)
                t = bck_newvar!(st.fn, fn.shared[a], st.idx)
                w = Int[]
                bck_each_part(v -> push!(w, v), b)
                bck_copy!(st, t, w)
                vs[k] = t
            else
                vs[k] = b > 0 && fn.shared[a] && !st.fn.shared[b] ? bck_part_of!(st, b, true) : b
            end
        end
    end
    return k
end
function bck_part_of!(st::BckExtract, v::Int, shared::Bool)
    v > 0 || return 0
    t = bck_newvar!(st.fn, shared, st.idx)
    bck_emit!(st, OP_COPY, t, Int[v])
    return t
end

function bck_emit_call!(st::BckExtract, idx::Int, kind::UInt8, fn::BckFn, args::Vector{Any}, dst::Int, caught::Bool=false)
    if fn.mi !== nothing && kind === OP_CALL
        why = bck_owned_undef(fn.mi::MethodInstance)
        why === nothing || return bck_bad!(st, :unsupported, why, args)
    end
    vs = bck_arguments!(st, idx, fn, args)
    if vs === nothing
        return bck_bad!(st, :unsupported, "this call is not checked", args)
    end
    bck_emit!(st, kind, max(dst, 0), vs; fn, a=Int(caught))
    return
end

# The elements of a new `Owned{T}` are not initialized either
function bck_owned_undef(mi::MethodInstance)
    F = unwrap_unionall((unwrap_unionall(mi.specTypes)::DataType).parameters[1])
    isType(F) || return nothing
    for T in uniontypes(unwrap_unionall(type_parameter(F)))
        T = unwrap_unionall(T)
        isa(T, DataType) && T.name === Base.Owned.body.name && !bck_undef_fine(T.parameters[1]) &&
            return bck_undef_msg(bck_str("the elements of a new `", T, "`"))
    end
    return nothing
end

# f(xs...)
function bck_apply!(st::BckExtract, idx::Int, args::Vector{Any}, @nospecialize(info::CallInfo), dst::Int)
    f = singleton_type(bck_type(st, args[3]))
    (isa(info, ApplyCallInfo) || isa(info, UnionSplitApplyCallInfo) || isa(f, Builtin)) || return bck_bad!(st, :unsupported, "a call with `...` cannot be resolved", args)
    # The operands, with an entry for each element of a tuple
    types = Any[widenconst(bck_type(st, args[3]))]
    vals = Any[args[3]]
    for i = 4:length(args)
        t = widenconst(bck_type(st, args[i]))
        (isa(t, DataType) && t.name === Tuple.name && !isvatuple(t)) ||
            return bck_bad!(st, :unsupported, bck_str("`...` of a `", t, "` is not supported"), args)
        v = bck_use!(st, args[i])
        for p in t.parameters
            push!(types, p)
            if bck_kind(p) === BCK_PLAIN || v <= 0
                push!(vals, nothing)
            else
                d = bck_newvar!(st.fn, bck_kind(p) === BCK_SHARED, idx)
                bck_emit!(st, OP_LOAD, d, Int[v])
                push!(vals, BckVar(d))
            end
        end
    end
    if isa(f, Builtin)
        f === Core.tuple || return bck_bad!(st, :unsupported, bck_str("`", f, "(xs...)` is not supported"), args)
        vs = Int[]
        for v in vals
            isa(v, BckVar) && push!(vs, v.v)
        end
        return bck_copy!(st, dst, vs)
    end
    if isa(info, UnionSplitApplyCallInfo)
        length(info.infos) == 1 || return bck_bad!(st, :unsupported, "a call with `...` cannot be resolved", args)
        info = info.infos[1]
    end
    why = bck_loose_operand(f, types)
    why === nothing || return bck_bad!(st, :unsupported, why, args)
    call = info.call
    isa(call, MethodResultPure) && (call = call.info)
    # As in `bck_generic!`, nothing would invalidate this method when somebody else defines one
    isa(call, NoCallInfo) && return bck_bad!(st, :unsupported, "a call with `...` whose method is only known at run time", args)
    e = f === nothing ? nothing : bck_table_entry(st.prog, f, types)
    isa(e, String) && return bck_bad!(st, :unsupported, e, args)
    if e !== nothing
        bck_inbounds(st, idx) && bck_violation!(st.fn, :bounds, idx, bck_str("`@inbounds` turns off the bounds check of `", f, "`"))
        return bck_trusted_call!(st, idx, e, vals, types, dst)
    end
    bck_all_found(st.prog, call) || return bck_bad!(st, :unsupported, bck_unsure_msg(f === nothing ? types[1] : f), args)
    ns = nsplit(call)
    (ns === 1 && length(getsplit(call, 1)) == 1) || return bck_bad!(st, :unsupported, "a call with `...` has several possible methods", args)
    return bck_match_call!(st, idx, vals[1:1] => vals[2:end], getsplit(call, 1)[1], getedge(call, 1), dst)
end

# An operand that is a variable already
struct BckVar
    v::Int
end
bck_lookup(::BckExtract, x::BckVar) = x.v
bck_type(::BckExtract, ::BckVar) = Any

### functions with an operation of their own

# Those that may call methods of others
const BCK_CLOSED_SPECIAL = Symbol[:pointer, :unsafe_load, :unsafe_store, :finalizer, :Task, :fetch, :send, :recv, :newlocked,
                                  :broadcasted, :materialize, :materialize!, :drop]
# Those that call the functions in their arguments
const BCK_CALLING_SPECIAL = Symbol[:finalizer, :Task, :broadcasted, :materialize, :materialize!]

function bck_special!(st::BckExtract, idx::Int, what::Symbol, @nospecialize(f), args::Vector{Any}, argtypes::Vector{Any},
                      @nospecialize(info::CallInfo), dst::Int)
    na = length(args) - 1
    if contains_is(BCK_CLOSED_SPECIAL, what)
        converts = Any[c.second.spec_types for c in bck_converts(st.prog, f, argtypes)]
        why = bck_not_closed(st.prog, Tuple{argtypes...}, contains_is(BCK_CALLING_SPECIAL, what), converts)
        if why !== nothing
            bck_bad!(st, :unsupported, why, args)
            return true
        end
    end
    if what === :getproperty
        (na == 2 || na == 3 && isa(bck_type(st, args[4]), Const)) && bck_default_method(info) || return false
        isa(bck_type(st, args[3]), Const) || return false
        bck_getfield!(st, args, dst)
        return true
    elseif what === :setproperty
        if na == 3 && argtypes[2] === Task && argtypes[4] === Bool # it has a method of its own
            fc = bck_type(st, args[3])
            isa(fc, Const) && fc.val === :sticky || return false
            why = bck_not_settable(st, args)
            why === nothing || (bck_bad!(st, :unsupported, why, args); return true)
            bck_write_effect!(st, args[2], nothing, false, args)
            return true
        end
        (na == 3 && bck_default_method(info)) || return false
        t = bck_object_type(st, args[2])
        fc = bck_type(st, args[3])
        (t !== nothing && isa(fc, Const)) || return false
        i = try_compute_fieldidx(t, fc.val)
        i === nothing && return false
        ft = fieldtype(widenconst(bck_type(st, args[2])), i)
        if argtypes[4] <: ft
            bck_setfield!(st, args, dst)
        else
            # setfield!(x, f, convert(ft, v))
            why = bck_not_settable(st, args)
            why === nothing || (bck_bad!(st, :unsupported, why, args); return true)
            r = bck_one_method(st.prog, Tuple{typeof(convert),bck_type_of_type(ft),argtypes[4]})
            r === nothing && return false
            k = bck_kind(ft)
            tmp = k === BCK_PLAIN ? 0 : bck_newvar!(st.fn, k === BCK_SHARED, idx)
            if !(bck_is_base(r.method) && bck_base_types(argtypes[4]) && bck_base_types(ft) && bck_kind(argtypes[4]) === BCK_PLAIN)
                bck_emit_call!(st, idx, OP_CALL, bck_callee!(st.prog, specialize_method(r), :call, st.fn, idx), Any[convert, ft, args[4]], tmp)
            else
                bck_fresh!(st, tmp)
            end
            bck_write_effect!(st, args[2], tmp == 0 ? nothing : BckVar(tmp), false, args)
            dst > 0 && bck_copy!(st, dst, bck_uses!(st, args, 4, 4))
        end
        return true
    elseif what === :rethrow
        na == 0 || return false
        return true
    elseif what === :number # in models
        argtypes[2] <: Base._BNum || bck_bad!(st, :unsupported, bck_str("a function that has to return a number returns a `", argtypes[2], "`"), args)
        return true
    elseif what === :key # in models
        argtypes[2] <: Base._BSort || bck_bad!(st, :unsupported, bck_str("the comparison of keys of type `", argtypes[2], "` may run any code"), args)
        return true
    elseif what === :cast # convert(Ptr{T}, p) or reinterpret(Ptr{T}, p)
        (na == 2 && argtypes[3] <: Ptr && widenconst(st.ir.stmts[idx][:type]) <: Ptr) || return false
        bck_cast!(st, idx, args[3])
        return true
    elseif what === :unchecked # the guard of `@own`
        return true
    elseif what === :guard
        bck_fresh!(st, dst)
        return true
    elseif what === :pointer
        bck_pointer!(st, idx, f, args, argtypes, dst)
        return true
    elseif what === :unsafe_load || what === :unsafe_store
        return bck_deref!(st, idx, what === :unsafe_store, args, argtypes, dst)
    elseif what === :finalizer
        na == 2 || return false
        bck_finalizer!(st, idx, args, argtypes, dst)
        return true
    elseif what === :Task
        na == 1 || return false
        r = bck_one_method(st.prog, Tuple{argtypes[2]})
        if r === nothing
            bck_bad!(st, :unsupported, "the code of the task is not known", args)
            return true
        end
        why = bck_is_base(r.method) ? bck_not_for_all(st, args[2:2], r, nothing) : nothing
        why === nothing || (bck_bad!(st, :unsupported, why, args); return true)
        bck_inbounds(st, idx) && bck_violation!(st.fn, :bounds, idx, "`@inbounds` around a task")
        mi = specialize_method(r)
        fn = bck_callee!(st.prog, mi, :spawn, st.fn, idx; split=bck_split_args(st, mi, args[2:2]))
        d = dst > 0 ? dst : bck_newvar!(st.fn, false, idx)
        bck_emit_call!(st, idx, OP_SPAWN, fn, args[2:2], d)
        return true
    elseif what === :fetch
        (na == 1 && argtypes[2] <: Task) || return false
        v = bck_use!(st, args[2])
        d = dst > 0 ? dst : bck_newvar!(st.fn, false, idx)
        bck_emit!(st, OP_JOIN, d, Int[v])
        return true
    elseif what === :send # f(channel, x)
        (na == 2 && bck_kind(argtypes[2]) === BCK_SHARED && bck_channel_types(argtypes[2], argtypes[3])) || return false
        converted = bck_converts!(st, idx, f, args, argtypes)
        if converted === nothing
            bck_bad!(st, :unsupported, bck_str("`convert` for an argument of `", f, "` returns another type"), args)
            return true
        end
        args = converted
        l = bck_use!(st, args[2])
        x = bck_use!(st, args[3])
        # `put!` returns the value, but it belongs to somebody else then
        bck_copy!(st, dst, x > 0 ? Int[x] : NO_ARGS)
        if x > 0 && st.fn.ptrk[x] == -1
            bck_emit!(st, OP_SEND, 0, Int[l, x])
        else
            bck_emit!(st, OP_READ, 0, Int[l])
        end
        return true
    elseif what === :recv
        ((na == 1 || na == 2) && bck_kind(argtypes[2]) === BCK_SHARED && bck_channel_types(argtypes[2], Bottom)) || return false
        l = bck_use!(st, args[2])
        dst > 0 ? bck_emit!(st, OP_RECV, dst, Int[l]) : bck_emit!(st, OP_READ, 0, Int[l])
        return true
    elseif what === :newlocked # Locked(x)
        na == 1 || return false
        x = bck_use!(st, args[2])
        dst > 0 || (dst = bck_newvar!(st.fn, true, idx))
        bck_emit!(st, OP_ALLOC, dst, NO_ARGS)
        x > 0 && bck_emit!(st, OP_SEND, 0, Int[dst, x])
        return true
    elseif what === :broadcasted
        return bck_broadcasted!(st, idx, args, argtypes, dst)
    elseif what === :materialize || what === :materialize!
        return bck_materialize!(st, idx, what === :materialize!, args, argtypes, dst)
    elseif what === :drop
        na == 1 || return false
        x = bck_use!(st, args[2])
        x > 0 && !st.fn.shared[x] && bck_emit!(st, OP_RELEASE, 0, Int[x])
        return true
    end
    return false
end

### broadcasting
#
# `x .+ f.(y)` is `materialize(broadcasted(+, x, broadcasted(f, y)))`. Base reads the elements without bounds checks, after
# it has checked the sizes, and makes a copy if the destination overlaps with an operand. If the operands are arrays of
# numbers, and the functions are from Base, then nothing else can happen. Another function is checked like a call.

bck_broadcast_function(@nospecialize F) = isa(F, DataType) &&
    (isType(F) ? (T = type_parameter(F); isa(T, DataType) && T <: Base._BNum) : issingletontype(F) && F <: Function)
bck_base_function(@nospecialize F) = isType(F) || bck_is_base((F::DataType).name.module)

# May this be an operand, or the whole expression?
function bck_broadcastable(@nospecialize(t), nested::Bool=true)
    isa(t, DataType) && isconcretetype(t) || return false
    if t <: Base.Broadcast.Broadcasted
        nested || return false
        t.parameters[1] <: Base.Broadcast.DefaultArrayStyle && bck_broadcast_function(t.parameters[3]) || return false
        A = t.parameters[4]
        isa(A, DataType) && A.name === Tuple.name || return false
        for p in A.parameters
            bck_broadcastable(p) || return false
        end
        return true
    end
    t <: Union{Base._BNum,Base._BRange} && return true
    t <: Base._BArr && return t.parameters[1] <: Base._BNum
    t <: BitArray && return true
    if t.name === Base.RefValue.body.name # what Base puts around scalars that are not numbers
        p = t.parameters[1]
        return isa(p, DataType) && (p <: Val || bck_broadcast_function(p))
    end
    return false
end

# The type of the elements, if it is known to be a number
function bck_broadcast_eltype(st::BckExtract, @nospecialize t)
    if t <: Base.Broadcast.Broadcasted
        R = bck_broadcast_call(st, t.parameters[3], Any[t.parameters[4].parameters...])
        return R === nothing ? nothing : R[2]
    end
    t <: Base._BNum && return t
    t.name === Base.RefValue.body.name && return t.parameters[1]
    return t <: AbstractArray ? eltype(t) : nothing
end
# The method that is called for each element, and what it returns
function bck_broadcast_call(st::BckExtract, @nospecialize(F), args::Vector{Any})
    types = Any[F]
    for a in args
        E = bck_broadcast_eltype(st, a)
        E === nothing && return nothing
        push!(types, E)
    end
    r = bck_one_method(st.prog, Tuple{types...})
    r === nothing && return nothing
    mi = specialize_method(r)
    rt = bck_return_type(st.prog, mi)
    return isconcretetype(rt) && rt <: Base._BNum ? (mi, rt) : nothing
end

function bck_broadcasted!(st::BckExtract, idx::Int, args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    t = widenconst(st.ir.stmts[idx][:type])
    bck_kind(t) === BCK_PLAIN && dst == 0 && isconcretetype(t) && t <: Base._BRange && return true # a range that is computed at once
    (bck_broadcastable(t) && t <: Base.Broadcast.Broadcasted && length(args) >= 3) || return false
    F = t.parameters[3]
    if !bck_base_function(F)
        c = bck_broadcast_call(st, F, Any[t.parameters[4].parameters...])
        c === nothing && return false
        callee = bck_callee!(st.prog, c[1], :call, st.fn, idx)
        length(callee.params) == length(args) - 1 || return false
        bck_emit!(st, OP_CALL, 0, zeros_int(length(callee.params)); fn=callee)
    end
    dst > 0 || return true
    A = t.parameters[4]::DataType
    operands = Any[]
    for i = 3:length(args)
        p = bck_parts(st, args[i])
        v = p === nothing ? bck_use!(st, args[i]) : 0
        push!(operands, p === nothing ? max(v, 0) : p)
    end
    if length(operands) == length(A.parameters) && dst == st.vars[idx]
        # the fields `style`, `f`, `args` and `axes`
        st.parts[idx] = BckParts(t, Any[0, 0, BckParts(A, operands), 0])
    else
        bck_copy!(st, dst, bck_uses!(st, args, 3))
    end
    return true
end

function bck_broadcast_views!(st::BckExtract, @nospecialize t)
    if t <: Base.Broadcast.Broadcasted
        for p in t.parameters[4].parameters
            bck_broadcast_views!(st, p)
        end
    else
        bck_views!(st.prog, t, st.fn, st.idx)
    end
    return
end

const BCK_BROADCAST = BckTrusted(Tuple, Any[:borrow], :fresh, "checks the sizes, and applies functions to numbers", nothing)

# materialize(bc) or materialize!(dest, bc)
function bck_materialize!(st::BckExtract, idx::Int, change::Bool, args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    b = change ? 3 : 2
    length(args) == b || return false
    t = argtypes[b]
    bck_broadcastable(t) && (change || t <: Base.Broadcast.Broadcasted) || return false
    if bck_has_internal(t)
        bck_bad!(st, :unsupported, bck_str(BCK_WHY_INTERNAL, ": one is broadcast in a `", t, "`"), args)
        return true
    end
    rt = widenconst(st.ir.stmts[idx][:type])
    if change
        d = argtypes[2]
        isconcretetype(d) && (d <: Base._BArr && d.parameters[1] <: Base._BNum || d <: BitArray) || return false
        bck_broadcast_views!(st, d)
    else
        isconcretetype(rt) && (rt <: Base._BNum || rt <: BitArray || bck_is_array(rt) && rt.parameters[1] <: Base._BNum) || return false
    end
    bck_broadcast_views!(st, t)
    vs = bck_variables!(Int[0], st, args[b])
    types = Any[argtypes[1]]
    for i = 2:length(vs)
        push!(types, AbstractArray)
    end
    fn = bck_table_fn!(st.prog, BCK_BROADCAST, types, change || dst <= 0 ? Nothing : Any, st.fn, idx)
    # The types of the parts do not say which handlers there are, but those of the whole arguments do
    haskey(st.prog.bykey, fn) || (st.prog.bykey[fn] = bck_no_caught())
    bck_emit!(st, OP_CALL, change ? 0 : max(dst, 0), vs; fn, a=Int(bck_catches(st.prog, Tuple{argtypes...}, GIVEN_CHECKED)))
    if change
        bck_write_effect!(st, args[2], nothing, false, args)
        dst > 0 && bck_copy!(st, dst, bck_uses!(st, args, 2, 2))
    end
    return true
end

function bck_channel_types(@nospecialize(c), @nospecialize(x))
    u = unwrap_unionall(c)
    isa(u, DataType) && length(u.parameters) >= 1 || return false
    T = u.parameters[1]
    return isa(T, Type) && x <: T
end

# Is this the method of `getproperty` or `setproperty!` for all types?
function bck_default_method(@nospecialize info::CallInfo)
    n = isa(info, NoCallInfo) ? nothing : nsplit(info)
    n === nothing && return false
    for i = 1:n
        for match in getsplit(info, i)
            bck_is_base(match.method) || return false
            t = unwrap_unionall(match.method.sig)::DataType
            (t.parameters[2] === Any || t.parameters[2] === Tuple) || return false
        end
    end
    return true
end

function bck_pointer!(st::BckExtract, idx::Int, @nospecialize(f), args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    a = f === unsafe_convert ? 3 : 2
    if length(args) < a || !(widenconst(st.ir.stmts[idx][:type]) <: Ptr)
        return bck_bad!(st, :unsupported, "this conversion to a pointer is not supported", args)
    end
    v = bck_use!(st, args[a])
    v == V_WILDPTR && return
    v == 0 && return
    if st.fn.ptrk[v] != -1
        bck_cast!(st, idx, args[a]) # a pointer from a pointer
        return
    end
    # which preserve region protects it?
    st.domtree === nothing && (st.domtree = construct_domtree(st.ir))
    base = bck_base(st, args[a])
    k = 0
    for (i, x, t) in st.preserves
        x === base || continue
        b1, b2 = block_for_inst(st.ir, i), block_for_inst(st.ir, idx)
        (b1 == b2 ? i < idx : dominates(st.domtree, b1, b2)) && (k = t)
    end
    if k == 0
        st.wild[idx] = "its object is not in a `GC.@preserve` around it"
        bck_emit!(st, OP_READ, 0, Int[v])
        return
    end
    # how many bytes are known to be valid?
    n = 0
    at = unwrap_unionall(argtypes[a])
    if f === Base.pointer_from_objref || (f === Base.unsafe_convert && at <: Ref)
        if isa(at, DataType) && isconcretetype(at) && !(bck_is_array(at) || bck_is_memory(at) || at === String)
            allplain = datatype_pointerfree(at)
            n = allplain ? Core.sizeof(at) : 0
        end
    elseif length(args) == 3 && a == 2 && get(BCK_SPECIAL, f, nothing) === :pointer && isa(bck_type(st, args[3]), Const) &&
           isdefined(Base, :checked_pointer) && f === getfield(Base, :checked_pointer)
        c = (bck_type(st, args[3])::Const).val
        rt = unwrap_unionall(widenconst(st.ir.stmts[idx][:type]))::DataType
        T = rt.parameters[1]
        isa(c, Int) && 0 < c < 1099511627776 && isa(T, DataType) && isbitstype(T) && (n = c * Core.sizeof(T))
    end
    p = bck_newvar!(st.fn, st.fn.shared[v], idx; ptrk=k, ptrn=n)
    st.vars[idx] = p
    bck_emit!(st, OP_PTR, p, Int[k])
    return
end

# Is every pattern of bits a value of this type? Not for `Bool`, and not for pointers.
function bck_any_bits(@nospecialize(T), depth::Int=0)
    isa(T, DataType) && isconcretetype(T) && depth < 8 || return false
    T <: Base._BNum && return T !== Bool # also complex numbers
    (!bck_is_base(T.name.module) || T.name === Tuple.name || T.name === Base.RefValue.body.name) && fieldcount(T) > 0 || return false
    for i = 1:fieldcount(T)
        (isfieldatomic(T, i) || !bck_any_bits(fieldtype(T, i), depth + 1)) && return false
    end
    return true
end

# The pointer `x` with another element type
function bck_cast!(st::BckExtract, idx::Int, @nospecialize x)
    v = bck_lookup(st, x)
    (v > 0 && st.fn.ptrk[v] != -1) || return nothing # `st.vars[idx]` stays a pointer that nothing is known about
    elty(@nospecialize t) = (u = unwrap_unionall(widenconst(t)); isa(u, DataType) && u.name === Ptr.body.name ? u.parameters[1] : Union{})
    from, to = elty(bck_type(st, x)), elty(st.ir.stmts[idx][:type])
    if from === Nothing
        # the object that it points to
        s = st.fn.ssa[v]
        stmt = s > 0 ? st.ir.stmts[s][:stmt] : nothing
        isexpr(stmt, :call, 2) && bck_called(st, s) === Base.pointer_from_objref &&
            (from = widenconst(bck_type(st, stmt.args[2])))
    end
    if to === from || to === Nothing || (bck_any_bits(from) && bck_any_bits(to))
        st.vars[idx] = v
    else
        st.wild[idx] = bck_str("a cast from `", from, "` to `", to, "` may create values that are not valid; only casts between numbers are supported")
    end
    return nothing
end

function bck_deref!(st::BckExtract, idx::Int, w::Bool, args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    pt = unwrap_unionall(argtypes[2])
    (isa(pt, DataType) && pt.name === Ptr.body.name) || return false
    T = pt.parameters[1]
    if !(isa(T, DataType) && isbitstype(T)) || dst > 0
        bck_bad!(st, :unsupported, "only plain data can be accessed through a pointer", args)
        return true
    end
    iarg = w ? 4 : 3
    i = length(args) >= iarg ? bck_type(st, args[iarg]) : Const(1)
    p = bck_lookup(st, args[2])
    if p <= 0 || st.fn.ptrk[p] == -1
        a = args[2]
        why = isa(a, SSAValue) ? get(st.wild, a.id, "the pointer has no known origin") : "the pointer has no known origin"
        bck_violation!(st.fn, :dangling_pointer, idx, bck_str("the pointer may be dangling: ", why))
        return true
    end
    if w
        x = argtypes[3]
        if !(x <: T || (bck_base_types(x) && bck_base_types(T) && bck_kind(x) === BCK_PLAIN))
            bck_bad!(st, :unsupported, "a value is converted by code that is not known", args)
            return true
        end
    end
    if !(isa(i, Const) && isa(i.val, Int) && 0 < i.val < 1099511627776)
        bck_violation!(st.fn, :bounds, idx, "the offset of an access through a pointer is not a literal")
        return true
    end
    off = (i.val - 1) * Core.sizeof(T)
    bck_emit!(st, OP_PACC, 0, Int[p]; a=off, b=Core.sizeof(T), w)
    return true
end

function bck_finalizer!(st::BckExtract, idx::Int, args::Vector{Any}, argtypes::Vector{Any}, dst::Int)
    x = bck_use!(st, args[3])
    f = argtypes[2]
    if f <: Ptr || !issingletontype(f)
        return bck_bad!(st, :finalizer, "a finalizer has to be a Julia function that captures nothing", args)
    end
    if x <= 0 || st.fn.shared[x]
        return bck_bad!(st, :finalizer, bck_str("a `", argtypes[3], "` counts as shared, and tasks could still use it when the finalizer runs"), args)
    end
    r = bck_one_method(st.prog, Tuple{f,argtypes[3]})
    if r === nothing
        return bck_bad!(st, :unsupported, "the method of the finalizer is not known", args)
    end
    why = bck_is_base(r.method) ? bck_not_for_all(st, args[2:3], r, nothing) : nothing
    why === nothing || return bck_bad!(st, :unsupported, why, args)
    fn = bck_callee!(st.prog, specialize_method(r), :fin, st.fn, idx)
    bck_emit!(st, OP_FIN, 0, Int[x]; fn)
    dst > 0 && bck_copy!(st, dst, Int[x])
    return
end

###############################
# 3. Regions and signatures   #
###############################

# Apply the equalities between regions that the rules demand. Returns whether any region changed.
function bck_unify!(fn::BckFn)
    changed = false
    for b in fn.blocks, op in b.ops
        k = op.kind
        if k === OP_ALLOC || k === OP_COPY || k === OP_LOAD || k === OP_JOIN || k === OP_PRES || k === OP_PTR
            for a in op.args
                op.dst > 0 && (changed |= bck_union!(fn, op.dst, a, op.idx))
            end
        elseif k === OP_STORE
            changed |= bck_union!(fn, op.args[1], op.args[2], op.idx)
        elseif k === OP_CALL || k === OP_SPAWN
            callee = op.fn::BckFn
            for i = 1:length(op.args)
                g = callee.group[i]
                (g == 0 || op.args[i] == 0) && continue
                for j = 1:i-1
                    callee.group[j] == g && op.args[j] != 0 && (changed |= bck_union!(fn, op.args[j], op.args[i], op.idx))
                end
                k === OP_CALL && callee.ret == g && op.dst > 0 && (changed |= bck_union!(fn, op.dst, op.args[i], op.idx))
            end
            # Two parts of one argument that the caller has in one region: the callee has to accept that
            n = length(callee.argtypes)
            for i = n+2:length(op.args), j = n+1:i-1
                callee.origin[i] == callee.origin[j] || continue
                gi, gj = callee.group[i], callee.group[j]
                (gi == 0 || gj == 0 || gi == gj || op.args[i] == 0 || op.args[j] == 0) && continue
                (callee.mode[gi] === M_BORROW && callee.mode[gj] === M_BORROW) && continue
                bck_region(fn, op.args[i]) == bck_region(fn, op.args[j]) || continue
                if bck_union!(callee, callee.params[i], callee.params[j], 0)
                    bck_signature!(callee)
                    changed = true
                end
            end
        end
    end
    return changed
end

function bck_raise!(fn::BckFn, v::Int, mode::UInt8)
    fn.annotated && return false
    fn.shared[v] && return false
    g = fn.pgroup[bck_find(fn, v)]
    (g == 0 || fn.role !== :call || fn.mode[g] >= mode) && return false
    fn.mode[g] = mode
    return true
end

# Update the signature of an inferred function, and what is known about its result. Returns whether it changed.
function bck_signature!(fn::BckFn, bad::BitSet=BitSet(), fins::BitSet=BitSet())
    # `bad`: regions that were not created here, or seen by something unknown. `fins`: regions with finalizers.
    changed = false
    if !fn.annotated
        for i = 1:length(fn.params)
            fn.group[i] == 0 && continue
            g = fn.pgroup[bck_find(fn, fn.params[i])]
            if g != fn.group[i]
                fn.mode[g] = max(fn.mode[g], fn.mode[fn.group[i]])
                fn.group[i] = g
                changed = true
            end
        end
    end
    waits = fn.waits; tainted = fn.tainted; keeps = fn.keeps
    for b in fn.blocks, op in b.ops
        k = op.kind
        if k === OP_STORE || k === OP_WRITE || k === OP_FIN || (k === OP_PACC && op.w)
            changed |= bck_raise!(fn, op.args[1], M_MUT)
            k === OP_FIN && push!(fins, bck_region(fn, op.args[1]))
            k === OP_STORE && fn.shared[op.args[1]] && (waits = true)
            k === OP_FIN && (tainted |= (op.fn::BckFn).tainted)
            k === OP_FIN && (keeps |= bck_finalizer_reaches(bck_vartype(fn, op.args[1])))
        elseif k === OP_SEND
            changed |= bck_raise!(fn, op.args[2], M_MOVE)
            waits = true
        elseif k === OP_RELEASE
            changed |= bck_raise!(fn, op.args[1], M_MOVE)
        elseif k === OP_CALL || k === OP_SPAWN
            callee = op.fn::BckFn
            for i = 1:length(op.args)
                g = callee.group[i]
                (g == 0 || op.args[i] == 0) && continue
                callee.mode[g] >= M_MUT && callee.mode[g] <= M_MOVE && (changed |= bck_raise!(fn, op.args[i], callee.mode[g]))
                callee.tainted && push!(bad, bck_region(fn, op.args[i]))
            end
            waits |= callee.waits | (k === OP_SPAWN)
            tainted |= callee.tainted
            keeps |= callee.keeps
            if op.dst > 0
                r = bck_region(fn, op.dst)
                (k === OP_SPAWN || (callee.ret == RET_NEW && !callee.created) || callee.tainted) && push!(bad, r)
                k === OP_CALL && callee.fins && callee.ret == RET_NEW && push!(fins, r)
            end
        elseif k === OP_JOIN || k === OP_RECV
            push!(bad, bck_region(fn, op.dst))
            waits = true
        elseif k === OP_TAINT
            for a in op.args
                push!(bad, bck_region(fn, a))
            end
        end
    end
    created = true; hasfins = false
    for b in fn.blocks
        (b.term == 0x01 && b.retv > 0) || continue
        r = bck_region(fn, b.retv)
        r == 0 && continue
        g = fn.pgroup[r]
        (g != 0 || r in bad) && (created = false)
        r in fins && (hasfins = true)
        if !fn.annotated && g != 0 && fn.ret != g
            fn.ret = g
            changed = true
        end
    end
    if waits != fn.waits || tainted != fn.tainted || created != fn.created || hasfins != fn.fins || keeps != fn.keeps
        fn.waits = waits; fn.tainted = tainted; fn.keeps = keeps; fn.created = created; fn.fins = hasfins
        changed = true
    end
    return changed
end

# Extract everything that can be reached, then find the finest regions and the weakest signatures
function bck_solve!(prog::BckProgram)
    i = 1
    while i <= length(prog.fns)
        fn = prog.fns[i]
        fn.done || bck_extract!(prog, fn)
        i += 1
    end
    changed = true
    while changed
        changed = false
        for i = length(prog.fns):-1:1
            fn = prog.fns[i]
            (fn.status === :trusted || fn.kept) && continue
            while bck_unify!(fn); changed = true; end
            changed |= bck_signature!(fn)
        end
    end
    # What the handlers do depends on the regions, but not the other way around
    changed = true
    while changed
        changed = false
        for i = length(prog.fns):-1:1
            fn = prog.fns[i]
            fn.status === :trusted || fn.kept || (changed |= bck_caught!(prog, fn))
        end
    end
    return
end

####################################
# 4. Usable variables, and rules   #
####################################

# Remove what `op` kills from `U`
function bck_kill!(fn::BckFn, op::BckOp, U::BitSet)
    k = op.kind
    if k === OP_STORE
        bck_kill_region!(fn, U, bck_region(fn, op.args[1]), true)
    elseif k === OP_CALL || k === OP_SPAWN
        callee = op.fn::BckFn
        for i = 1:length(op.args)
            g = callee.group[i]
            (g == 0 || op.args[i] == 0) && continue
            m = callee.mode[g]
            m === M_MUT && bck_kill_region!(fn, U, bck_region(fn, op.args[i]), true)
            m === M_MOVE && bck_kill_region!(fn, U, bck_region(fn, op.args[i]), false)
        end
    elseif k === OP_SEND
        bck_kill_region!(fn, U, bck_region(fn, op.args[2]), false)
    elseif k === OP_RELEASE
        for a in op.args
            bck_kill_region!(fn, U, bck_region(fn, a), false)
        end
    elseif k === OP_UNPRES || k === OP_PRES
        t = k === OP_PRES ? op.dst : op.args[1]
        delete!(U, t)
        for v in copy(U)
            fn.ptrk[v] == t && delete!(U, v)
        end
    end
    return U
end

function bck_kill_region!(fn::BckFn, U::BitSet, r::Int, onlyptrs::Bool)
    r == 0 && return
    for v in copy(U)
        bck_region(fn, v) == r && (!onlyptrs || fn.ptrk[v] != -1) && delete!(U, v)
    end
    return
end

function bck_kills(fn::BckFn, op::BckOp, v::Int)
    U = BitSet((v,))
    bck_kill!(fn, op, U)
    return !(v in U)
end

function bck_flow!(fn::BckFn)
    n = length(fn.blocks)
    all_ = BitSet(1:length(fn.parent))
    for b in fn.blocks
        b.usable = copy(all_)
    end
    entry = BitSet()
    for p in fn.params
        p == 0 || push!(entry, p)
    end
    fn.blocks[1].usable = entry
    inhandler(v::Int) = !fn.token[v] && fn.ptrk[v] <= 0
    work = BitSet(1:n)
    while !isempty(work)
        i = popfirst!(work)
        b = fn.blocks[i]
        U = copy(b.usable)
        meet!(j::Int, X::BitSet, h::Bool) = begin
            t = fn.blocks[j].usable
            old = length(t)
            for v in copy(t)
                (v in X && (!h || inhandler(v))) || delete!(t, v)
            end
            length(t) == old || push!(work, j)
        end
        for op in b.ops
            bck_kill!(fn, op, U)
            b.handler != 0 && op.kind < OP_TOUCH && meet!(b.handler, U, true)
            op.dst > 0 && push!(U, op.dst)
        end
        b.handler != 0 && b.term == 0x02 && meet!(b.handler, U, true)
        for s in b.succs
            meet!(s, U, false)
        end
    end
    return
end

# The names of arguments and variables, for messages
function bck_argname(fn::BckFn, i::Int, quoted::Bool=true)
    mi = fn.mi
    s = "?"
    n = length(fn.argtypes)
    if i > n
        s = bck_str(fn.partnames[i-n])
        s == "" && return bck_argname(fn, fn.origin[i], quoted)
    elseif mi !== nothing
        m = mi.def::Method
        names = _uncompressed_ir(m).slotnames
        i <= length(names) && (s = bck_str(names[i]))
        (i == 1 && (s == "#self#" || m.nkw > 0) || m.nkw > 0 && i == m.nkw + 2 && (s == "#self#" || s == "")) && (s = "self")
    end
    return quoted ? bck_str("`", s, "`") : s
end

# Statements keep the number of the statement they come from as their location. This finds the variable that was
# assigned there.
function bck_names!(prog::BckProgram, fn::BckFn)
    isempty(fn.names) || return
    ir = fn.ir
    (ir === nothing || fn.mi === nothing) && return
    n = length(ir.stmts)
    resize!(fn.names, n)
    fill!(fn.names, Symbol(""))
    frame = bck_frame(prog, fn.mi)
    frame === nothing && return
    src = frame.src
    for idx = 1:n
        pc = Int(ir.debuginfo.codelocs[3idx-2])
        1 <= pc <= length(src.code) || continue
        s = src.code[pc]
        if isexpr(s, :(=)) && isa(s.args[1], SlotNumber)
            fn.names[idx] = src.slotnames[s.args[1].id]
        else
            # x = %pc
            for q = pc+1:min(pc + 3, length(src.code))
                s = src.code[q]
                if isexpr(s, :(=)) && isa(s.args[1], SlotNumber) && s.args[2] === SSAValue(pc)
                    fn.names[idx] = src.slotnames[s.args[1].id]
                    break
                end
            end
        end
    end
    return
end

function bck_varname(prog::BckProgram, fn::BckFn, v::Int)
    s = v > 0 ? fn.ssa[v] : 0
    s < 0 && return bck_argname(fn, -s)
    if s > 0
        bck_names!(prog, fn)
        if s <= length(fn.names)
            nm = fn.names[s]
            nm === Symbol("") || Base.startswith(Base.String(nm), "#") || return bck_str("`", nm, "`")
        end
        # a phi node, or an operand that was copied: use another name for the same thing
        for b in fn.blocks, op in b.ops
            if op.dst == v && op.kind === OP_COPY && length(op.args) == 1 && fn.ssa[op.args[1]] != s && fn.ssa[op.args[1]] != 0
                a = fn.ssa[op.args[1]]
                a < 0 && return bck_argname(fn, -a)
                a <= length(fn.names) && fn.names[a] !== Symbol("") && return bck_str("`", fn.names[a], "`")
            end
        end
    end
    return "a value"
end

# The operation that made `v` unusable at operation `j` of block `i`: search backwards
function bck_blame(fn::BckFn, i::Int, j::Int, v::Int)
    preds = Vector{Int}[Int[] for _ = 1:length(fn.blocks)]
    for (k, b) in enumerate(fn.blocks)
        for s in b.succs; push!(preds[s], k); end
        b.handler == 0 || push!(preds[b.handler], k)
    end
    seen = falses(length(fn.blocks))
    work = Tuple{Int,Int}[(i, j - 1)]
    while !isempty(work)
        b, k = popfirst!(work)
        ops = fn.blocks[b].ops
        k < 0 && (k = length(ops))
        while k >= 1
            bck_kills(fn, ops[k], v) && return ops[k]
            ops[k].dst == v && break
            k -= 1
        end
        k >= 1 && continue
        for p in preds[b]
            seen[p] && continue
            seen[p] = true
            push!(work, (p, -1))
        end
    end
    return nothing
end

function bck_unusable!(prog::BckProgram, fn::BckFn, i::Int, j::Int, idx::Int, v::Int)
    op = bck_blame(fn, i, j, v)
    name = bck_varname(prog, fn, v)
    if fn.ptrk[v] != -1 || fn.token[v]
        obj = "the object"
        kt = fn.ptrk[v] > 0 ? fn.ptrk[v] : fn.token[v] ? v : 0
        if kt > 0
            for b in fn.blocks, o in b.ops
                o.kind === OP_PRES && o.dst == kt && (obj = bck_varname(prog, fn, o.args[1]))
            end
        end
        why = op === nothing ? "is not valid here; pointers cannot be used in a handler" :
            op.kind === OP_UNPRES ? bck_str("is used after the end of the `GC.@preserve` that keeps ", obj, " alive") :
            op.kind === OP_CALL ? bck_str("is used after ", obj, " was passed to `", bck_op_callee(op), "`, which may change it and replace its memory") :
            bck_str("is used after ", obj, " was changed or given away")
        bck_violation!(fn, :dangling_pointer, idx, bck_str("the pointer ", name == "a value" ? "" : bck_str(name, " "), why), op === nothing ? 0 : op.idx)
        return
    end
    if op === nothing
        bck_violation!(fn, :unsupported, idx, bck_str(name, " may not be assigned here"))
        return
    end
    how = op.kind === OP_SPAWN ? "was moved to a task" : op.kind === OP_SEND ? "was given to another owner" :
        op.kind === OP_RELEASE ? "was dropped" : op.kind === OP_CALL ? bck_str("was moved to `", bck_op_callee(op), "`") : "was given away"
    # was it something else in the same region?
    rel = ""
    for a in op.args
        if a > 0 && a != v && bck_region(fn, a) == bck_region(fn, v)
            n2 = bck_varname(prog, fn, a)
            n2 != name && n2 != "a value" && (rel = bck_str(", together with ", n2, ", which may refer to it"))
        end
    end
    bck_violation!(fn, :use_after_move, idx, bck_str(name, " is used after it ", how, rel), op.idx)
    return
end

bck_op_callee(op::BckOp) = (f = op.fn::BckFn; f.mi === nothing ? bck_callee_name(f.argtypes[1]) : (f.mi.def::Method).name)

function bck_need!(prog::BckProgram, fn::BckFn, v::Int, mode::UInt8, idx::Int, what::String)
    r = bck_region(fn, v)
    r == 0 && return true
    g = fn.pgroup[r]
    g == 0 && return true
    m = fn.mode[g]
    m === M_FIN && mode === M_MUT && return true
    m !== M_FIN && m >= mode && return true
    arg = bck_argname(fn, g)
    if m === M_FIN
        bck_violation!(fn, :finalizer, idx, bck_str(what, " ", arg, ", which is being finalized"))
    elseif mode === M_MUT
        bck_violation!(fn, :read_only, idx, bck_str(what, " something in the region of ", arg, ", which is borrowed read-only; declare `",
            bck_argname(fn, g, false), "=:mut`"))
    else
        bck_violation!(fn, :not_owned, idx, bck_str(what, " something in the region of ", arg, ", which belongs to the caller; declare `",
            bck_argname(fn, g, false), "=:move`"))
    end
    return false
end

bck_isfin(fn::BckFn, v::Int) = (r = bck_region(fn, v); r != 0 && fn.pgroup[r] != 0 && fn.mode[fn.pgroup[r]] === M_FIN)

function bck_check!(prog::BckProgram, fn::BckFn)
    bck_flow!(fn)
    for (i, b) in enumerate(fn.blocks)
        U = copy(b.usable)
        for (j, op) in enumerate(b.ops)
            k = op.kind
            if k < OP_TOUCH
                if k !== OP_UNPRES
                    for a in op.args
                        a == 0 || a in U || bck_unusable!(prog, fn, i, j, op.idx, a)
                    end
                end
                bck_check_op!(prog, fn, op)
            end
            bck_kill!(fn, op, U)
            op.dst > 0 && push!(U, op.dst)
            fn.annotated || fn.role !== :call || bck_check_finalizable!(fn, op)
        end
        if b.term == 0x01 && b.retv > 0
            v = b.retv
            v in U || bck_unusable!(prog, fn, i, length(b.ops) + 1, b.retidx, v)
            r = bck_region(fn, v)
            r == 0 && continue
            g = fn.pgroup[r]
            if fn.ret == RET_NEW
                if g != 0 && fn.mode[g] !== M_MOVE
                    bck_violation!(fn, :signature, b.retidx, bck_str("the result may refer to ", bck_argname(fn, g),
                        ", but the signature promises a fresh one; declare `ret=:", bck_argname(fn, g, false), "`, or return a copy"))
                end
            elseif fn.ret > 0 && fn.ret != g
                bck_violation!(fn, :signature, b.retidx, bck_str("the result is not in the region of ", bck_argname(fn, fn.ret), ", as the signature says"))
            end
        end
    end
    return
end

# The ordinary optimization of finalizers (`try_resolve_finalizer!`) is not used in annotated methods, because it may
# run a finalizer too early. So objects with finalizers must not live and die in other methods.
function bck_check_finalizable!(fn::BckFn, op::BckOp)
    v = op.kind === OP_FIN ? op.args[1] : op.kind === OP_CALL && (op.fn::BckFn).fins ? op.dst : 0
    if op.kind === OP_CALL && (op.fn::BckFn).fins && v == 0
        # nobody uses it
    elseif v == 0
        return
    end
    mi = fn.mi
    if v != 0 && fn.ret == RET_NEW && mi !== nothing && bck_is_ctor(mi.def::Method)
        for b in fn.blocks
            b.term == 0x01 && b.retv > 0 && bck_region(fn, b.retv) == bck_region(fn, v) && return
        end
    end
    bck_violation!(fn, :unsupported, op.idx,
        "an object with a finalizer is created in a method without `@borrowck` or `@own`, which is not a constructor")
    return
end

# How many references to tracked objects can a value of type `t` have in itself?
function bck_count_refs(@nospecialize(t), depth::Int=0)
    bck_kind(t) === BCK_TRACKED || return 0
    (isa(t, DataType) && isconcretetype(t) && depth < 8) || return 2
    (ismutabletype(t) || bck_is_memoryref(t)) && return 1
    c = 0
    for i = 1:fieldcount(t)
        c += bck_count_refs(fieldtype(t, i), depth + 1)
    end
    return c
end

# The types of the containers that a value of type `t` iterates over: arrays, and what is below views, `enumerate`, `zip` and generators.
# Returns whether all of them are known.
function bck_containers!(found::Vector{Any}, @nospecialize(t), depth::Int=0)
    isa(t, Union) && return bck_containers!(found, t.a, depth) && bck_containers!(found, t.b, depth)
    bck_kind(t) === BCK_TRACKED || return true
    (isa(t, DataType) && isconcretetype(t) && depth < 8) || return false
    if ismutabletype(t) || bck_is_memoryref(t)
        push!(found, t)
        return true
    end
    for i = 1:fieldcount(t)
        bck_containers!(found, fieldtype(t, i), depth + 1) || return false
    end
    return true
end
# Could the container be reached from one of its elements? Then a function that may change the elements may also change the container. Two arrays
# can have the same memory, whatever their number of dimensions is.
function bck_reaches_itself(@nospecialize C)
    array = bck_is_array(C) || bck_is_memory(C) || bck_is_memoryref(C)
    E = !array ? nothing : bck_is_memory(C) || bck_is_memoryref(C) ? C.parameters[2] : C.parameters[1]
    same = array ? Union{Array{E},GenericMemory{<:Any,E},GenericMemoryRef{<:Any,E}} : C
    todo = array ? Any[E] : Any[C.parameters..., Any[fieldtype(C, i) for i = 1:fieldcount(C)]...]
    seen = IdSet{Any}()
    while !isempty(todo)
        t = pop!(todo)
        isa(t, Type) || continue
        if isa(t, Union)
            push!(todo, t.a, t.b)
            continue
        end
        (t in seen || bck_kind(t) === BCK_PLAIN || t === String) && continue
        hasintersect(t, same) && return true
        (isa(t, DataType) && isconcretetype(t) && length(seen) < 100) || return true
        push!(seen, t)
        if bck_is_memory(t) || bck_is_memoryref(t)
            push!(todo, t.parameters[2])
        else
            for i = 1:fieldcount(t)
                push!(todo, fieldtype(t, i))
            end
        end
    end
    return false
end

# `callee(f, xs)` calls `f` while it iterates over `xs`, and relies on `xs` not to change: `collect` computes the length of
# the result once and does not check it later. What is changed must not be `xs`, or a part of it. `xs` itself can also call
# functions (`Iterators.Filter`, `Generator`). These may change something that only they refer to.
function bck_check_steady!(prog::BckProgram, fn::BckFn, op::BckOp, callee::BckFn)
    na = length(callee.argtypes)
    for i = 2:length(op.args)
        v = op.args[i]
        g = callee.group[i]
        (g == 0 || v == 0 || callee.mode[g] === M_BORROW) && continue
        r = bck_region(fn, v)
        r == 0 && continue
        iterated = callee.origin[i] == na # the last argument is `xs`
        bad = false
        if iterated
            t = i > na ? callee.parttypes[i-na] : widenconst(callee.argtypes[i])
            containers = Any[]
            bad = bck_count_refs(t) > 1 || !bck_containers!(containers, t) || Base.any(bck_reaches_itself, containers)
        end
        for j = 2:length(op.args)
            (j == i || op.args[j] == 0 || !(iterated || callee.origin[j] == na)) && continue
            bck_region(fn, op.args[j]) == r && (bad = true; v = op.args[j])
        end
        bad || continue
        name = bck_varname(prog, fn, v)
        bck_violation!(fn, :aliased_arguments, op.idx, bck_str("a function that is called for each element may change ",
            name == "a value" ? "what is iterated over" : name, ", but the loop relies on it not to change"))
        return
    end
    return
end

function bck_check_op!(prog::BckProgram, fn::BckFn, op::BckOp)
    k = op.kind
    idx = op.idx
    if k === OP_ALLOC || k === OP_JOIN || k === OP_RECV || k === OP_PRES
        x = k === OP_PRES ? op.args[1] : op.dst
        bck_isfin(fn, x) && bck_violation!(fn, :finalizer, idx, "a finalizer uses its object for something else than its plain data")
    elseif k === OP_LOAD
        bck_isfin(fn, op.args[1]) && !fn.shared[op.dst] &&
            bck_violation!(fn, :finalizer, idx, "a finalizer uses a tracked value that its object refers to; it may be in use elsewhere, or finalized already")
    elseif k === OP_STORE || k === OP_FIN
        if bck_isfin(fn, op.args[1])
            bck_violation!(fn, :finalizer, idx, "a finalizer stores a reference in its object")
        else
            bck_need!(prog, fn, op.args[1], M_MUT, idx, k === OP_FIN ? "this registers a finalizer for" : "this changes")
        end
        if k === OP_FIN && !isempty((op.fn::BckFn).params) && (op.fn::BckFn).params[1] != 0
            bck_violation!(fn, :unsupported, idx, "a finalizer that captures references")
        end
        if k === OP_FIN && (op.fn::BckFn).waits
            bck_violation!(fn, :finalizer, idx, bck_str("the finalizer `", bck_op_callee(op),
                "` waits for a task, uses a channel or lock, or stores a reference in a shared object"))
        end
    elseif k === OP_WRITE
        bck_need!(prog, fn, op.args[1], M_MUT, idx, "this changes")
    elseif k === OP_SEND
        bck_need!(prog, fn, op.args[2], M_MOVE, idx, "this gives away")
    elseif k === OP_RELEASE
        for a in op.args
            bck_need!(prog, fn, a, M_MOVE, idx, "this drops")
        end
    elseif k === OP_PACC
        p = op.args[1]
        op.w && bck_need!(prog, fn, p, M_MUT, idx, "this changes")
        if op.w && fn.shared[p]
            bck_violation!(fn, :shared_state, idx, "this writes to an immutable object through a pointer")
        end
        if op.a + op.b > fn.ptrn[p]
            bck_violation!(fn, :bounds, idx, bck_str("this accesses bytes ", op.a, " to ", op.a + op.b - 1, ", but ", fn.ptrn[p],
                " bytes are known to be valid; use `checked_pointer(a, n)` with a literal `n`"))
        end
    elseif k === OP_CALL || k === OP_SPAWN
        callee = op.fn::BckFn
        n = length(op.args)
        callee.unsteady && bck_check_steady!(prog, fn, op, callee)
        for i = 1:n
            v = op.args[i]
            g = callee.group[i]
            (g == 0 || v == 0) && continue
            bck_isfin(fn, v) && (bck_violation!(fn, :finalizer, idx, bck_str("a finalizer passes its object to `", bck_op_callee(op), "`")); continue)
            m = callee.mode[g]
            m === M_MUT && bck_need!(prog, fn, v, M_MUT, idx, bck_str("`", bck_op_callee(op), "` changes"))
            m === M_MOVE && bck_need!(prog, fn, v, M_MOVE, idx, k === OP_SPAWN ? "the task takes" : bck_str("`", bck_op_callee(op), "` takes"))
            if callee.ptrk[callee.params[i]] != -1 && fn.ptrk[v] != -1 && callee.ptrn[callee.params[i]] > fn.ptrn[v]
                bck_violation!(fn, :bounds, idx, "the pointer is not known to have as many valid bytes as the callee needs; use `checked_pointer`")
            end
            r = bck_region(fn, v)
            if r == 0
                fn.ptrk[v] != -1 && m !== M_BORROW &&
                    bck_violation!(fn, :shared_state, idx, bck_str("`", bck_op_callee(op), "` writes to an immutable object through a pointer"))
                continue
            end
            for j = 1:i-1
                g2 = callee.group[j]
                (g2 == 0 || g2 == g || op.args[j] == 0 || bck_region(fn, op.args[j]) != r) && continue
                (m === M_BORROW && callee.mode[g2] === M_BORROW) && continue
                bck_violation!(fn, :aliased_arguments, idx, bck_str(bck_varname(prog, fn, op.args[j]), " and ", bck_varname(prog, fn, v),
                    " are passed to `", bck_op_callee(op), "`, but they may refer to the same objects, and the function changes ",
                    "or takes one of them"))
            end
        end
        if k === OP_CALL && op.dst > 0 && callee.ret == RET_NONE && !fn.shared[op.dst] && callee.status === :model
            bck_violation!(fn, :unsupported, idx, "the model of this function returns no reference, but the function does")
        end
    end
    return
end

# `borrow_mut` is a lint: while its result is in use, nothing else in the region should be.
function bck_lint!(prog::BckProgram, fn::BckFn, @nospecialize(marker))
    for b in fn.blocks, (j, op) in enumerate(b.ops)
        (op.kind === OP_CALL && op.dst > 0 && (c = op.fn::BckFn; c.mi === nothing && singleton_type(c.argtypes[1]) === marker)) || continue
        r = bck_region(fn, op.dst)
        r == 0 && continue
        derived = BitSet((op.dst,))
        for q = j+1:length(b.ops)
            o = b.ops[q]
            uses = false
            for a in o.args
                a == 0 && continue
                a in derived && o.dst > 0 && push!(derived, o.dst)
                bck_region(fn, a) == r && !(a in derived) && (uses = true)
            end
            uses || continue
            for q2 = q:length(b.ops), a in b.ops[q2].args
                if a in derived
                    push!(fn.lints, BckViolation(:exclusive_borrow, bck_str("the object is used while the exclusive borrow ",
                        bck_varname(prog, fn, op.dst), " of it is still needed"), o.idx, op.idx))
                    @goto next
                end
            end
        end
        @label next
    end
    return
end

###################
# The interpreter #
###################

# Infers what the checker needs to see. The results of the native interpreter are used where there are any, but
# nothing is added to them: the checker runs in the middle of the native interpreter's work.
struct BckCodeCache
    own::IdDict{MethodInstance,CodeInstance}
    native::InternalCodeCache
end
get(c::BckCodeCache, mi::MethodInstance, default) = (r = get(c.own, mi, nothing); r === nothing ? get(c.native, mi, default) : r)
haskey(c::BckCodeCache, mi::MethodInstance) = get(c, mi, nothing) !== nothing
getindex(c::BckCodeCache, mi::MethodInstance) = get(c, mi, nothing)::CodeInstance
setindex!(c::BckCodeCache, ci::CodeInstance, mi::MethodInstance) = (c.own[mi] = ci; c)

struct BorrowInterpreter <: AbstractInterpreter
    world::UInt
    method_table::CachedMethodTable{InternalMethodTable}
    inf_cache::InferenceCache
    codes::IdDict{MethodInstance,CodeInstance}
    inf_params::InferenceParams
    opt_params::OptimizationParams
    compiled::Bool      # is this for the compiler? Then constants are propagated into the same calls as for the code that runs
end
BorrowInterpreter(world::UInt, codes::IdDict{MethodInstance,CodeInstance}=IdDict{MethodInstance,CodeInstance}(); compiled::Bool=false) =
    BorrowInterpreter(world, CachedMethodTable(InternalMethodTable(world)), InferenceCache(), codes, InferenceParams(), OptimizationParams(), compiled)
BorrowInterpreter(shared::BckShared; compiled::Bool=false) = BorrowInterpreter(shared.world, shared.codes; compiled)
InferenceParams(interp::BorrowInterpreter) = interp.inf_params
OptimizationParams(interp::BorrowInterpreter) = interp.opt_params
get_inference_world(interp::BorrowInterpreter) = interp.world
get_inference_cache(interp::BorrowInterpreter) = interp.inf_cache
cache_owner(::BorrowInterpreter) = :borrowck
method_table(interp::BorrowInterpreter) = interp.method_table
may_optimize(::BorrowInterpreter) = false
# Nothing is evaluated: the program is not run while it is checked, and each call is found. Only a few known functions for names and types
# are, as else each call with keywords could be one with a wrong keyword. (This is not a method of `concrete_eval_eligible`, which inference
# does not ask again when the propagation of constants has improved the effects.)
function _concrete_eval_eligible(interp::BorrowInterpreter, @nospecialize(f), effects::Effects, proof::Union{Nothing,InferenceProof},
                                 arginfo::ArgInfo, sv::AbsIntState)
    contains_is(BCK_HARMLESS, f) || return :none
    r = findall(argtypes_to_type(arginfo.argtypes), method_table(interp); limit=1)
    (r === nothing || length(r) != 1 || !bck_is_harmless(r[1].method)) && return :none
    return invoke(_concrete_eval_eligible, Tuple{AbstractInterpreter,Any,Effects,Union{Nothing,InferenceProof},ArgInfo,AbsIntState},
                  interp, f, effects, proof, arginfo, sv)
end
# The ordinary heuristic asks whether the optimizer could inline the method. Nothing is optimized here, but most methods were by the native interpreter.
# This takes much less time than to look at all calls with constants once more. `check_program` does that, as it is not in a hurry.
function const_prop_methodinstance_heuristic(interp::BorrowInterpreter, ::Union{InferenceResult,Nothing}, mi::MethodInstance, ::ArgInfo, ::AbsIntState)
    interp.compiled || return true
    m = mi.def::Method
    (m.is_for_opaque_closure || is_declared_inline(m)) && return true
    ci = get(InternalCodeCache(nothing, WorldRange(interp.world)), mi, nothing)
    isa(ci, CodeInstance) || return true
    return src_inlining_policy(NativeInterpreter(interp.world), mi, (@atomic :monotonic ci.inferred), NoCallInfo(), IR_FLAG_NULL)
end
may_compress(::BorrowInterpreter) = false
code_cache(interp::BorrowInterpreter) = BckCodeCache(interp.codes, InternalCodeCache(nothing, WorldRange(interp.world)))
code_cache(interp::BorrowInterpreter, wr::WorldRange) = BckCodeCache(interp.codes, InternalCodeCache(nothing, wr))

##########################################
# 5. Hints: see borrowck_hints.jl        #
##########################################

### replacing the registration of a finalizer

# Give escape analysis our signatures, in addition to what it knows
struct BckEscapeCache{C,P}
    native::C
    prog::P
end
function (c::BckEscapeCache)(ci::Union{CodeInstance,MethodInstance})
    mi = isa(ci, CodeInstance) ? get_ci_mi(ci) : ci
    m = mi.def
    isa(m, Method) || return c.native(ci)
    nargs = Int(m.nargs)
    if m.name === :_finalize_hint && m.module === Base
        return EscapeAnalysis.ArgEscapeCache(fill!(Vector{EscapeAnalysis.ArgEscapeInfo}(undef, nargs), EscapeAnalysis.ArgEscapeInfo(0x00)), EscapeAnalysis.ArgAliasing[])
    end
    r = c.native(ci)
    r === false || r === true || return r
    byrole = bck_byrole(c.prog, mi)
    fn = byrole === nothing ? nothing : get(byrole::IdDict{Any,Any}, :call, nothing)
    (fn === nothing || (fn::BckFn).tainted || length(fn.params) != nargs) && return r
    fn = fn::BckFn
    thrown = isa(ci, CodeInstance) && is_nothrow(decode_effects(ci.ipo_purity_bits)) ? 0x00 : EscapeAnalysis.ARG_THROWN_ESCAPE
    infos = Vector{EscapeAnalysis.ArgEscapeInfo}(undef, nargs)
    aliases = EscapeAnalysis.ArgAliasing[]
    for i = 1:nargs
        g = fn.group[i]
        bits = thrown
        if fn.params[i] != 0 && g == 0
            bits = EscapeAnalysis.ARG_ALL_ESCAPE # shared
        elseif g != 0
            fn.mode[g] === M_MOVE && (bits = EscapeAnalysis.ARG_ALL_ESCAPE)
            fn.ret == g && (bits |= EscapeAnalysis.ARG_RETURN_ESCAPE)
            for j = 1:i-1
                fn.group[j] == g && push!(aliases, EscapeAnalysis.ArgAliasing(j, i))
            end
        end
        infos[i] = EscapeAnalysis.ArgEscapeInfo(bits)
    end
    return EscapeAnalysis.ArgEscapeCache(infos, aliases)
end

# Can control get from `b` back to `b` without passing `through`?
function bck_cycle_avoiding(cfg::CFG, b::Int, through::Int)
    b == through && return false
    seen = BitSet()
    work = copy(cfg.blocks[b].succs)
    while !isempty(work)
        x = pop!(work)
        x == b && return true
        (x == through || x in seen) && continue
        push!(seen, x)
        append!(work, cfg.blocks[x].succs)
    end
    return false
end

function bck_skip_pi(ir::IRCode, @nospecialize x)
    while isa(x, SSAValue)
        stmt = ir[x][:stmt]
        isa(stmt, PiNode) || break
        x = stmt.val
    end
    return x
end

# Call the finalizer directly at the place of its hint, and do not register it. The conditions are in the contract.
function bck_resolve_finalizers!(prog::BckProgram, ir::IRCode, sv::OptimizationState)
    regs = Int[]; hints = Int[]
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        bck_is_finhint(stmt) && push!(hints, i)
        isexpr(stmt, :call) && singleton_type(argextype(stmt.args[1], ir)) === Core.finalizer && push!(regs, i)
    end
    (isempty(regs) || isempty(hints)) && return ir
    regobjs = Any[bck_skip_pi(ir, (ir.stmts[i][:stmt]::Expr).args[3]) for i in regs]
    hintobjs = Any[bck_skip_pi(ir, (ir.stmts[i][:stmt]::Expr).args[4]) for i in hints]
    for o in regobjs
        (isa(o, SSAValue) && isexpr(ir[o][:stmt], :new)) || return ir # may be any object
    end
    𝕃ₒ = optimizer_lattice(sv.inlining.interp)
    estate = nothing
    domtree = construct_domtree(ir)
    postdomtree = construct_postdomtree(ir)
    for h in hints
        obj = bck_skip_pi(ir, (ir.stmts[h][:stmt]::Expr).args[4])
        mine = Int[regs[k] for k = 1:length(regs) if regobjs[k] === obj]
        others = Int[hints[k] for k = 1:length(hints) if hintobjs[k] === obj]
        (length(mine) == 1 && length(others) == 1) || continue
        x = obj::SSAValue
        r = mine[1]
        rs = ir.stmts[r][:stmt]::Expr
        length(rs.args) >= 5 && isa(rs.args[5], CodeInstance) || continue
        fci = rs.args[5]::CodeInstance
        is_nothrow(decode_effects(fci.ipo_purity_bits)) || continue
        ab, rb, hb = block_for_inst(ir, x.id), block_for_inst(ir, r), block_for_inst(ir, h)
        (rb == hb ? r < h : dominates(domtree, rb, hb) && postdominates(postdomtree, hb, rb)) || continue
        (bck_cycle_avoiding(ir.cfg, rb, ab) || bck_cycle_avoiding(ir.cfg, hb, ab)) && continue
        ok = true
        for b in reachable_blocks(ir.cfg, rb, hb)
            range = ir.cfg.blocks[b].stmts
            lo = b == rb ? r + 1 : first(range)
            hi = b == hb ? h - 1 : last(range)
            for k = lo:hi
                ok = ok && (has_flag(ir.stmts[k][:flag], IR_FLAG_NOTHROW) || is_nothrow(ir, SSAValue(k)))
            end
        end
        ok || continue
        if estate === nothing
            estate = EscapeAnalysis.analyze_escapes(ir, length(ir.argtypes), 𝕃ₒ,
                BckEscapeCache(get_escape_cache(sv.inlining.interp), prog))
        end
        BCK_STATS[1] += 1
        # (escapes through aliases are part of this)
        EscapeAnalysis.has_no_escape(estate[x]) || continue
        BCK_STATS[2] += 1
        add_inlining_edge!(InliningEdgeTracker(sv.inlining), fci) # as `try_resolve_finalizer!` does
        ir.stmts[h][:stmt] = Expr(:invoke, fci, rs.args[2], x)
        ir.stmts[r][:stmt] = nothing
    end
    return ir
end
const BCK_STATS = zeros_int(4) # candidates for a direct call; those that do not escape; methods with hints; hints that were removed

############################
# 6. Entry points          #
############################

# (A method has it at its start. If it is somewhere else, then this only takes longer.)
function bck_has_meta(ci::CodeInfo)
    for stmt in ci.code
        isa(stmt, NewvarNode) && continue
        isexpr(stmt, :meta) || return false
        length(stmt.args) >= 1 && stmt.args[1] === :own && return true
    end
    return false
end
bck_has_meta(ir::IRCode) = begin
    for m in ir.meta
        length(m.args) >= 1 && m.args[1] === :own && return true
    end
    return false
end

# The checker runs in the world of the rest of the compiler, so that later definitions do not invalidate its native code.
# While the system image is built, that world does not have the parts of Base that the checker needs. Then, and if this is not
# the compiler that Julia uses, the newest world is used. (Set this to `false` to try a changed checker with `Base.include`.)
const BCK_IN_TYPEINF_WORLD = RefValue{Bool}(false) # set by `set_typeinf_world!`
bck_world() = BCK_IN_TYPEINF_WORLD[] ? unsafe_load(cglobal(:jl_typeinf_world, UInt)) : get_world_counter()

struct BorrowckState
    prog::BckProgram
    fn::BckFn
    ir::IRCode          # to go on with
    rejected::Bool
end

function bck_copy_ir(ir::IRCode)
    new = copy(ir)
    bck_copy_stmts!(new.stmts)
    bck_copy_stmts!(new.new_nodes.stmts)
    return new
end
function bck_copy_stmts!(stmts::InstructionStream)
    for i = 1:length(stmts)
        s = stmts[i][:stmt]
        if isa(s, Expr)
            stmts[i][:stmt] = copy(s)
        elseif isa(s, PhiNode)
            stmts[i][:stmt] = PhiNode(copy(s.edges), copy(s.values))
        elseif isa(s, PhiCNode)
            stmts[i][:stmt] = PhiCNode(copy(s.values))
        end
    end
    return nothing
end

"""
    borrowck_pass!(ir, sv, allcalls=nothing) -> ::Union{Nothing,BorrowckState}

Check a method with a signature, just before its calls are inlined. If it violates the rules, then its code is replaced
by one that throws. Otherwise hints to the collector are inserted.

What is checked is the code from `bck_infer`, the same as in `check_program`. Hints are for the code that runs, `ir`, in which calls may have been
evaluated or removed already. So this is analyzed as well. If inference has all of the code, then it is given as `allcalls`, and nothing is inferred
or analyzed twice, see `bck_pass_whole!`.
"""
function borrowck_pass!(ir::IRCode, sv::OptimizationState, allcalls::Union{Nothing,IRCode}=nothing)
    r = try
        _borrowck_pass!(ir, sv, allcalls)
    catch e
        e isa InterruptException && Base.rethrow()
        BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(sv.linfo.specTypes, bck_str("the checker has failed: ", typeof(e))))
        # An error of the checker is no reason to run other code than without annotation. There are no hints, and nothing of what was found out is kept
        bck_remove_guard!(ir)
        return nothing
    end
    isa(r, BorrowckState) && !isempty(r.fn.hints) && !r.rejected || return r
    # This changes `ir`, so it is not done above
    return BorrowckState(r.prog, r.fn, bck_remove_guard!(bck_insert_hints!(r.prog, r.fn, ir, sv)), false)
end
function _borrowck_pass!(ir::IRCode, sv::OptimizationState, allcalls::Union{Nothing,IRCode})
    mi = sv.linfo
    isa(mi.def, Method) || return nothing
    # Another interpreter can have other methods (`OverlayMethodTable`) or rules than those that are looked at here
    isa(sv.inlining.interp, NativeInterpreter) || return nothing
    world = get_inference_world(sv.inlining.interp)
    shared = bck_take_shared!(world)
    if allcalls !== nothing && bck_same_places(allcalls, ir)
        r = bck_pass_whole!(allcalls, ir, sv, mi, shared)
        r === missing || return r
    end
    all_ = prog = BckProgram(BorrowInterpreter(shared; compiled=true), shared; compiled=true)
    checked = fn = bck_callee!(prog, mi, :call, nothing, 0)
    fn.annotated && fn.status === :checked || return bck_give_shared!(prog.shared)
    bck_extract!(prog, fn)
    v = bck_first_error!(prog, fn)
    if v !== nothing && bck_is_base((mi.def::Method).module)
        # Who calls a method of Base did not ask for the borrow checker. So it never throws, whatever others have defined for the functions that it
        # calls. Without hints, it is the same as without annotation.
        BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(mi.specTypes, bck_str("a method of Base is rejected: ", v[2].msg)))
        bck_remove_guard!(ir)
        return nothing
    elseif v !== nothing
        sv.src.inlining = SRC_FLAG_NEVER_INLINE # its callers were compiled as if it returned
        return BorrowckState(prog, fn, bck_reject(ir, prog, fn, v[1], v[2]), true)
    end
    if checked.ir === nothing # refused as a whole, so there is no code in which to look for hints
        bck_remove_guard!(ir)
        return bck_give_shared!(shared)
    end
    prog = BckProgram(all_.interp, all_.shared, all_.record[]; compiled=true)
    fn = bck_callee!(prog, mi, :call, nothing, 0)
    if BCK_HINTS[] && bck_may_have_hints(checked)
        bck_extract!(prog, fn, bck_copy_ir(ir), compute_ir_rettype(ir))
        bck_first_error!(prog, fn) === nothing && bck_accounts_for(prog, all_) && bck_place_hints!(prog, fn)
    end
    bck_add_lookups!(prog, sv)
    bck_keep!(all_, checked)
    if !isempty(fn.hints)
        # Such a method is not inlined, so that all hints are in code that was checked
        sv.src.inlining = SRC_FLAG_NEVER_INLINE
        BCK_STATS[3] += 1
        return BorrowckState(prog, fn, ir, false)
    end
    return BorrowckState(prog, fn, bck_remove_guard!(ir), false)
end

# The same with the code `allcalls` from `bck_keep_calls`, which has what would be inferred once more. It is `ir` and the calls that were removed from it, each
# at its place. So a single analysis is enough, and the hints can be put at the same places in `ir`. A removed call counts as a use of its operands,
# so a hint may come later than without it, but not earlier. Returns `missing` if there is an error, or a call was removed and something was refused.
# Then the method is checked the other way, which decides.
function bck_pass_whole!(allcalls::IRCode, ir::IRCode, sv::OptimizationState, mi::MethodInstance, shared::BckShared)
    prog = BckProgram(BorrowInterpreter(shared; compiled=true), shared; compiled=true)
    fn = bck_callee!(prog, mi, :call, nothing, 0)
    fn.annotated && fn.status === :checked || return bck_give_shared!(shared)
    bck_extract!(prog, fn, allcalls, compute_ir_rettype(ir))
    bck_first_error!(prog, fn) === nothing || return missing
    bck_accounts_for(prog, fn, allcalls, ir) || return missing
    BCK_HINTS[] && bck_place_hints!(prog, fn)
    # An object that nobody needs may not be there when the code runs
    filter!(h::BckHint -> ir.stmts[fn.ssa[h.var]][:stmt] !== nothing, fn.hints)
    bck_add_lookups!(prog, sv)
    bck_keep!(prog, fn)
    isempty(fn.hints) && return BorrowckState(prog, fn, bck_remove_guard!(ir), false)
    sv.src.inlining = SRC_FLAG_NEVER_INLINE # so that all hints are in code that was checked
    BCK_STATS[3] += 1
    return BorrowckState(prog, fn, ir, false)
end

# Does the result of inference have all code that the checker has to see? It does not if inference has left out a branch, or what comes after a call, and this
# may be because a call was evaluated, which `BorrowInterpreter` does not do.
function bck_is_whole(ci::CodeInfo, sv::OptimizationState)
    code, types, unreachable = ci.code, ci.ssavaluetypes::Vector{Any}, sv.unreachable
    left_out = computed = false
    for i = 1:length(code)
        i in unreachable && continue
        stmt = code[i]
        t = types[i]
        if isa(stmt, GotoIfNot)
            left_out |= i + 1 in unreachable || stmt.dest in unreachable
        elseif isa(stmt, EnterNode)
            left_out |= stmt.catch_dest in unreachable
        elseif !isa(sv.stmt_info[i], NoCallInfo)
            t === Bottom && bck_was_evaluated(sv.stmt_info[i]) && return false
            computed |= isa(t, PartialStruct) || isa(t, Const) && !issingletontype(widenconst(t))
        end
        left_out && computed && return false
    end
    return true
end

# A copy of this code after `compact!` which still has the calls that nobody needs
function bck_keep_calls(ir::IRCode)
    new = bck_copy_ir(ir)
    for stmts in (new.stmts, new.new_nodes.stmts), i = 1:length(stmts)
        stmts[i][:flag] &= ~IR_FLAG_TERMINATES # so they are not `IR_FLAGS_REMOVABLE`
    end
    return compact!(new)
end

# Is each statement of `ir` the same as in `allcalls`, or was it removed?
function bck_same_places(allcalls::IRCode, ir::IRCode)
    length(allcalls.stmts) == length(ir.stmts) || return false
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        stmt === nothing || bck_same_stmt(stmt, allcalls.stmts[i][:stmt]) || return false
    end
    return true
end
function bck_same_stmt(@nospecialize(a), @nospecialize(b))
    a === b && return true
    if isa(a, Expr)
        isa(b, Expr) && a.head === b.head && length(a.args) == length(b.args) || return false
        for i = 1:length(a.args)
            bck_same_stmt(a.args[i], b.args[i]) || return false
        end
        return true
    elseif isa(a, PhiNode)
        return isa(b, PhiNode) && a.edges == b.edges && bck_same_values(a.values, b.values)
    elseif isa(a, PhiCNode)
        return isa(b, PhiCNode) && bck_same_values(a.values, b.values)
    end
    return false
end
function bck_same_values(a::Vector{Any}, b::Vector{Any})
    length(a) == length(b) || return false
    for i = 1:length(a)
        isassigned(a, i) == isassigned(b, i) || return false
        isassigned(a, i) && !bck_same_stmt(a[i], b[i]) && return false
    end
    return true
end

function bck_was_evaluated(@nospecialize(info::CallInfo))
    if isa(info, ApplyCallInfo)
        for a in info.arginfo
            a === nothing && continue
            for c in a.each
                bck_was_evaluated(c.info) && return true
            end
        end
        return bck_was_evaluated(info.call)
    elseif isa(info, UnionSplitApplyCallInfo)
        for x in info.infos
            bck_was_evaluated(x) && return true
        end
        return false
    elseif isa(info, ModifyOpInfo) || isa(info, TaskCallInfo) || isa(info, MethodResultPure) || isa(info, VirtualMethodMatchInfo)
        return bck_was_evaluated(info.info)
    end
    isa(info, Union{MethodMatchInfo,UnionSplitInfo,InvokeCallInfo}) || return !isa(info, NoCallInfo)
    k = 0
    for i = 1:nsplit(info)::Int, _ in getsplit(info, i)
        k += 1
        isa(getresult(info, k), Union{ConcreteResult,SemiConcreteResult}) && return true
    end
    return false
end

# Is everything that was refused in the code with all calls, `all_`, also refused in the code that runs? If not, then a call was evaluated or removed
# that the checker does not understand, and then there are no hints. All other calls were checked, so it does not matter whether they run.
function bck_accounts_for(prog::BckProgram, all_::BckProgram)
    key(f::BckFn, v::BckViolation) = (f.mi === nothing ? f.sig : (f.mi::MethodInstance).def, f.role, v.rule, v.msg)
    left = Any[]
    for f in prog.fns, v in f.violations
        push!(left, key(f, v))
    end
    for f in all_.fns
        # It may be what this calls that was refused. Then the call has to be there.
        f.kept && f.tainted && !contains_is(prog.fns, f) && return false
        for v in f.violations
            k = key(f, v)
            i = findfirst(x -> x == k, left)
            i === nothing && return false
            deleteat!(left, i)
        end
    end
    return true
end

# The same for one analysis of all calls in `fn`: it is so if nothing was refused, or no call was removed.
function bck_accounts_for(prog::BckProgram, fn::BckFn, allcalls::IRCode, ir::IRCode)
    Base.any(f::BckFn -> f.tainted || !isempty(f.violations), prog.fns) || return true
    for v in fn.violations
        (v.idx <= 0 || v.idx > length(ir.stmts) || ir.stmts[v.idx][:stmt] === nothing) && return false
    end
    for i = 1:length(ir.stmts)
        ir.stmts[i][:stmt] === nothing || continue
        stmt = allcalls.stmts[i][:stmt]
        isa(stmt, Expr) && !bck_is_plain_builtin(stmt, allcalls) && return false
    end
    return true
end
# A builtin function that only looks at values, and calls nothing
bck_is_plain_builtin(stmt::Expr, ir::IRCode) = isexpr(stmt, :call) &&
    contains_is(BCK_PLAIN_BUILTINS, singleton_type(argextype(stmt.args[1], ir)))
const BCK_PLAIN_BUILTINS = Any[Core.:(===), Core.isa, Core.typeof, Core.apply_type, Core.tuple, Core.getfield, Core.Intrinsics.not_int]

### keeping what was found out, for the next method
#
# The compiler gets one method after the other, callees mostly first, and what a caller relies on is found out by checking all that it may call.
# So the last `BckShared` is kept. It is only good for the world that it was made for, since each definition makes a new one. Who takes it is the
# only one that has it until it is given back: another thread finds nothing there, and starts with nothing.
mutable struct BckKept
    @atomic shared::Union{Nothing,BckShared}
end
const BCK_KEPT = BckKept(nothing)
const BCK_KEPT_FRAMES = 500     # as many results of inference are kept: they are large
const BCK_KEPT_CODES = 10000
const BCK_KEPT_SOURCES = 1000   # also large

function bck_take_shared!(world::UInt)
    shared = @atomicswap :acquire_release BCK_KEPT.shared = nothing
    # (`BCK_REASONS` gets a reason when it is found, and would miss those that are known)
    shared === nothing && return BckShared(world)
    shared.world == world && BCK_REASONS[] === nothing && return shared
    return BckShared(world, shared.metas, shared.sources)
end
function bck_give_shared!(shared::BckShared)
    # The system image must not have it
    ccall(:jl_generating_output, Cint, ()) != 0 && JLOptions().incremental == 0 && return nothing
    empty!(shared.inferred)
    length(shared.frames) > BCK_KEPT_FRAMES && empty!(shared.frames)
    length(shared.sources) > BCK_KEPT_SOURCES && empty!(shared.sources)
    length(shared.callees) + length(shared.codes) + length(shared.catches) + length(shared.metas) > BCK_KEPT_CODES && return nothing
    @atomic :release BCK_KEPT.shared = shared
    return nothing
end

# The method of `fn` was accepted, in a program that starts with it. From here on, `fn` is what its callers have to know of it. (One that was
# rejected is checked again for each caller.)
function bck_keep!(prog::BckProgram, fn::BckFn)
    fn.kept = true
    prog.shared.callees[fn.mi] = Core.svec(fn, bck_caught(prog, fn), prog.record[], prog.fns, prog.bykey)
    return nothing
end

# (role => BckFn) for a method that the program can call, or `nothing`. After inlining, the code of a method can call what a kept callee calls.
const BCK_BELOW = IdDict{Any,Any}() # a key of `prog.bykey`: what is known about these
function bck_byrole(prog::BckProgram, mi::MethodInstance)
    byrole = get(prog.bykey, mi, nothing)
    (byrole === nothing && prog.compiled) || return byrole
    below = get(prog.bykey, BCK_BELOW, nothing)
    if below === nothing
        below = prog.bykey[BCK_BELOW] = IdDict{Any,Any}()
        seen, todo = IdSet{Any}(), Any[prog.fns]
        while !isempty(todo)
            for f in pop!(todo)::Vector{BckFn}
                (f.kept && !(f in seen)) || continue
                push!(seen, f)
                kept = prog.shared.callees[f.mi]::SimpleVector
                push!(todo, kept[4])
                for (key, x) in kept[5]::IdDict{Any,Any}
                    isa(key, MethodInstance) && !haskey(below, key) && (below[key] = Core.svec(x, kept[5]))
                end
            end
        end
    end
    r = get(below::IdDict{Any,Any}, mi, nothing)
    r === nothing && return nothing
    byrole, bykey = r::SimpleVector
    for fn in values(byrole::IdDict{Any,Any})
        haskey(bykey::IdDict{Any,Any}, fn) && (prog.bykey[fn] = bykey[fn]) # see `bck_caught`
    end
    return prog.bykey[mi] = byrole
end

# Add the edges that `bck_lookup!` and `bck_not_closed` collected, except for those that were added before
const BCK_ADDED = IdDict{Any,Any}() # a key of `prog.bykey`
function bck_add_lookups!(prog::BckProgram, sv::OptimizationState)
    added = get!(IdDict{Any,Any}, prog.bykey, BCK_ADDED)::IdDict{Any,Any}
    seen, todo = IdSet{BckRecord}(), BckRecord[prog.record[]]
    while !isempty(todo)
        record = pop!(todo)
        record in seen && continue
        push!(seen, record)
        for k = get(added, record, 0)::Int+1:length(record.edges)
            push!(sv.inlining.edges, record.edges[k])
        end
        added[record] = length(record.edges)
        for r in record.uses
            push!(todo, r)
        end
    end
    return
end

# The method was accepted, so the guard has done its work. Without it, the effects that are derived from the optimized code
# are the same as if there was no annotation.
function bck_remove_guard!(ir::IRCode)
    found = false
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        if isexpr(stmt, :call) && length(stmt.args) == 1 && singleton_type(argextype(stmt.args[1], ir)) === BCK_GUARD[]
            ir.stmts[i][:stmt] = true
            found = true
        end
    end
    # The branch is removed after inlining. Doing it here, with `compact!(ir, true)`, breaks an assumption of `sroa_pass!`.
    return ir
end

# After the other passes: remove hints that are not justified in the optimized code. The passes do not know what a hint
# does, and it may always be ignored, so the rest of the code is right without it.
function borrowck_finish!(st::BorrowckState, ir::IRCode, sv::OptimizationState)
    st.rejected || isempty(st.fn.hints) || (ir = bck_finish_hints!(st, ir, sv))
    bck_give_shared!(st.prog.shared)
    return ir
end
function bck_finish_hints!(st::BorrowckState, ir::IRCode, sv::OptimizationState)
    ir = compact!(ir)
    cells = false
    while true
        hint, why = bck_validate_hints(ir, st.prog, cells)
        if hint == 0
            cells && break
            cells = true # once more, for the hints that need more
            continue
        end
        BCK_STATS[4] += 1
        bck_refused(st.fn, why)
        BCK_DEBUG[] && Core.println("borrowck: a hint in ", bck_fn_name(st.fn), " was removed: ", why)
        ir.stmts[hint][:stmt] = bck_is_release(ir.stmts[hint][:stmt]) ? Int32(0) : nothing
    end
    bck_add_lookups!(st.prog, sv)
    return bck_resolve_finalizers!(st.prog, ir, sv)
end

# Check a method and all that it runs without a signature. Returns the first violation that makes the method an error, with the
# function it is in: its own code, or a closure, or the model of a function of Base that it calls, no matter how it gets there. A
# violation in the code of Base itself is no error, but nothing that gets there has a hint, as for everything that is rejected.
function bck_first_error!(prog::BckProgram, fn::BckFn)
    bck_solve!(prog)
    parts = BckFn[fn]
    first_ = nothing
    i = 1
    while i <= length(parts)
        f = parts[i]
        i += 1
        bck_check!(prog, f)
        if first_ === nothing && (f === fn || f.status === :model || f.status === :checked && (f.caller === fn ||
                bck_is_generated((f.mi::MethodInstance).def::Method) ||
                bck_is_keywordless(prog, (f.mi::MethodInstance).def::Method)))
            for v in f.violations
                v.rule === :unsupported || (first_ = (f, v); break)
            end
        end
        for b in f.blocks, op in b.ops
            (op.kind === OP_CALL || op.kind === OP_SPAWN || op.kind === OP_FIN) || continue
            g = op.fn::BckFn
            g.status === :trusted || g.annotated || g.ir === nothing || contains_is(parts, g) || push!(parts, g)
        end
    end
    first_ === nothing && bck_spread!(prog)
    return first_
end

# The checks found violations, so the functions that have them are rejected, and so are those that call them
function bck_spread!(prog::BckProgram)
    changed = true
    while changed
        changed = false
        for i = length(prog.fns):-1:1
            fn = prog.fns[i]
            fn.status === :trusted || fn.kept || (changed |= bck_signature!(fn))
        end
    end
    return
end

# The violation for which the compiler would replace the code of `mi` by an error. This does the same as `borrowck_pass!`.
function bck_compiled_error(mi::MethodInstance, shared::BckShared)
    prog = BckProgram(BorrowInterpreter(shared; compiled=true), shared; compiled=true)
    fn = bck_callee!(prog, mi, :call, nothing, 0)
    bck_extract!(prog, fn)
    r = bck_first_error!(prog, fn)
    r === nothing && bck_keep!(prog, fn)
    return r
end

# The methods with a signature that `prog` has, callees first as far as there is no recursion
function bck_callees_first(prog::BckProgram)
    out, seen = BckFn[], IdSet{Any}()
    todo = Pair{BckFn,Bool}[]       # with `true` if its callees were looked at
    for i = 1:length(prog.fns)
        push!(todo, prog.fns[i] => false)
        while !isempty(todo)
            fn, done = pop!(todo)
            if done
                fn.annotated && fn.status === :checked && push!(out, fn)
                continue
            end
            fn in seen && continue
            push!(seen, fn)
            push!(todo, fn => true)
            for b in fn.blocks, op in b.ops
                (op.kind === OP_CALL || op.kind === OP_SPAWN || op.kind === OP_FIN) && push!(todo, op.fn::BckFn => false)
            end
        end
    end
    return out
end

# Add those errors that `prog` does not have, for every method with a signature that the program may run
function bck_add_compiled_errors!(prog::BckProgram)
    seen = IdSet{Any}() # those that need no other look
    todo = MethodInstance[]
    for f in bck_callees_first(prog)
        mi = f.mi::MethodInstance
        any(v -> v.rule !== :unsupported, f.violations) ? push!(seen, mi) : push!(todo, mi)
    end
    # For some calls, code is used that was compiled for more types than those of the call, as if the arguments had `@nospecialize`. This
    # only follows the calls in such code. What it does is what the code for the types of the call does, which was checked. A function of
    # Base that calls one with a signature has to know it, and then the types at run time decide.
    wide = BckProgram(BorrowInterpreter(prog.shared), prog.shared)
    add!(fn::BckFn) = begin
        mi = fn.mi
        (fn.status === :trusted || mi === nothing || bck_is_base(mi.def::Method)) && return
        w = bck_compiled_instance(mi)
        w === mi || bck_callee!(wide, w, :call, nothing, 0)
        nothing
    end
    foreach(add!, prog.fns)
    i = 1
    while i <= length(wide.fns)
        f = wide.fns[i]
        if i > 500
            bck_violation!(prog.fns[1], :unsupported, 0, "the functions that code is compiled for are too many, or have no end")
            break
        end
        f.done || bck_extract!(wide, f)
        f.annotated && f.status === :checked && push!(todo, f.mi::MethodInstance)
        add!(f)
        i += 1
    end
    # The callees come first, so that their callers do not have to look at them again
    for mi in todo
        mi in seen && continue
        push!(seen, mi)
        r = bck_compiled_error(mi, prog.shared)
        r === nothing && continue
        f, v = r
        empty!(f.violations); empty!(f.lints); empty!(f.hints)
        push!(f.violations, v)
        push!(prog.fns, f)
    end
    return
end
# The instance whose code a call of `mi` runs, unless it is inlined
function bck_compiled_instance(mi::MethodInstance)
    m = mi.def::Method
    t = get_compileable_sig(m, mi.specTypes, mi.sparam_vals)
    (t === nothing || t === mi.specTypes) && return mi
    return specialize_method(m, t, typeintersect_env(t, m.sig)[2])
end

function bck_line(fn::BckFn, idx::Int)
    ir = fn.ir
    if ir === nothing || !(1 <= idx <= length(ir.stmts))
        mi = fn.mi
        return mi === nothing ? 0 : Int((mi.def::Method).line)
    end
    line, inside = bck_line_in_file(fn, ir, idx)
    inside && return line
    # The statement comes from a macro of another file. Is there something close that was given to this macro?
    for k = idx-1:-1:1
        l, inside = bck_line_in_file(fn, ir, k)
        inside && return l
    end
    return line
end

# The innermost location that is in the same file as the method, and whether it is the innermost one of all
function bck_line_in_file(fn::BckFn, ir::IRCode, idx::Int)
    file = ((fn.mi::MethodInstance).def::Method).file
    di, pc = ir.debuginfo, idx
    line = 0
    inside = false
    while di !== nothing && pc > 0
        while pc > 0 && has_prev_debuginfo(di, pc)
            di, pc = prev_debuginfo(di, pc)
        end
        pc > 0 || break
        inside = !isa(di.def, Symbol) || di.def === file
        if inside
            l = Int(source_location(di, pc).line)
            l > 0 ? (line = l) : (inside = false)
        end
        di, pc = edge_debuginfo(di, pc)
    end
    return line, inside
end

function bck_reject(old::IRCode, prog::BckProgram, fn::BckFn, in_::BckFn, v::BckViolation)
    err = Base._borrowck_error(v.rule, bck_message(in_, v), in_.mi, bck_line(in_, v.idx))
    # the statement of `fn` that leads there
    at, f = v.idx, in_
    while f !== fn && f.caller !== nothing
        at, f = f.calleridx, f.caller::BckFn
    end
    from = (fn.ir::IRCode).debuginfo
    di = copy(from)
    locs = zeros(Int32, 6)
    if 1 <= at <= length((fn.ir::IRCode).stmts)
        for k = 1:3
            locs[k] = locs[k+3] = from.codelocs[3 * (at - 1) + k]
        end
    end
    di.codelocs = locs
    stmts = InstructionStream(Any[Expr(:call, GlobalRef(Core, :throw), QuoteNode(err)), ReturnNode()],
        Any[Union{}, Union{}], CallInfo[NoCallInfo(), NoCallInfo()], locs, UInt32[IR_FLAG_NULL, IR_FLAG_NULL])
    cfg = CFG(BasicBlock[BasicBlock(StmtRange(1, 2), Int[0], Int[])], Int[]) # 0 is the entry, for inlining
    return IRCode(stmts, cfg, di, old.argtypes, old.meta, old.sptypes, old.valid_worlds)
end

function bck_message(fn::BckFn, v::BckViolation)
    v.other > 0 || return v.msg
    l = bck_line(fn, v.other)
    return l > 0 && l != bck_line(fn, v.idx) ? bck_str(v.msg, " (that was in line ", l, ")") : v.msg
end

# Can there be an `IOBuffer` in a value of this type?
function bck_may_hold_buffer(@nospecialize(t), seen::IdSet{Any}=IdSet{Any}())
    t = unwrap_unionall(widenconst(t))
    isa(t, Union) && return bck_may_hold_buffer(t.a, seen) || bck_may_hold_buffer(t.b, seen)
    isvarargtype(t) && return !isdefined(t, :T) || bck_may_hold_buffer(t.T, seen)
    bck_kind(t) === BCK_PLAIN && return false
    isa(t, DataType) || return true
    hasintersect(t, Base.GenericIOBuffer) && return true
    t === String && return false
    (t in seen) && return false
    (length(seen) > 100 || !isconcretetype(t) || t === Task) && return true
    push!(seen, t)
    for p in t.parameters
        isa(p, Type) && bck_may_hold_buffer(p, seen) && return true
    end
    (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t)) && return false
    contains_is(BCK_SYNC, t.name) && bck_is_base(t.name.module) && return false # they also hold tasks and exceptions, but do not give them out
    t.name.module === Core && t.name !== Tuple.name && return true
    for i = 1:fieldcount(t)
        bck_may_hold_buffer(fieldtype(t, i), seen) && return true
    end
    return false
end

# `take!` and `takestring!` return the memory of the buffer. If the buffer was made from an array, then somebody else may have this
# array. So each buffer has to be followed back to a call of `IOBuffer()`, and no trusted function of a user may get hold of one.
function bck_check_buffers!(prog::BckProgram, entry::BckFn)
    for i = 1:length(prog.fns)
        f = prog.fns[i]
        for b in f.blocks, op in b.ops
            op.kind === OP_CALL || continue
            g = op.fn::BckFn
            g.mi === nothing && g.status === :trusted && length(g.argtypes) == 2 || continue
            what = singleton_type(g.argtypes[1])
            what === Base.take! || what === Base.takestring! || continue
            why = bck_buffer_origin(prog, entry, f, op.args[2])
            for h in prog.fns
                why === nothing && h.status === :trusted && h.mi !== nothing && Base.any(bck_may_hold_buffer, h.argtypes) || continue
                why = bck_str("the trusted function `", (h.mi.def::Method).name, "` may have changed it")
            end
            why === nothing || bck_violation!(f, :unsupported, op.idx, bck_str("a buffer from outside of the program: `", what,
                "` returns its contents, which may be an array that somebody else has; ", why))
        end
    end
    return nothing
end
# Where may the buffer in variable `v` of `fn` come from, other than from `IOBuffer()`? Returns `nothing` if that is all.
function bck_buffer_origin(prog::BckProgram, entry::BckFn, fn::BckFn, v::Int)
    todo = Tuple{BckFn,Int}[(fn, v)]
    seen = IdDict{BckFn,BitSet}()
    while !isempty(todo)
        f, v = pop!(todo)
        v > 0 || return "it comes from an unknown place"
        vs = get!(BitSet, seen, f)::BitSet
        v in vs && continue
        push!(vs, v)
        known = false
        for k = 1:length(f.params)
            f.params[k] == v || continue
            f === entry && return "it is an argument of the entry point"
            f.role === :call || return "it is an argument of a task or finalizer"
            for g in prog.fns, b in g.blocks, op in b.ops
                op.kind === OP_CALL && op.fn === f || continue
                known = true
                k <= length(op.args) || return "it comes from an unknown place"
                push!(todo, (g, op.args[k]))
            end
        end
        for b in f.blocks, op in b.ops
            op.dst == v || continue
            known = true
            if op.kind === OP_COPY
                for a in op.args
                    push!(todo, (f, a))
                end
            elseif op.kind === OP_CALL
                g = op.fn::BckFn
                if g.status === :trusted
                    g.mi === nothing && length(g.argtypes) == 1 && isType(g.argtypes[1]) && type_parameter(g.argtypes[1]) === Base.IOBuffer ||
                        return bck_str("it comes from `", bck_fn_name(g), "`")
                else
                    for c in g.blocks
                        c.term == 0x01 && push!(todo, (g, c.retv))
                    end
                end
            else
                return "it was taken out of another object"
            end
        end
        known || return "it comes from an unknown place"
    end
    return nothing
end

"""
    borrowck_program(mi, world) -> (prog, fn)

Check everything that can be reached from `mi`, for `check_program`. All violations are in `prog.fns[i].violations`.
"""
function borrowck_program(mi::MethodInstance, world::UInt)
    shared = BckShared(world)
    prog = BckProgram(BorrowInterpreter(shared), shared)
    fn = bck_callee!(prog, mi, :call, nothing, 0)
    for i = 1:length(fn.params)
        if fn.params[i] != 0 && fn.ptrk[fn.params[i]] != -1
            bck_violation!(fn, :unsupported, 0, "the entry point takes a pointer")
        end
    end
    bck_solve!(prog)
    bck_check_buffers!(prog, fn)
    for f in prog.fns
        f.status === :trusted || f.ir === nothing || bck_check!(prog, f)
    end
    bck_spread!(prog)
    JLOptions().check_bounds == 2 &&
        bck_violation!(fn, :bounds, 0, "Julia was started with `--check-bounds=no`")
    (JLOptions().compile_enabled == 0 || JLOptions().compile_enabled == 3) &&
        bck_violation!(fn, :setup, 0, JLOptions().compile_enabled == 0 ?
            "Julia was started with `--compile=no`" : "Julia was started with `--compile=min`")
    for (P, f, idx) in prog.views
        for (V, g) in prog.shrinks
            hasintersect(P, V) || continue
            bck_violation!(f, :bounds, idx, bck_str("a view of a `", P, "` is used, but `", g,
                "` may make such an array shorter in this program, and views do not check this"))
            break
        end
    end
    marker = isdefined(Base, :borrow_mut) ? getfield(Base, :borrow_mut) : nothing
    for f in prog.fns
        f.status === :trusted || f.ir === nothing || bck_lint!(prog, f, marker)
        bck_place_hints!(prog, f)
    end
    bck_add_compiled_errors!(prog)
    return prog, fn
end

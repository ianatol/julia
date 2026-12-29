# Types that all files of the new core share. interface.md explains how they are used.
#
# This file is loaded before `Dict`, `@enum` and `@kwdef` exist, so that it can become a part of the compiler:
# enumerations are `UInt8` constants, and tables are `IdDict`s.

# The exported names of `Base`, as far as they exist by then, are visible. Others are listed here. A file that needs more of them
# has its own `using ...: ...` at the top.

using Core: Builtin, CodeInstance, IntrinsicFunction, MethodInstance, SimpleVector
using Core.IR
using Base: IdSet, isconcretetype, isdispatchelem, isdispatchtuple, type_parameter, isexpr, isfieldatomic, isvarargtype, moduleroot, unwrap_unionall, RefValue
using ..Compiler:
    AbstractInterpreter, BasicBlock, BckCodeCache, CFG, CachedMethodTable, Const, IRCode, IR_FLAG_INBOUNDS,
    IR_FLAGS_REMOVABLE, InferenceCache, InferenceParams, InferenceResult, InferenceState, InternalCodeCache,
    InternalMethodTable, MethodMatch, OptimizationParams, OptimizationState, WorldRange,
    AbsIntState, ArgInfo, Conditional, Effects, Future, RTEffects, StatementState, VarTable,
    abstract_eval_value, TryCatchFrame, block_for_inst, frame_parent, gethandler, ignorelimited, instanceof_tfunc, widenslotwrapper,
    InferenceProof, IRInterpretationState, InvokeCall, MethodCallResult, StmtInfo,
    argextype, compact!, find_free_typevars, method_table, run_passes_ipo_safe, singleton_type, specialize_method,
    findall, MethodLookupResult, typeinf, typeinf_frame, typeintersect, uniontypes, widenconst, _uncompressed_ir

# Is this a module of Julia itself? The compiler is one with a root of its own. The standard libraries are not
is_julia_module(mod::Module) = (root = moduleroot(mod); root === Core || root === Base || root === moduleroot(Compiler))

# All methods of Julia, as they were when it was built. A method that somebody adds to a module of Julia later, with `@eval Base`, is one of the user. `freeze_methods!` has to be called once, at
# the end of the build of Base. Until then every method counts as one of the user, which is more strict. When this file is loaded into a complete Julia, it is called here
const JULIA_METHODS = IdSet{Method}()
function freeze_methods!()
    isempty(JULIA_METHODS) || throw(ArgumentError("the methods of Julia are stored already"))
    Base.visit(Core.methodtable) do m
        m isa Method && is_julia_module(m.module) && push!(JULIA_METHODS, m)
        return true
    end
    return nothing
end
Base.isdefined(Base, :end_base_include) && freeze_methods!()
is_julia_method(m::Method) = m in JULIA_METHODS

# Text is only made for reports
str(@nospecialize(xs...)) = Base.string(xs...)::String

################
# Enumerations #
################

# What a ticket allows
const T_FORM      = 0x01    # a statement form, or a call of `!==` or `>:`
const T_BUILTIN   = 0x02
const T_INTRINSIC = 0x03
const T_ROW       = 0x04    # the call of an audited method, `id` is the row
const T_MAKER     = 0x05    # `new` of a type of Base in a maker, `id` is the maker
const T_BODY      = 0x06    # the call of a method whose body is read
const T_TRUSTED   = 0x07    # the call of a method with `@own trusted=`

# What the call of a row becomes
const L_CALL    = 0x01      # a call of a trusted function with the signature of the row
const L_READ    = 0x02      # reads of all tracked arguments. The result is plain or static
const L_RELEASE = 0x03      # a release of the arguments with MODE_V
const L_MOVE    = 0x04      # a call that takes the argument and returns it as something new

# What a function does with an argument
const MODE_VALUE = 0x00     # no reference that matters. In a row: the argument must not be tracked, otherwise the row does not fit
const MODE_B     = 0x01     # borrow: only reads it
const MODE_M     = 0x02     # mut: may change it
const MODE_V     = 0x03     # move: takes it

# Where a result comes from. A number above 0 is the group of a parameter
const RET_STATIC = 0        # only in rows and signatures: the type of the result is plain or shared
const RET_NONE   = -1       # no reference, or no result
const RET_NEW    = -2       # a region of its own

# What has to hold at a call of a row
const P_ANY_BITS   = 0x01   # `any_bits(eltype)` for the array type that the argument is, or has as its type
const P_IN_HANDLER = 0x02   # the statement is in a `catch` block. The argument number has no meaning
const P_LENGTH     = 0x03   # stage 2, always false
const P_STATE      = 0x04   # stage 2, always false
const P_COUNTABLE  = 0x05   # the argument is a range of `Int` whose number of elements is less than 2^64, so that `length` is not wrong without saying so
const P_NO_REFERENCE = 0x06 # the argument, and so an array of such elements, has no reference inside

# What values of a type can refer to
const K_PLAIN   = 0x00      # nothing
const K_SHARED  = 0x01      # only what never changes
const K_TRACKED = 0x02      # anything else

# Operations. interface.md says what each of them means. There are more kinds in later stages (tasks, pointers, finalizers, synchronized
# objects). Until then, no file knows them, and `verify` refuses any other number.
const OP_ALLOC   = 0x01     # dst = a new object that refers to anything in args
const OP_COPY    = 0x02     # dst = one of args, or an immutable value that consists of them
const OP_LOAD    = 0x03     # dst = anything that can be reached from args[1]
const OP_STORE   = 0x04     # store a reference to args[2] in an object of args[1]
const OP_READ    = 0x05     # read plain data of args[1]
const OP_WRITE   = 0x06     # write plain data in args[1]
const OP_CALL    = 0x07     # dst = L.cfns[fn](args...)
const OP_RELEASE = 0x08     # give up everything that can be reached from args

# How a block ends
const TERM_GOTO  = 0x00
const TERM_RET   = 0x01
const TERM_THROW = 0x02

############
# Refusals #
############

# The closed list of phrases. The text of a refusal is this text, and then the detail
const PHRASES = Pair{Symbol,String}[
    :form         => "this kind of statement is not in the accepted language",
    :operand      => "this operand is not in the accepted language",
    :builtin      => "this builtin function is not in the accepted language, or not with these arguments",
    :intrinsic    => "this intrinsic function is not in the accepted language, or not with these arguments",
    :field        => "this field cannot be accessed",
    :new          => "an object of this type cannot be created here",
    :global       => "this global is not constant, or its value is not in the accepted language",
    :bounds       => "`@inbounds` is not supported",
    :cases        => "too many combinations of types",
    :not_concrete => "the type of an argument is not known",
    :no_method    => "there is not exactly one method for these types",
    :types        => "the audited method is not audited for these types",
    :premise      => "a condition of the audited method is not known to hold",
    :closure      => "the audited method reaches code here that is not part of its audit",
    :needs        => "this function of Base is only safe for some arguments, and was not audited",
    :not_readable => "the body of this method cannot be read, and it was not audited",
    :inference    => "type inference gave no result",
    :native       => "the native code may not do what the source says, as the compiler does not know the types",
    :too_large    => "the program is too large",
    :setup        => "programs cannot be checked in this session",
    :accounting   => "the accounting of the checker does not agree",
    :loop_store   => "a reference is stored in a loop, and the compiler can tell the garbage collector about it too early",
    :solution     => "the second look at the regions does not agree",
    :internal     => "internal error of the borrow checker"]

# Details that have a meaning for tests, by phrase
const NOT_READABLE_NO_SOURCE    = "it has no Julia source"
const NOT_READABLE_GENERATED    = "it is a generated function"
const NOT_READABLE_CCALLABLE    = "it can be called from C"
const NOT_READABLE_PROMISE      = "it has a promise about its effects"
const NOT_READABLE_CALL_PROMISE = "a statement in it has a promise about its effects"
const NOT_READABLE_SOURCE       = "its source has an object that only the compiler makes, in a place where the compiler does not expect one"
const NOT_READABLE_TRUSTED      = "it only says that it can be trusted. For a method of Julia, this needs an audit"
const TOO_LARGE_PROGRAM         = "more than 3000 instances"
const TOO_LARGE_METHOD          = "more than 200 instances of one method"
const TOO_LARGE_TYPE            = "types with more than 2000 parts"

struct Refusal
    idx::Int32          # the statement; 0 for the whole body
    phrase::Symbol      # one of `PHRASES`
    text::String
    sig::Any            # the signature that would need a row, or `nothing`
    line::Int32         # if the reason is in the body of the method: its line there, or 0 if it is not known. Only for reports
end
Refusal(idx::Int32, phrase::Symbol, text::String, @nospecialize(sig)) = Refusal(idx, phrase, text, sig, Int32(0))

function phrase_text(phrase::Symbol)
    for i = 1:length(PHRASES)
        p = PHRASES[i]
        p.first === phrase && return p.second
    end
    return nothing
end

# The only way to make a refusal. A phrase that is not listed becomes `:internal`, which is still a refusal
function refusal(idx::Int, phrase::Symbol, detail::String="", @nospecialize(sig)=nothing, line::Int=0)
    text = phrase_text(phrase)
    text === nothing && return Refusal(Int32(idx), :internal, str(phrase_text(:internal), ": unknown phrase ", phrase, ": ", detail), sig)
    return Refusal(Int32(idx), phrase, isempty(detail) ? text : str(text, ": ", detail), sig, Int32(line))
end

# The rule under which a refusal is reported
report_rule(r::Refusal) = r.phrase === :bounds ? :bounds : :unsupported

########################
# Programs and tickets #
########################

# A method for some types and constant arguments. `consts` are pairs of a position (1 is the called object) and a `Symbol`,
# with increasing positions. Two keys are `===` if and only if they mean the same, so they can be keys of an `IdDict`.
struct FnKey
    mi::MethodInstance
    consts::Tuple
    function FnKey(mi::MethodInstance, consts::Tuple=())
        last = 0
        for i = 1:nfields(consts)
            c = Core.getfield(consts, i)::Tuple{Int,Symbol}
            c[1] > last || throw(ArgumentError("FnKey: positions have to increase"))
            last = c[1]
        end
        return new(mi, consts)
    end
end

struct Ticket
    idx::Int32          # the statement in `KFn.ir`
    n::Int16            # for calls of methods: the case, from 1 (see `split_cases`). Otherwise 0
    kind::UInt8         # T_*
    id::Int32           # of the row or maker, otherwise 0
    callee::Union{Nothing,FnKey}    # for T_ROW, T_BODY and T_TRUSTED
end
# For T_FORM, T_BUILTIN and T_INTRINSIC
Ticket(idx::Int, kind::UInt8) = Ticket(Int32(idx), Int16(0), kind, Int32(0), nothing)
Ticket(idx::Int, n::Int, kind::UInt8, id::Int, callee::Union{Nothing,FnKey}) = Ticket(Int32(idx), Int16(n), kind, Int32(id), callee)

# A variable: something that refers to tracked objects. Values of a plain or shared type have no variable.
# Regions are a union-find over the variables of a function: `parent` is the variable itself for the root of a region.
mutable struct Var
    parent::Int
    const ssa::Int      # the statement whose value it holds, minus the position for an argument, or 0 in tests
    const type::Any     # the type for which it was made. Always of the kind K_TRACKED
end

struct Op
    kind::UInt8         # OP_*
    idx::Int            # the statement in `KFn.ir` that it is for, or 0 in tests
    n::Int              # the case of the ticket that it is for. For a phi node: the basic block from which control comes. Otherwise 0
    dst::Int            # a variable, or 0 for none
    args::Vector{Int}   # variables. 0 stands for a plain or shared value, and is only possible in OP_CALL
    fn::Int             # OP_CALL: the number of the callee in `Ledger.cfns`, otherwise 0
end
Op(kind::UInt8, idx::Int, dst::Int, args::Vector{Int}; n::Int=0, fn::Int=0) = Op(kind, idx, n, dst, args, fn)

mutable struct Block
    const ops::Vector{Op}
    const succs::Vector{Int}
    handler::Int            # a block, or 0
    term::UInt8             # TERM_*
    retv::Int               # TERM_RET: a variable, or 0 if the result is plain or shared
    retidx::Int             # the statement of the end of the block, or 0
    usable::BitSet          # the variables that may be used at the start of the block. Set by `solve!`
end
Block(handler::Int=0) = Block(Op[], Int[], handler, TERM_GOTO, 0, 0, BitSet())

struct Violation
    rule::Symbol        # one of `RULES`
    text::String
    idx::Int            # the statement, or 0
    other::Int          # another statement that has to do with it, or 0
end

const RULES = Symbol[:aliased_arguments, :bounds, :no_signature, :not_owned, :read_only, :shared_state, :signature,
    :unsupported, :use_after_move]

# A function as the solver sees it
mutable struct CFn
    const number::Int               # its position in `Ledger.cfns`
    const name::String              # for reports. Without spaces, unique
    const status::Symbol            # :checked, :library (a body of Base or Core) or :trusted (a row, or `@own trusted=`)
    const reason::String            # for `@own trusted=`: the reason
    const key::FnKey
    const row::Int                  # the id of the row, or 0
    const annotated::Bool           # its signature was written with `@own` or `@borrowck`. The solver must not change it
    const argtypes::Vector{Any}     # the type of each argument, the called object included
    const vars::Vector{Var}
    const params::Vector{Int}       # variables, or 0 for a plain or shared one. First one for each of `argtypes`, then parts
    const origin::Vector{Int}       # for each of `params`: the argument that it is, or is a part of
    const group::Vector{Int}        # for each of `params`: the first one in the same region, or 0 if the parameter is 0
    const mode::Vector{UInt8}       # for each of `params`: the MODE_* of its region, or MODE_VALUE if the parameter is 0
    ret::Int                        # RET_NONE, RET_NEW or a group
    const blocks::Vector{Block}     # empty for :trusted
    const violations::Vector{Violation}
    const lints::Vector{Violation}
end
function CFn(number::Int, name::String, status::Symbol, key::FnKey; reason::String="", row::Int=0, annotated::Bool=false,
             argtypes::Vector{Any}=Any[])
    return CFn(number, name, status, reason, key, row, annotated, argtypes, Var[], Int[], Int[], Int[], UInt8[], RET_NONE,
               Block[], Violation[], Violation[])
end

mutable struct KFn
    const key::FnKey
    const number::Int               # its position in `Ledger.order`, and of its `CFn` in `Ledger.cfns`
    ir::Union{Nothing,IRCode}       # `nothing` if there is a refusal for the whole body
    const tickets::Vector{Ticket}   # sorted by statement and case
    const refusals::Vector{Refusal}
    maker::Int                      # the id of the maker that this method is, or 0
    cfn::Union{Nothing,CFn}         # set by `lower!`
end
KFn(key::FnKey, number::Int, ir::Union{Nothing,IRCode}) = KFn(key, number, ir, Ticket[], Refusal[], 0, nothing)

# What the verdict relies on, besides the code
struct Lookup
    sig::Any
    method::Union{Nothing,Method}   # `nothing`: no method fits
    worlds::WorldRange
end
struct BindingUse
    ref::GlobalRef
    value::Any
    worlds::WorldRange
end

###################
# Audited methods #
###################

# A global in the code of audited methods, and what it was when the table was made. The gate and the audit compare it again in the world of each check
struct RowGlobal
    ref::GlobalRef
    known::Bool                         # was it a constant?
    value::Any
end

struct Row
    id::Int
    method::Method
    types::Type                         # `mi.specTypes <: types`. May be a `Union` of tuples
    lowering::UInt8                     # L_*
    modes::Vector{UInt8}                # MODE_*
    groups::Vector{Int8}                # the first argument of the group, or 0
    ret::Int8                           # RET_* or a group
    premises::Vector{Tuple{UInt8,Int}}  # P_*, position of the argument
    below::Vector{Method}               # all methods that the body can reach
    needs::Vector{Method}               # those of `below` whose safety depends on this caller
    foreign::Vector{Tuple{String,Bool}} # C functions that are reached, and if they may run Julia code
    globals::Vector{RowGlobal}          # all globals in the source of `method` and of `below`
end

struct Maker
    id::Int
    method::Method
    types::Type
    makes::Core.TypeName                # `new` of these types is allowed in the body
    invariant::String
end

struct Need
    method::Method
    text::String
end

struct RowTable
    rows::Vector{Row}
    makers::Vector{Maker}
    needs::Vector{Need}
    function RowTable(rows::Vector{Row}, makers::Vector{Maker}, needs::Vector{Need})
        for i = 1:length(rows), j = 1:(i - 1)
            a, b = rows[i], rows[j]
            a.id == b.id && throw(ArgumentError("RowTable: two rows with one id"))
            a.method === b.method && !(typeintersect(a.types, b.types) === Union{}) &&
                throw(ArgumentError("RowTable: two rows overlap"))
        end
        for i = 1:length(makers)
            for j = 1:(i - 1)
                a, b = makers[i], makers[j]
                a.id == b.id && throw(ArgumentError("RowTable: two makers with one id"))
                a.method === b.method && !(typeintersect(a.types, b.types) === Union{}) &&
                    throw(ArgumentError("RowTable: two makers overlap"))
            end
            for j = 1:length(rows)
                rows[j].id == makers[i].id && throw(ArgumentError("RowTable: a row and a maker with one id"))
                rows[j].method === makers[i].method && throw(ArgumentError("RowTable: a row and a maker for one method"))
            end
        end
        return new(rows, makers, needs)
    end
end
RowTable() = RowTable(Row[], Maker[], Need[])

# The table of Julia itself. It is set once, when the image is built. Tests pass a table to `check` instead
const ROW_TABLE = RefValue{RowTable}(RowTable())
const ROW_TABLE_FROZEN = RefValue{Bool}(false)
function set_row_table!(t::RowTable)
    ROW_TABLE_FROZEN[] && throw(ArgumentError("the table of the borrow checker is set already"))
    ROW_TABLE[] = t
    ROW_TABLE_FROZEN[] = true
    return nothing
end

# Make a row from the notation of the records, which counts arguments without the called object. An entry of `modes` is
# :value, :borrow, :mut, :move, or :into1, :into2, ... for "in the same region as argument 1, 2, ...". `ret` is :none, :static, :new,
# or the number of an argument. In `premises`, argument 0 is the called object. The last mode is repeated for further arguments of a method with varargs.
function mkrow(id::Int, method::Method, @nospecialize(types::Type), lowering::UInt8, modes::Tuple, @nospecialize(ret);
               premises::Vector{Tuple{UInt8,Int}}=Tuple{UInt8,Int}[], below::Vector{Method}=Method[], needs::Vector{Method}=Method[],
               foreign::Vector{Tuple{String,Bool}}=Tuple{String,Bool}[], globals::Vector{RowGlobal}=row_globals(method, below))
    ms, gs = UInt8[MODE_VALUE], Int8[0]
    for i = 1:length(modes)
        mode = modes[i]::Symbol
        if mode === :value
            push!(ms, MODE_VALUE); push!(gs, Int8(0))
        elseif mode === :borrow || mode === :mut || mode === :move
            push!(ms, mode === :borrow ? MODE_B : mode === :mut ? MODE_M : MODE_V); push!(gs, Int8(i + 1))
        else
            j = 1
            while j < i && mode !== Base.Symbol("into", j)
                j += 1
            end
            j < i && ms[j+1] !== MODE_VALUE && gs[j+1] == j + 1 || throw(ArgumentError(str("mkrow: unknown mode ", mode)))
            push!(ms, ms[j+1]); push!(gs, Int8(j + 1))
        end
    end
    if ret isa Int
        1 <= ret < length(gs) && gs[ret+1] == ret + 1 || throw(ArgumentError("mkrow: the result has no region"))
        r = Int8(ret + 1)
    else
        r = ret === :none ? Int8(RET_NONE) : ret === :static ? Int8(RET_STATIC) : ret === :new ? Int8(RET_NEW) :
            throw(ArgumentError("mkrow: unknown result"))
    end
    ps = Tuple{UInt8,Int}[(p[1], p[2] + 1) for p in premises]
    return Row(id, method, types, lowering, ms, gs, r, ps, below, needs, foreign, globals)
end

# The mode and group of an argument at a call, for methods with varargs too
row_mode(r::Row, i::Int) = r.modes[min(i, length(r.modes))]
row_group(r::Row, i::Int) = Int(r.groups[min(i, length(r.groups))])

##############
# The ledger #
##############

# Everything that the kernel found out about one program
mutable struct Ledger
    const world::UInt
    const entry::FnKey
    const table::RowTable
    const fns::IdDict{FnKey,KFn}
    const order::Vector{KFn}        # the values of `fns` in the order in which they were found. The first one is the entry point
    const evidence::Vector{Any}     # `Lookup` and `BindingUse`
    const refusals::Vector{Refusal} # about the program as a whole: :setup, :too_large
    const cfns::Vector{CFn}         # set by `lower!`: first one for each of `order`, with the same numbers, then rows and trusted functions
end
Ledger(world::UInt, entry::FnKey, table::RowTable) =
    Ledger(world, entry, table, IdDict{FnKey,KFn}(), KFn[], Any[], Refusal[], CFn[])

# Add a body to the program, or find it. `ir === nothing` with a refusal is only possible for the entry point
function add_fn!(L::Ledger, key::FnKey, ir::Union{Nothing,IRCode})
    fn = get(L.fns, key, nothing)
    fn === nothing || return fn
    fn = KFn(key, length(L.order) + 1, ir)
    push!(L.order, fn)
    L.fns[key] = fn
    return fn
end

function refused(L::Ledger)
    isempty(L.refusals) || return true
    isempty(L.order) && return true
    for fn in L.order
        isempty(fn.refusals) || return true
        fn.ir === nothing && return true
    end
    return false
end

function violated(L::Ledger)
    for c in L.cfns
        isempty(c.violations) || return true
    end
    return false
end

# The tickets of one statement
function tickets_at(fn::KFn, idx::Int)
    ts = Ticket[]
    for t in fn.tickets
        Int(t.idx) == idx && push!(ts, t)
    end
    return ts
end

# The region of a variable: the number of its root
function region(c::CFn, v::Int)
    while c.vars[v].parent != v
        v = c.vars[v].parent
    end
    return v
end

# Only for reports. (The types would be more exact, but to print them takes longer than to check a small function)
cfn_name(key::FnKey, number::Int) = str((key.mi.def::Method).name, "#", number)

##########################
# The code that is read  #
##########################

# An operand of a call: the value `x`, or the element `elt` of the tuple `x` if it was given as `x...`. `type` is an element of the inference lattice.
struct Operand
    x::Any
    elt::Int
    type::Any
end

# What a call calls, and with what. The first one is the called object. `f(a, t...)` is written `Core._apply_iterate(iterate, f, (a,), t)`,
# and becomes the call of `f` with the elements. Returns `nothing` if the number of elements is not known, or if it does not go through `iterate`.
# For a tuple this is never called. In the code of Julia (`audited`) it may also be `Core.iterate`, which is another function.
function call_operands(ir::IRCode, call::Expr, audited::Bool=false)
    ops = Operand[Operand(a, 0, argextype(a, ir)) for a in call.args]
    isempty(ops) && return nothing
    singleton_type(ops[1].type) === Core._apply_iterate || return ops
    length(ops) >= 3 || return nothing
    it = singleton_type(ops[2].type)
    it === Base.iterate || audited && it === Core.iterate || return nothing
    r = Operand[ops[3]]
    for i = 4:length(ops)
        t = ops[i].type
        T = widenconst(t)
        T isa DataType && T.name === Tuple.name && !Base.isvatuple(T) || return nothing
        for k = 1:length(T.parameters)
            e = t isa Compiler.PartialStruct && k <= length(t.fields) ? t.fields[k] :
                t isa Const ? Const(Core.getfield(t.val, k)) : T.parameters[k]
            push!(r, Operand(ops[i].x, k, e))
        end
    end
    return r
end

# The type of an operand as dispatch sees it. For a constant type `T` this is `Core.TypeEgal{T}`, the type of only this object. `Type{T}` is not
# the same: it has all types that are equal to `T`, and with it as the signature a body is read with other static parameters than it has when it runs
# (`f(x::S) where S` with the argument `Int` has `S === DataType`, and not `Type{Int}`).
dispatch_type(@nospecialize(t)) = widenconst(t)

# Can this be a type of which inference only knows something like `Type{T}`, and not which object it is? At a call, inference then matches `Type{T}`
# with the signatures of methods, although the type of the object is `DataType`, `UnionAll` or another one. So it may have a wrong
# idea of the static parameters and of the result. Such a type is no problem as a parameter of a type like `Vector{Type{Int}}`, as this is one
# type, but the types of a tuple are matched like arguments. `Type` alone has no such effect, and is allowed if `any`.
function is_vague_type(@nospecialize(t), any::Bool=false)
    t isa Const && return false
    if t isa Compiler.PartialStruct
        for f in t.fields
            f isa TypeofVararg || is_vague_type(f, any) && return true
        end
        T = t.typ
        # The fields say more than the type, if there is one for each element
        T isa DataType && T.name === Tuple.name && length(t.fields) == length(T.parameters) && !Base.isvatuple(T) && return false
        return is_vague_type(T, any)
    end
    t isa TypeofVararg && return Base.isdefined(t, :T) && is_vague_type(t.T, any)
    t = t isa Union{Type,TypeVar} ? t : widenconst(t)
    t isa TypeVar && return is_vague_type(t.ub, any)
    t === Union{} && return false
    t isa Union && return is_vague_type(t.a, any) || is_vague_type(t.b, any)
    (t === Type || t === Core.AnyType) && return !any       # the same set of objects: `Vector{Type}` is a `Vector{Core.AnyType}`
    t isa UnionAll && return is_vague_type(t.body, any)
    Compiler.isconstType(t) && return false
    Base.isType(t) && return true
    t isa DataType && t <: Tuple || return false
    for p in t.parameters
        is_vague_type(p, any) && return true
    end
    return false
end

# The combinations of types after union splitting, in the order in which `Ticket.n` counts them: the types of a union as `uniontypes` has them,
# and the last operand changes fastest. `nothing` if there are more than 16.
function split_cases(types::Vector{Any})
    cases = Vector{Any}[Any[]]
    for t in types
        ts = uniontypes(t)
        length(cases) * length(ts) <= 16 || return nothing
        next = Vector{Any}[]
        for c in cases, u in ts
            push!(next, push!(copy(c), u))
        end
        cases = next
    end
    return cases
end

# The compiler runs a function while it compiles, if it knows the arguments and that there are no effects, or goes through its optimised code with what it knows of the arguments. A program that is not
# checked yet must not be run. But then the compiler knows a result of which the check only knows a type, and what it does with this is not tested by anybody: a wrong idea of what can throw,
# or of the intersection of two types, can start with it. So this writes down each call for which the compiler can know more than the check, and there must be none.
#
# Methods of Julia are run like the compiler does it, if they reach no method of a program, not even one that a program adds to a function of Julia: what comes out is a claim like all others
mutable struct Evaluated
    could::Bool                         # could the compiler run the call that is looked at now?
    semi::Any                           # what it knows of the result from the optimised code, or `nothing`
    ours::Bool                          # is this the call of a method of Julia?
    const lost::Vector{MethodInstance}  # the calls of which it can know more
    const reach::IdDict{Any,Bool}       # what `only_julia` found
end
Evaluated() = Evaluated(false, nothing, false, MethodInstance[], IdDict{Any,Bool}())
function forget!(known::Evaluated)
    known.could, known.semi, known.ours = false, nothing, false
    empty!(known.lost)
    return nothing
end

# Does this code, or anything that inference looked at for it, belong to a method that Julia did not have when it was built?
function only_julia(proof::InferenceProof)
    todo, seen = Any[proof], IdSet{Any}()
    while !isempty(todo)
        x = pop!(todo)
        x in seen && continue
        push!(seen, x)
        if x isa CodeInstance
            push!(todo, Compiler.get_ci_mi(x))
            Base.isdefined(x, :edges) || return false
            append!(todo, x.edges)
        elseif x isa Compiler.LocalInferenceProof
            append!(todo, x.edges)
        elseif x isa MethodInstance
            push!(todo, x.def)
        elseif x isa Method
            is_julia_method(x) || return false
        end
    end
    return true
end

# The answer that the compiler gets for such a call, but never that a function of a program is to be run
function may_evaluate(interp::AbstractInterpreter, known::Evaluated, @nospecialize(f), effects::Effects, proof::Union{Nothing,InferenceProof}, arginfo::ArgInfo, sv::AbsIntState)
    how = invoke(Compiler._concrete_eval_eligible, Tuple{AbstractInterpreter,Any,Effects,Union{Nothing,InferenceProof},ArgInfo,AbsIntState}, interp, f, effects, proof, arginfo, sv)
    how === :concrete_eval || return how
    # (what was inferred for the constants of a call does not say which method it belongs to)
    (proof isa CodeInstance || known.ours) && get!(() -> only_julia(proof::InferenceProof), known.reach, proof) && return how
    # in optimised code it is not seen what comes out of it
    sv isa InferenceState ? (known.could = true) : push!(known.lost, sv.mi)
    return :none
end

# This is the only function that is run for the check itself. The code that lowering makes for a method with keywords compares the names in a call with those that the method has, and
# only if the result is known it is seen that no `MethodError` is thrown. It is a method of Julia that reaches no others, its record says what it does, and typecheck.jl finds the same result in its own way
function compares_names(interp::AbstractInterpreter, @nospecialize(f), effects::Effects, proof::Union{Nothing,InferenceProof}, arginfo::ArgInfo, sv::AbsIntState)
    f === Base.diff_names && proof isa CodeInstance && only_julia(proof) || return false
    return invoke(Compiler._concrete_eval_eligible, Tuple{AbstractInterpreter,Any,Effects,Union{Nothing,InferenceProof},ArgInfo,AbsIntState}, interp, f, effects, proof, arginfo, sv) === :concrete_eval
end

# The result of a call with constant arguments, compared with what the compiler can know of it
function known_result(interp::AbstractInterpreter, known::Evaluated, result::MethodCallResult, @nospecialize(f), arginfo::ArgInfo, si::StmtInfo, match::MethodMatch, sv::AbsIntState,
                      invokecall::Union{Nothing,InvokeCall})
    could, semi, ours = known.could, known.semi, known.ours     # of a call that this one belongs to
    known.could, known.semi, known.ours = false, nothing, is_julia_method(match.method)
    r = invoke(Compiler.abstract_call_method_with_const_args, Tuple{AbstractInterpreter,MethodCallResult,Any,ArgInfo,StmtInfo,MethodMatch,AbsIntState,Union{Nothing,InvokeCall}},
        interp, result, f, arginfo, si, match, sv, invokecall)
    rt = widenslotwrapper(ignorelimited(r === nothing ? result.rt : r.rt))
    fine = (!known.could || rt === Union{} || Compiler.is_const_argtype(rt)) && (known.semi === nothing || Compiler.:⊑(rt, widenslotwrapper(ignorelimited(known.semi))))
    fine || push!(known.lost, specialize_method(match))
    known.could, known.semi, known.ours = could, semi, ours
    return r
end

# Inference for the checker: nothing is evaluated, and results are never stored for others. The results of the native interpreter
# are used where there are any, for their types. The kernel and the accounting audit each make an object of their own.
struct KernelInterpreter <: AbstractInterpreter
    world::UInt
    method_table::CachedMethodTable{InternalMethodTable}
    inf_cache::InferenceCache
    codes::IdDict{MethodInstance,CodeInstance}
    inf_params::InferenceParams
    opt_params::OptimizationParams
    native::Union{Nothing,KernelInterpreter}    # the same, but it stands for the compiler, which may run a call or look at its optimised code: see `known`. This one has `nothing` here
    why::RefValue{String}                       # if `infer_ir` gave nothing: why inference can be wrong about the code, or "" if it had no result
    line::RefValue{Int}                         # the line in the source to which `why` refers, or 0. Only for reports
    name::RefValue{String}                      # the variable to which `why` refers, or "". Only for reports
    sources::IdDict{Method,Tuple{Bool,Bool}}    # what `look_at_source` found
    narrowed::Vector{Tuple{Any,Any}}            # what `infer_ir` saw of tests whose result inference takes from an intersection, see `Compiler.abstract_call_builtin` below
    irs::IdDict{FnKey,SimpleVector}             # what `infer_ir` has found: the code or `nothing`, `why`, `line` and `name`. Nobody changes the code
    known::Evaluated                            # for the native interpreter: the calls of which the compiler can know more, in the body or in what was inferred for it
end
function KernelInterpreter(world::UInt, native::Bool=false)
    return KernelInterpreter(world, CachedMethodTable(InternalMethodTable(world)), InferenceCache(), IdDict{MethodInstance,CodeInstance}(), InferenceParams(),
        OptimizationParams(), native ? nothing : KernelInterpreter(world, true), RefValue(""), RefValue(0), RefValue(""), IdDict{Method,Tuple{Bool,Bool}}(), Tuple{Any,Any}[],
        IdDict{FnKey,SimpleVector}(), Evaluated())
end
Compiler.InferenceParams(interp::KernelInterpreter) = interp.inf_params
Compiler.OptimizationParams(interp::KernelInterpreter) = interp.opt_params
Compiler.get_inference_world(interp::KernelInterpreter) = interp.world
Compiler.get_inference_cache(interp::KernelInterpreter) = interp.inf_cache
Compiler.cache_owner(::KernelInterpreter) = :borrowck_core
Compiler.method_table(interp::KernelInterpreter) = interp.method_table
Compiler.may_optimize(::KernelInterpreter) = false
Compiler.may_compress(::KernelInterpreter) = false
Compiler.const_prop_methodinstance_heuristic(::KernelInterpreter, ::Union{InferenceResult,Nothing}, ::MethodInstance,
    ::Compiler.ArgInfo, ::Compiler.AbsIntState) = true
# `concrete_eval_eligible` asks this too. (There is no optimised code here, so only typecheck.jl looks at what the compiler does with it)
Compiler._concrete_eval_eligible(interp::KernelInterpreter, @nospecialize(f), effects::Effects, proof::Union{Nothing,InferenceProof}, arginfo::ArgInfo, sv::AbsIntState) =
    interp.native === nothing ? may_evaluate(interp, interp.known, f, effects, proof, arginfo, sv) : compares_names(interp, f, effects, proof, arginfo, sv) ? :concrete_eval : :none
Compiler.abstract_call_method_with_const_args(interp::KernelInterpreter, result::MethodCallResult, @nospecialize(f), arginfo::ArgInfo, si::StmtInfo, match::MethodMatch, sv::AbsIntState,
    invokecall::Union{Nothing,InvokeCall}=nothing) = known_result(interp, interp.known, result, f, arginfo, si, match, sv, invokecall)
Compiler.code_cache(interp::KernelInterpreter) = BckCodeCache(interp.codes, InternalCodeCache(nothing, WorldRange(interp.world)))
Compiler.code_cache(interp::KernelInterpreter, wr::WorldRange) = BckCodeCache(interp.codes, InternalCodeCache(nothing, wr))

# Is this the body that `infer_ir` is about, or one that is only inferred again for the constants of a call in it? All others get an `infer_ir` of their own, if they matter
function in_body(sv::InferenceState)
    while true
        up = frame_parent(sv)
        up === nothing && return true
        sv.result.overridden_by_const === nothing && return false
        up isa InferenceState || return false
        sv = up
    end
end

# `isa`, `typeassert`, `===` and `new` give a value a smaller type than it had: inference takes the intersection of two types, which is not always right. So this writes down
# which types these were, and the gate and the audit look at them. The types of one object, which have no smaller one, are left out
function narrows!(interp::KernelInterpreter, @nospecialize(from), @nospecialize(to))
    a, b = widenconst(from), widenconst(to)
    (a <: b || a === Union{}) && return nothing
    for t in interp.narrowed
        t[1] === a && t[2] === b && return nothing
    end
    push!(interp.narrowed, (a, b))
    # the elements of a tuple each have a type of their own
    if from isa Compiler.PartialStruct && a <: Tuple
        for i = 1:length(from.fields)
            isvarargtype(from.fields[i]) || narrows!(interp, from.fields[i], Compiler.getfield_tfunc(Compiler.typeinf_lattice(interp), b, Const(i)))
        end
    end
    return nothing
end
function Compiler.abstract_call_builtin(interp::KernelInterpreter, f::Builtin, arginfo::ArgInfo, vtypes::Union{VarTable,Nothing}, sv::AbsIntState)
    ts = arginfo.argtypes
    if sv isa InferenceState && length(ts) >= 3 && !isvarargtype(ts[2]) && !isvarargtype(ts[3]) && in_body(sv)
        if f === isa || f === typeassert
            narrows!(interp, ts[2], instanceof_tfunc(ts[3], true)[1])
        elseif f === (===)
            narrows!(interp, ts[2], ts[3])
        elseif f === Core.ifelse && ts[2] isa Conditional && length(ts) == 4 && !isvarargtype(ts[4])
            narrows!(interp, ts[3], ts[2].thentype)
            narrows!(interp, ts[4], ts[2].elsetype)
        end
    end
    return invoke(Compiler.abstract_call_builtin, Tuple{AbstractInterpreter,Builtin,ArgInfo,Union{VarTable,Nothing},AbsIntState}, interp, f, arginfo, vtypes, sv)
end
function Compiler.abstract_eval_new(interp::KernelInterpreter, e::Expr, sstate::StatementState, sv::AbsIntState)
    if sv isa InferenceState && in_body(sv)
        t = instanceof_tfunc(abstract_eval_value(interp, e.args[1], sstate, sv), true)[1]
        u = unwrap_unionall(t)
        n = u isa DataType && !Base.isabstracttype(u) ? Compiler.datatype_fieldcount(u) : nothing
        for i = 1:(n === nothing ? 0 : min(n, length(e.args) - 1))
            narrows!(interp, abstract_eval_value(interp, e.args[i+1], sstate, sv), fieldtype(t, i))
        end
    end
    return invoke(Compiler.abstract_eval_new, Tuple{AbstractInterpreter,Expr,StatementState,AbsIntState}, interp, e, sstate, sv)
end

##########################################
# Where inference is not to be believed  #
##########################################

# The source of a method that lowering makes: a jump, a `return` and the start of a handler are statements, and never the operand of one or an assigned value. A macro can put such an object
# anywhere as a literal. The compiler then takes it for something else than what it looks like after inference. `Argument(3)` would even be a variable that may have no value yet
function lowered(src::CodeInfo)
    n = length(src.code)
    for i = 1:n
        stmt = src.code[i]
        if stmt isa ReturnNode
            Core.isdefined(stmt, :val) && lowered_operand(src, i, stmt.val) || return false
        elseif stmt isa GotoIfNot
            1 <= stmt.dest <= n && lowered_operand(src, i, stmt.cond) || return false
        elseif stmt isa GotoNode
            1 <= stmt.label <= n || return false
        elseif stmt isa EnterNode
            0 <= stmt.catch_dest <= n && (!Core.isdefined(stmt, :scope) || lowered_operand(src, i, stmt.scope)) || return false
        elseif stmt isa NewvarNode
            1 <= stmt.slot.id <= length(src.slotnames) || return false
        elseif isexpr(stmt, :(=))
            length(stmt.args) == 2 && (stmt.args[1] isa GlobalRef || stmt.args[1] isa SlotNumber && lowered_operand(src, i, stmt.args[1])) || return false
            isexpr(stmt.args[2], :(=)) && return false
            lowered_operand(src, i, stmt.args[2]) || return false
        else
            lowered_operand(src, i, stmt) || return false
        end
    end
    return true
end
function lowered_operand(src::CodeInfo, i::Int, @nospecialize(x))
    x isa SSAValue && return 1 <= x.id < i
    x isa SlotNumber && return 1 <= x.id <= length(src.slotnames)
    x isa Union{Argument,GotoNode,GotoIfNot,ReturnNode,EnterNode,PhiNode,PhiCNode,PiNode,UpsilonNode,NewvarNode,CodeInfo,IRCode} && return false
    x isa Expr || return true
    for y in x.args
        lowered_operand(src, i, y) || return false
    end
    return true
end

function names_parameter(@nospecialize(x))
    x isa Expr || return x isa ReturnNode && Core.isdefined(x, :val) && names_parameter(x.val) || x isa GotoIfNot && names_parameter(x.cond)
    x.head === :static_parameter && return true
    for y in x.args
        names_parameter(y) && return true
    end
    return false
end

# Is this source as lowering makes it, and does it use a type parameter?
function look_at_source(interp::KernelInterpreter, m::Method)
    return get!(interp.sources, m) do
        Base.isdefined(m, :source) && m.source isa Union{String,CodeInfo} || return (true, false)
        src = _uncompressed_ir(m)
        named = false
        for stmt in src.code
            named |= names_parameter(stmt)
        end
        return (lowered(src), named)
    end
end

# Does inference know for each type parameter whether it is defined, and what it is? For `x::Tuple{Type{T}}` it takes `T` for defined, but `(Int,)` is a `Tuple{DataType}`, which has no `T`
function parameters_known(mi::MethodInstance)
    if isdispatchtuple(mi.specTypes)
        # Here it is known if there is one
        states = Compiler.sptypes_from_meth_instance(mi)
        for i = 1:length(mi.sparam_vals)
            x = mi.sparam_vals[i]
            (x isa SimpleVector || Base.has_free_typevars(x)) && !states[i].undef && return false
        end
    end
    for t in (unwrap_unionall((mi.def::Method).sig)::DataType).parameters
        t = isvarargtype(t) && Base.isdefined(t, :T) ? t.T : t
        hides_type_argument(t) && return false
    end
    return true
end
# `x::Type{T}` itself is fine: there the type is the argument. So is `x::Type{<:Vector{T}}`
function hides_type_argument(@nospecialize(t))
    t isa Union && return hides_type_argument(t.a) || hides_type_argument(t.b)
    u = unwrap_unionall(t)
    return hides_type(Base.isType(u) ? type_parameter(u) : t)
end
# Is there a `Type{...}` in this type with a type parameter of the method? `bound` are those that belong to a `where` in the type itself
function hides_type(@nospecialize(t), depth::Int=0, bound::Vector{Any}=Any[])
    depth <= 20 || return true
    t isa TypeVar && return hides_type(t.lb, depth + 1, bound) || hides_type(t.ub, depth + 1, bound)
    # (a bound is looked at where the variable stands, by this function or by `names_other`)
    t isa UnionAll && return hides_type(t.body, depth + 1, push!(copy(bound), t.var))
    t isa Union && return hides_type(t.a, depth + 1, bound) || hides_type(t.b, depth + 1, bound)
    t isa TypeofVararg && return Base.isdefined(t, :T) && hides_type(t.T, depth + 1, bound)
    # (`Type{T}` is no `DataType`)
    Base.isType(t) && names_other(t, bound) && return true
    t isa DataType || return false
    for p in t.parameters
        hides_type(p, depth + 1, bound) && return true
    end
    return false
end
function names_other(@nospecialize(t), bound::Vector{Any})
    for v in find_free_typevars(t)
        known = false
        for w in bound
            known |= v === w
        end
        known || return true
    end
    return false
end

#############################
# The code of the checker   #
#############################

# Shapes of code that the compiler is known to get wrong. Nothing here tries to find out if it does so in the case at hand: other mistakes of the same kind are likely, so the whole shape is
# refused, wherever it stands, also in code of Julia that a program only reaches. `nothing` or a text. The audit has its own version, `account_shape`.
#
# 1. A `try`. Inference, the optimiser and the code generator all have wrong ideas of what can be thrown, of what a variable is then, and of the code that follows. (`tries` is the answer of
#    `first_try` for the source, as a `try` that inference takes for dead is gone in `ir`.)
# 2. A variable without a value on some way: the code generator gives it any value, or none, where one is read or copied.
# 3. A variable that is a `Bool` or something else. The optimiser replaces a test like `v isa T` by a variable of its own, and loses a value of it if the result of the test gets into `v` again.
#    (`true` and `false` as they are written in the source are no result of a test.) It takes tuples and other objects apart before that, and puts the code of the methods that a call can reach in
#    its place. So the same holds for each field that is a `Bool` in some of the values and something else in others, for what is put in such a field, and for the result of a call.
# 4. A `DataType`, `UnionAll` or `Union` of which it is not known which one it is, as an argument of a method: `T` in `f(::T, ::T) where T` is another one for the types `Int` and `Real`
#    than inference says. Builtin functions such as `===` have no such `T`, nor has a method without type parameters. (The gate looks up the same calls, and these lookups are evidence.)
# 5. An intrinsic function for a `Float16` or `BFloat16`, for which there is code in the runtime that gives other bits than the native one.
const SHAPE_TRY   = "a `try`, and the compiler can be wrong about what happens after an exception"
const SHAPE_UNSET = "a variable that has no value on some way to where it is used"
const SHAPE_BOOL  = "a variable or result that is a `Bool` or something else, and the compiler can mix up its values"
const SHAPE_KIND  = "a call with a type of which it is not known which one it is"
const SHAPE_HALF  = "arithmetic with a number of 16 bits, whose result depends on how it is compiled"

# `nothing`, or the shape and the statement that has it. The statement is only for reports, and 0 for a `try`
function wrong_shape(interp::KernelInterpreter, tries::Bool, ir::IRCode)
    tries && return SHAPE_TRY, 0
    results = Int[]                 # all `return`
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        if stmt isa PhiNode
            length(stmt.values) == length(stmt.edges) == number_of_ways(ir, i) || return SHAPE_UNSET, i
            for k = 1:length(stmt.values)
                isassigned(stmt.values, k) || return SHAPE_UNSET, i
                mixes_bool(argextype(stmt.values[k], ir), ir.stmts[i][:type], stmt.values[k]) && return SHAPE_BOOL, i
            end
        elseif stmt isa ReturnNode && Core.isdefined(stmt, :val)
            push!(results, i)
        elseif isexpr(stmt, :throw_undef_if_not) || isexpr(stmt, :isdefined) && !isexpr(stmt.args[1], :static_parameter)
            return SHAPE_UNSET, i
        elseif isexpr(stmt, :new)
            T = widenconst(ir.stmts[i][:type])
            for k = 2:length(stmt.args)
                mixes_bool(argextype(stmt.args[k], ir), part_of(T, k - 1, false), stmt.args[k]) && return SHAPE_BOOL, i
            end
        elseif isexpr(stmt, :splatnew)
            T, t = widenconst(ir.stmts[i][:type]), widenconst(argextype(stmt.args[2], ir))
            (T isa DataType && T.name === Tuple.name) || mixes_bool(t, T isa DataType && isconcretetype(T) ? Tuple{fieldtypes(T)...} : Any) && return SHAPE_BOOL, i
        elseif isexpr(stmt, :call)
            f = singleton_type(argextype(stmt.args[1], ir))
            if f === setfield! && length(stmt.args) >= 4
                T, name = widenconst(argextype(stmt.args[2], ir)), argextype(stmt.args[3], ir)
                k = T isa DataType && isconcretetype(T) && name isa Const ? field_number(T, name.val) : 0
                mixes_bool(argextype(stmt.args[4], ir), k == 0 ? Any : fieldtype(T, k), stmt.args[4]) && return SHAPE_BOOL, i
            elseif f === Core.ifelse && length(stmt.args) == 4
                for k = 3:4
                    mixes_bool(argextype(stmt.args[k], ir), ir.stmts[i][:type], stmt.args[k]) && return SHAPE_BOOL, i
                end
            elseif !(f isa Union{Builtin,IntrinsicFunction}) || f === Core._apply_iterate
                has_mixed_bool(ir.stmts[i][:type]) && !is_one_call(interp, ir, stmt) && return SHAPE_BOOL, i
            end
            if f isa IntrinsicFunction
                is_half(ir.stmts[i][:type]) && return SHAPE_HALF, i
                for x in stmt.args
                    is_half(argextype(x, ir)) && return SHAPE_HALF, i
                end
            elseif !(f isa Builtin) || f === Core._apply_iterate
                passes_kind(ir, stmt) && !no_parameters(interp, ir, stmt) && return SHAPE_KIND, i
            end
        end
    end
    T = Union{}
    for i in results
        T = Union{T,widenconst(argextype((ir.stmts[i][:stmt]::ReturnNode).val, ir))}
    end
    for i in results
        x = (ir.stmts[i][:stmt]::ReturnNode).val
        mixes_bool(argextype(x, ir), T, x) && return SHAPE_BOOL, i
    end
    return nothing
end
# A value `x` of the type `from` becomes one of the values of the type `to`. Is a part of it a `Bool`, and the same part of the others something else?
function mixes_bool(@nospecialize(from), @nospecialize(to), @nospecialize(x)=SSAValue(0))
    from, to = widenconst(from), widenconst(to)
    from === Bool && return !(to === Bool || to === Union{}) && is_computed(x)
    from === to && return false         # it was mixed before, where this value came from
    from isa Union && return mixes_bool(from.a, to) || mixes_bool(from.b, to)
    from isa DataType && has_known_parts(from) || return false
    for i = 1:fieldcount(from)
        # (a field that can change is not followed by the optimiser if the object is one of several. For an object with an identity, only the fields of other known types
        # are compared, as all that is thrown is stored somewhere in a field of an abstract type)
        ismutabletype(from) && !isconst(from, i) && continue
        mixes_bool(fieldtype(from, i), part_of(to, i, ismutabletype(from))) && return true
    end
    return false
end
has_known_parts(T::DataType) = isconcretetype(T) && isstructtype(T) && !(T <: GenericMemory) && T !== String && T !== Symbol
# The types that the part `i` of a value of this type can have
function part_of(@nospecialize(t), i::Int, known::Bool)
    t isa Union && return Union{part_of(t.a, i, known),part_of(t.b, i, known)}
    t isa DataType && (isconcretetype(t) || t <: Tuple && !Base.isvatuple(t)) || return known ? Union{} : Any
    return isstructtype(t) && i <= fieldcount(t) ? fieldtype(t, i) : Union{}
end
# The same for the result of a call, which can come from several methods
function has_mixed_bool(@nospecialize(t), whole=t)
    t = widenconst(t)
    t isa Union && return has_mixed_bool(t.a, whole) || has_mixed_bool(t.b, whole)
    mixes_bool(t, whole) && return true
    if t isa DataType && t.name === Tuple.name
        for p in t.parameters
            p isa Type && has_mixed_bool(p) && return true
        end
    end
    return false
end

# (Inference puts what it takes for dead into a `Const`)
function first_try(src::CodeInfo)
    for i = 1:length(src.code)
        stmt = src.code[i]
        (stmt isa Const ? stmt.val : stmt) isa EnterNode && return i
    end
    return 0
end
# Can an argument be a type of which only the kind is known? The elements of `x...` are arguments too. They are known for a tuple, an array and a `Memory`
function passes_kind(ir::IRCode, call::Expr)
    splat = singleton_type(argextype(call.args[1], ir)) === Core._apply_iterate
    for i = 1:length(call.args)
        t = argextype(call.args[i], ir)
        is_unknown_kind(t) && return true
        T = widenconst(t)
        splat && i > 3 && !(T <: Tuple) || continue
        T <: Union{Array,Memory} && T isa DataType || return true
        is_unknown_kind(eltype(T)) && return true
    end
    return false
end
# Does this call reach one method, with one type for each argument? Then the optimiser puts only one code in its place, and the `return` in it are looked at there
function is_one_call(interp::KernelInterpreter, ir::IRCode, call::Expr)
    ops = call_operands(ir, call, true)
    ops === nothing && return false
    ts = Any[widenconst(o.type) for o in ops]
    for t in ts
        t isa Union && return false
    end
    r = findall(Tuple{ts...}, interp.method_table; limit=2)
    return r isa MethodLookupResult && length(r.matches) == 1
end
# Is it known which methods this call can reach, and has none of them a type parameter?
function no_parameters(interp::KernelInterpreter, ir::IRCode, call::Expr)
    ops = call_operands(ir, call, true)
    # (for `f(x...)` with elements that are not known: each method that `f` has)
    sig = ops !== nothing ? Tuple{Any[widenconst(o.type) for o in ops]...} :
        length(call.args) >= 3 ? Tuple{widenconst(argextype(call.args[3], ir)),Vararg{Any}} : return false
    r = findall(sig, interp.method_table; limit=4)
    r isa MethodLookupResult && !isempty(r.matches) || return false
    for m in r.matches
        (m::MethodMatch).method.sig isa DataType || return false
    end
    return true
end
# For reports: where a variable without a value is used. That is where the test of it is, if the statement `i` only joins several ways. If the code has such tests for
# more than one variable, then it is not sure which one this is
function where_unset(ir::IRCode, i::Int)
    at = 0
    for k = 1:length(ir.stmts)
        stmt = ir.stmts[k][:stmt]
        isexpr(stmt, :throw_undef_if_not) || continue
        at == 0 || (ir.stmts[at][:stmt]::Expr).args[1] === stmt.args[1] || return i
        at == 0 && (at = k)
    end
    return at == 0 ? i : at
end
function unset_name(ir::IRCode, i::Int)
    stmt = ir.stmts[where_unset(ir, i)][:stmt]
    name = isexpr(stmt, :throw_undef_if_not) ? stmt.args[1] : nothing
    return name isa Symbol ? str(name) : ""
end
is_computed(@nospecialize(x)) = x isa SSAValue || x isa Argument
is_half(@nospecialize(t)) = (t = widenconst(t); t === Float16 || t === Core.BFloat16)
function number_of_ways(ir::IRCode, i::Int)
    return length(ir.cfg.blocks[Compiler.block_for_inst(ir, i)].preds)
end
function is_unknown_kind(@nospecialize(t))
    t isa Const && return false
    t isa TypeofVararg && return is_unknown_kind(Base.unwrapva(t))
    if t isa Compiler.PartialStruct
        for f in t.fields
            is_unknown_kind(f) && return true
        end
        return false
    end
    t = widenconst(t)
    t isa UnionAll && return is_unknown_kind(unwrap_unionall(t))
    t isa Union && return is_unknown_kind(t.a) || is_unknown_kind(t.b)
    (t === DataType || t === UnionAll || t === Union) && return true
    t isa DataType && t.name === Tuple.name || return false
    for p in t.parameters
        is_unknown_kind(p isa TypeVar ? p.ub : p) && return true
    end
    return false
end

# The code of `key`: after inference and conversion to SSA form, with every call that the source has and that can be reached.
# Two interpreters give the same statements with the same numbers. `nothing` if inference gave no result, if it threw an error, which it
# does for some code that lowering never makes, or if it can be wrong about this code. `interp.why[]` has the reason of the last one.
function infer_ir(interp::KernelInterpreter, key::FnKey)
    known = get(interp.irs, key, nothing)
    if known === nothing
        ir = infer_new_ir(interp, key)
        interp.irs[key] = Core.svec(ir, interp.why[], interp.line[], interp.name[])
        return ir
    end
    interp.why[], interp.line[], interp.name[] = known[2]::String, known[3]::Int, known[4]::String
    return known[1]::Union{Nothing,IRCode}
end
function infer_new_ir(interp::KernelInterpreter, key::FnKey)
    interp.why[] = ""
    interp.line[] = 0
    interp.name[] = ""
    try
        fine, named = look_at_source(interp, key.mi.def::Method)
        fine || (interp.why[] = NOT_READABLE_SOURCE; return nothing)
        named && !parameters_known(key.mi) && (interp.why[] = "inference can be wrong about which type parameters are defined"; return nothing)
        ir = infer_ir_or_throw(interp, key)
        ir === nothing && return nothing
        for (a, b) in interp.narrowed
            meets(a, b, typeintersect(a, b)) || (interp.why[] = "a test gives a value a smaller type, and it is not sure that inference has the right one"; return nothing)
        end
        return ir
    catch e
        e isa InterruptException && rethrow()
        return nothing
    end
end

function infer_ir_or_throw(interp::KernelInterpreter, key::FnKey)
    # The compiler also infers the method without the constants, and keeps that result if the one with them does not fit to it
    forget!(interp)
    general = key.consts === () ? nothing : infer_frame(interp, FnKey(key.mi))
    general === nothing && key.consts !== () && return nothing
    frame = infer_frame(interp, key)
    frame === nothing && return nothing
    general === nothing || Compiler.:⊑(widenslotwrapper(frame.bestguess), widenslotwrapper(general.bestguess)) || return nothing
    native = interp.native::KernelInterpreter
    forget!(native)
    other = infer_frame(native, key)
    other === nothing && return nothing
    interp.why[] = "the compiler can run a function while it compiles, and then knows more than the check"
    isempty(native.known.lost) || return nothing
    interp.why[] = ""
    try_at = first_try(frame.src)       # the passes change this source
    try_line = try_at == 0 ? 0 : line_near(key.mi.def::Method, frame.src.debuginfo, try_at)
    opt = OptimizationState(frame, interp)
    ir = run_passes_ipo_safe(opt.src, opt, "CC: SLOT2REG")
    # `compact!` would drop calls that inference calls removable
    flags = ir.stmts.flag
    for i = 1:length(flags)
        flags[i] &= ~IR_FLAGS_REMOVABLE
    end
    ir = compact!(ir)
    why = wrong_shape(interp, try_at != 0, ir)
    if why !== nothing
        interp.why[] = why[1]
        interp.line[] = why[2] == 0 ? try_line : line_near(key.mi.def::Method, ir.debuginfo, why[1] === SHAPE_UNSET ? where_unset(ir, why[2]) : why[2])
        why[1] === SHAPE_UNSET && (interp.name[] = unset_name(ir, why[2]))
        return nothing
    end
    return ir
end

# What was inferred for the constants of a call is only looked at when it is inferred, and would else be found again
function forget!(interp::KernelInterpreter)
    empty!(interp.inf_cache.results)
    empty!(interp.inf_cache.index)
    empty!(interp.narrowed)
    forget!(interp.known)
    return nothing
end

function infer_frame(interp::KernelInterpreter, key::FnKey)
    mi = key.mi
    if key.consts === ()
        return typeinf_frame(interp, mi, false)
    else
        base = InferenceResult(mi)
        argtypes = copy(base.argtypes)
        overridden = falses(length(argtypes))
        for i = 1:nfields(key.consts)
            c = Core.getfield(key.consts, i)::Tuple{Int,Symbol}
            c[1] <= length(argtypes) || return nothing
            argtypes[c[1]] = Const(c[2])
            overridden[c[1]] = true
        end
        frame = InferenceState(InferenceResult(mi, argtypes, overridden), :no, interp)
        frame === nothing && return nothing
        typeinf(interp, frame)
        return Compiler.is_inferred(frame) ? frame : nothing
    end
end

##############
# Signatures #
##############

# What `@own` and `@borrowck` leave in the source of a method
struct OwnMeta
    names::Vector{Symbol}   # `:ret`, or the name of an argument
    modes::Vector{Symbol}   # `:borrow`, `:mut`, `:move`, `Symbol("into x")`; for `:ret` also `:fresh`, `:static`, or a name
    trusted::Union{Nothing,Symbol}  # the reason, for `@own trusted=reason`
    slots::Vector{Symbol}   # the names of the arguments of the method, by position
end

function own_meta(m::Method)
    Base.isdefined(m, :source) && m.source !== nothing || return nothing
    src = _uncompressed_ir(m)
    for stmt in src.code
        isexpr(stmt, :meta) || continue
        args = stmt.args
        (length(args) >= 1 && args[1] === :own) || continue
        names, modes, trusted = Symbol[], Symbol[], nothing
        slots = Symbol[src.slotnames[i] for i = 1:Int(m.nargs)]
        named = false       # is there an argument that is called `trusted`? Then this is about the argument
        for s in slots
            named |= s === :trusted
        end
        for k = 2:2:(length(args) - 1)
            name, mode = args[k], args[k+1]
            name isa QuoteNode && (name = name.value)
            mode isa QuoteNode && (mode = mode.value)
            if name === :trusted && !named
                trusted = mode::Symbol
            else
                push!(names, name::Symbol)
                push!(modes, mode::Symbol)
            end
        end
        return OwnMeta(names, modes, trusted, slots)
    end
    return nothing
end

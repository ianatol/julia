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
    AbstractEvalBasicStatementResult, AbsIntState, ArgInfo, Conditional, Effects, Future, RTEffects, StatementState, VarTable,
    abstract_eval_value, TryCatchFrame, block_for_inst, frame_parent, gethandler, ignorelimited, instanceof_tfunc, widenslotwrapper,
    InferenceProof, IRInterpretationState, InvokeCall, MethodCallResult, StmtInfo,
    argextype, compact!, find_free_typevars, method_table, run_passes_ipo_safe, singleton_type, specialize_method,
    typeinf, typeinf_frame, typeintersect, uniontypes, widenconst, _uncompressed_ir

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

struct Refusal
    idx::Int32          # the statement; 0 for the whole body
    phrase::Symbol      # one of `PHRASES`
    text::String
    sig::Any            # the signature that would need a row, or `nothing`
end

function phrase_text(phrase::Symbol)
    for i = 1:length(PHRASES)
        p = PHRASES[i]
        p.first === phrase && return p.second
    end
    return nothing
end

# The only way to make a refusal. A phrase that is not listed becomes `:internal`, which is still a refusal
function refusal(idx::Int, phrase::Symbol, detail::String="", @nospecialize(sig)=nothing)
    text = phrase_text(phrase)
    text === nothing && return Refusal(Int32(idx), :internal, str(phrase_text(:internal), ": unknown phrase ", phrase, ": ", detail), sig)
    return Refusal(Int32(idx), phrase, isempty(detail) ? text : str(text, ": ", detail), sig)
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

cfn_name(key::FnKey, number::Int) = str(Base.join(Base.split(str(key.mi.specTypes)), "_"), "#", number)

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
    t === Type && return !any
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
    native::Union{Nothing,KernelInterpreter}    # the same, but with the idea that the compiler has of exceptions. This one has `nothing` here
    tried::Vector{InferenceResult}              # what `infer_ir` inferred for the constants of a call, with a statement in a `try`
    states::IdDict{InferenceResult,Vector{Any}} # for each statement in a `try` that `infer_ir` saw: what is known of the variables before it
    why::RefValue{String}                       # if `infer_ir` gave nothing: why inference can be wrong about the code, or "" if it had no result
    sources::IdDict{Method,Tuple{Bool,Bool}}    # what `look_at_source` found
    narrowed::Vector{Tuple{Any,Any}}            # what `infer_ir` saw of tests whose result inference takes from an intersection, see `Compiler.abstract_call_builtin` below
    known::Evaluated                            # for the native interpreter: the calls of which the compiler can know more, in the body or in what was inferred for it
end
function KernelInterpreter(world::UInt, native::Bool=false)
    return KernelInterpreter(world, CachedMethodTable(InternalMethodTable(world)), InferenceCache(), IdDict{MethodInstance,CodeInstance}(), InferenceParams(),
        OptimizationParams(), native ? nothing : KernelInterpreter(world, true), InferenceResult[], IdDict{InferenceResult,Vector{Any}}(), RefValue(""), IdDict{Method,Tuple{Bool,Bool}}(), Tuple{Any,Any}[], Evaluated())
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
    interp.native === nothing ? may_evaluate(interp, interp.known, f, effects, proof, arginfo, sv) : :none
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

# Any statement in a `try` can throw anything. The compiler has another idea: it leaves out what it does not model (a stack overflow, an interrupt, no memory), and does not look at
# a handler, or at a branch in it, if nothing that it knows of leads there. `same_with_exceptions` says if this makes a difference
function Compiler.abstract_eval_basic_statement(interp::KernelInterpreter, @nospecialize(stmt), sstate::StatementState, sv::InferenceState,
                                                result::Union{Nothing,Future{RTEffects}})
    r = invoke(Compiler.abstract_eval_basic_statement, Tuple{AbstractInterpreter,Any,StatementState,InferenceState,Union{Nothing,Future{RTEffects}}},
        interp, stmt, sstate, sv, result)
    r isa Future && return r
    gethandler(sv) === nothing && return r
    sv.result.overridden_by_const === nothing || contains_result(interp.tried, sv.result) || push!(interp.tried, sv.result)
    interp.native === nothing && return r
    sstate.vtypes === nothing || (get!(() -> Any[nothing for _ in sv.src.code], interp.states, sv.result)[sv.currpc] = copy(sstate.vtypes))
    return AbstractEvalBasicStatementResult(r.rt, Any, Effects(), r.changes, r.refinements, r.currsaw_latestworld)
end

# Is the same method for the same arguments there already?
function contains_result(rs::Vector{InferenceResult}, r::InferenceResult)
    for x in rs
        x.linfo === r.linfo && length(x.argtypes) == length(r.argtypes) || continue
        same = true
        for i = 1:length(x.argtypes)
            same &= same_type(x.argtypes[i], r.argtypes[i])
        end
        same && return true
    end
    return false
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

#################
# Intersections #
#################

# `typeintersect(a, b)` can be too small: it takes two type variables for one if they stand in a `Union`. So its results are not believed. Is each value of `a` that is in `b` also in `r`?
# This only relies on subtyping, and says no if it does not know
function meets(@nospecialize(a), @nospecialize(b), @nospecialize(r))
    (a <: r || b <: r) && return true
    for t in pieces(a), u in pieces(b)
        t <: r || u <: r || disjoint(t, u) || tuples_meet(t, u, r) || return false
    end
    return true
end

function pieces(@nospecialize(t))
    u = unwrap_unionall(t)
    return u isa Union ? Any[Base.rewrap_unionall(x, t) for x in uniontypes(u)] : Any[t]
end

# The elements of two tuple types for the values that can be in both, each with its own type variables. `nothing` if they are no tuples, or if the number of elements is not known
function elements(@nospecialize(a), @nospecialize(b))
    n = max(fixed_length(a), fixed_length(b))
    n >= 0 || return nothing
    return elements(a, n), elements(b, n)
end
function fixed_length(@nospecialize(t))     # -1 if there is none, -2 if it is no tuple
    u = unwrap_unionall(t)
    u isa DataType && u.name === Tuple.name || return typemin(Int)
    return Base.isvatuple(u) ? -1 : length(u.parameters)
end
# `nothing` if there cannot be `n` elements
function elements(@nospecialize(t), n::Int)
    u = unwrap_unionall(t)::DataType
    ps, out = u.parameters, Any[]
    m = length(ps)
    va = Base.isvatuple(u)
    (va ? n >= m - 1 : n == m) || return nothing
    for i = 1:n
        p = va && i >= m ? (Base.isdefined(ps[m], :T) ? ps[m].T : Any) : ps[i]
        push!(out, Base.rewrap_unionall(p, t))
    end
    return out
end

function tuples_meet(@nospecialize(a), @nospecialize(b), @nospecialize(r))
    min(fixed_length(a), fixed_length(b)) >= -1 || return false
    both = elements(a, b)
    both === nothing && return false
    xs, ys = both
    (xs === nothing || ys === nothing) && return true
    a1, b1 = with_types(a, ys), with_types(b, xs)
    (a1 === a && b1 === b) || return meets(a1, b1, r)
    zs = Any[]
    for i = 1:length(xs)
        z = Union{}
        for t in pieces(xs[i]), u in pieces(ys[i])
            disjoint(t, u) || (z = Union{z, u <: t ? u : t})
        end
        z === Union{} && return true
        push!(zs, z)
    end
    return Tuple{zs...} <: r
end

# If the element of a tuple is the type `X`, and it is declared as `Type{T}`, then `T` is `X`. `others` are the elements of the other tuple type
function with_types(@nospecialize(t), others::Vector{Any})
    t isa UnionAll || return t
    ps = (unwrap_unionall(t)::DataType).parameters
    for i = 1:min(length(ps), length(others))
        only_type(others[i]) && Base.isTypeEq(ps[i]) && type_parameter(ps[i]) === t.var || continue
        X = type_parameter(others[i])
        Base.has_free_typevars(t.var.ub) || Base.has_free_typevars(t.var.lb) || !(t.var.lb <: X <: t.var.ub) || return t{X}
    end
    return t
end
# A type `Core.TypeEgal{X}`, of which `X` is the only value
only_type(@nospecialize(t)) = Base.isTypeEgal(t) && !Base.has_free_typevars(t)

# Is there surely no value that is in both types?
function disjoint(@nospecialize(a), @nospecialize(b))
    (a === Union{} || b === Union{}) && return true
    if min(fixed_length(a), fixed_length(b)) >= -1
        both = elements(a, b)
        both === nothing && return false
        xs, ys = both
        (xs === nothing || ys === nothing) && return true
        for i = 1:length(xs)
            none = true
            for t in pieces(xs[i]), u in pieces(ys[i])
                none &= disjoint(t, u)
            end
            none && return true
        end
        return false
    end
    only_type(a) && return !(type_parameter(a) isa b)
    only_type(b) && return !(type_parameter(b) isa a)
    is_no_type(b) && a <: Type && return true
    is_no_type(a) && b <: Type && return true
    one_type(a) && return !(a <: b)
    one_type(b) && return !(b <: a)
    x, y = unwrap_unionall(a), unwrap_unionall(b)
    x isa DataType && y isa DataType || return false
    # each value has one type with this name, with the same parameters, if it is not a tuple or itself a type
    x.name === y.name && return a isa DataType && b isa DataType && !(a <: Type) && !(b <: Type) && a != b
    return !has_supertype(x, y.name) && !has_supertype(y, x.name)
end
# Is a type (`Int`, `Vector`, ...) surely no value of this one? All types are values of `Any`, of `Type`, and of one of the kinds of types
function is_no_type(@nospecialize(t))
    u = unwrap_unionall(t)
    return u isa DataType && u !== Any && !(t <: Type) && !Base.iskindtype(u)
end
# Do all values of this type have the type itself as their type, and is a subtype of another one the only way to be in it?
one_type(@nospecialize(t)) = isconcretetype(t) && !(t <: Tuple) && !(t <: Type)
function has_supertype(t::DataType, name::Core.TypeName)
    name === Any.name && return true
    while t !== Any
        t.name === name && return true
        t = supertype(t)
        t isa DataType || return true
    end
    return false
end

#############################
# The code of the checker   #
#############################

# The code of `key`: after inference and conversion to SSA form, with every call that the source has and that can be reached.
# Two interpreters give the same statements with the same numbers. `nothing` if inference gave no result, if it threw an error, which it
# does for some code that lowering never makes, or if it can be wrong about this code. `interp.why[]` has the reason of the last one.
function infer_ir(interp::KernelInterpreter, key::FnKey)
    interp.why[] = ""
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
    interp.why[] = "what is done after an exception can depend on one that the compiler does not expect"
    native = interp.native::KernelInterpreter
    forget!(native)
    other = infer_frame(native, key)
    other === nothing && return nothing
    # (without a `try` there is nothing to compare, and some objects are made again each time)
    has_try(frame) && !(same_with_exceptions(frame, other) && same_in_try(interp, frame)) && return nothing
    # The compiler may use the code that it infers for the constants of a call instead of that for all values. So the same has to hold for it
    done = 0
    while done < length(native.tried)
        done += 1
        done <= MAX_TRIED || return nothing
        x = native.tried[done]
        a, b = infer_again(interp, x), infer_again(native, x)
        a !== nothing && b !== nothing && same_with_exceptions(a, b) && same_in_try(interp, a) || return nothing
    end
    interp.why[] = "the compiler can run a function while it compiles, and then knows more than the check"
    isempty(native.known.lost) || return nothing
    interp.why[] = ""
    opt = OptimizationState(frame, interp)
    ir = run_passes_ipo_safe(opt.src, opt, "CC: SLOT2REG")
    # `compact!` would drop calls that inference calls removable
    flags = ir.stmts.flag
    for i = 1:length(flags)
        flags[i] &= ~IR_FLAGS_REMOVABLE
    end
    return compact!(ir)
end

const MAX_TRIED = 200

function has_try(frame::InferenceState)
    for stmt in frame.src.code
        stmt = stmt isa Const ? stmt.val : stmt     # (one that is never reached)
        stmt isa EnterNode && stmt.catch_dest != 0 && return true
    end
    return false
end

# What was inferred for the constants of a call is only looked at when it is inferred, and would else be found again
function forget!(interp::KernelInterpreter)
    empty!(interp.inf_cache.results)
    empty!(interp.inf_cache.index)
    empty!(interp.narrowed)
    empty!(interp.tried)
    empty!(interp.states)
    forget!(interp.known)
    return nothing
end

function infer_again(interp::KernelInterpreter, x::InferenceResult)
    frame = InferenceState(InferenceResult(x.linfo, copy(x.argtypes), copy(x.overridden_by_const::BitVector)), :no, interp)
    frame === nothing && return nothing
    typeinf(interp, frame)
    return Compiler.is_inferred(frame) ? frame : nothing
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

# The same element of the lattice
same_type(@nospecialize(a), @nospecialize(b)) = a === b || Compiler.:⊑(a, b) && Compiler.:⊑(b, a)

# Does the compiler know the same about a body as `frame`, in which each statement of a `try` can throw anything? If not, its code can go on with a wrong value after an exception that it
# did not expect. A number matters as much as a type: the compiler puts it into some uses of a variable, and others have the value that the variable has. So does a handler that it leaves
# out: what it does is then not done, and the exception goes on. The exception itself can have another type, if it is only tested to choose a branch
function same_with_exceptions(frame::InferenceState, native::InferenceState)
    code = frame.src.code
    length(native.src.code) == length(code) || return false
    same_type(widenslotwrapper(frame.bestguess), widenslotwrapper(native.bestguess)) || return false
    values, slots = BitSet(), BitSet()              # those that hold the exception, if its type is another one
    held(@nospecialize x) = x isa SSAValue ? x.id in values : x isa SlotNumber && x.id in slots
    more = true
    while more
        more = false
        for i = 1:length(code)
            i in native.unreachable && continue
            stmt = code[i]
            lhs = isexpr(stmt, :(=)) ? stmt.args[1] : nothing
            lhs === nothing || (stmt = stmt.args[2])
            held(stmt) || isexpr(stmt, :the_exception) && !same_type(frame.src.ssavaluetypes[i], native.src.ssavaluetypes[i]) || continue
            i in values || (more = true)
            push!(values, i)
            lhs isa SlotNumber && !(lhs.id in slots) && (more = true; push!(slots, lhs.id))
        end
    end
    for i = 1:length(code)
        stmt = code[i]
        if stmt isa EnterNode && stmt.catch_dest != 0 && !(i in frame.unreachable)
            (stmt.catch_dest in frame.unreachable || !(i in native.unreachable) && stmt.catch_dest in native.unreachable) && return false
        end
        i in native.unreachable && continue
        i in frame.unreachable && return false
        i in values && continue
        isexpr(stmt, :(=)) && (stmt = stmt.args[2])
        tests = false
        if stmt isa ReturnNode
            isdefined(stmt, :val) && held(stmt.val) && return false
        elseif stmt isa Expr
            for k = 1:length(stmt.args)
                held(stmt.args[k]) || continue
                f = k == 2 && stmt.head === :call ? stmt.args[1] : nothing
                f = f isa SSAValue ? singleton_type(frame.src.ssavaluetypes[f.id]) : f isa GlobalRef ? singleton_type(argextype(f, frame.src, frame.sptypes)) : f
                f === isa || f === throw || f === rethrow || return false
                tests |= f === isa
            end
        end
        same_type(frame.src.ssavaluetypes[i], native.src.ssavaluetypes[i]) || tests && only_condition(code, i) || return false
    end
    # what is known of each variable that is read later, at the start of each block. In the block it only depends on the statements
    live = live_slots(frame)
    for b = 1:length(live)
        y = native.bb_states[b]
        y === nothing && continue
        x = frame.bb_states[b]
        x === nothing && return false
        for v in live[b]
            v in slots && continue
            p, q = x.vartable[v], y.vartable[v]
            p.undef === q.undef && same_type(p.typ, q.typ) || return false
            for w in live[b]
                (x.aliases[w] == v) === (y.aliases[w] == v) || return false
            end
        end
    end
    return true
end

# For a variable that is read after an exception, the compiler has the types of all places in the `try` where it thinks that something can throw. Which ones these are depends on what it finds out
# about each call, and nobody else knows it exactly. So such a variable is not assigned in the `try`, and what is known of it has to be the same everywhere there: then it does not matter.
# If the compiler leaves out a handler, the exception goes on to the next one, so this is about each `try` around a statement
function same_in_try(interp::KernelInterpreter, frame::InferenceState)
    states = get(interp.states, frame.result, nothing)
    states === nothing && return true       # there is no `try`
    live = live_slots(frame)
    for i = 1:length(states)
        now = states[i]
        now === nothing && continue
        stmt = frame.src.code[i]
        to = stmt isa NewvarNode ? stmt.slot.id : isexpr(stmt, :(=)) && stmt.args[1] isa SlotNumber ? stmt.args[1].id : 0
        h = gethandler(frame, i)
        while h !== nothing
            enter = frame.src.code[h.enter_idx]::EnterNode
            enter.catch_dest == 0 && return false       # a scope in a `try`
            b = block_for_inst(frame.cfg, enter.catch_dest)
            after = frame.bb_states[b]
            after === nothing && return false
            to in live[b] && return false
            for v in live[b]
                x, y = now[v], after.vartable[v]
                x.undef === y.undef && same_type(widenslotwrapper(ignorelimited(x.typ)), y.typ) || return false
            end
            h = gethandler(frame, h.enter_idx)
        end
    end
    return true
end

# Is the value of this statement only the condition of jumps?
function only_condition(code::Vector{Any}, i::Int)
    isexpr(code[i], :(=)) && return false
    for stmt in code
        stmt isa GotoIfNot && stmt.cond === SSAValue(i) && continue
        reads(stmt, SSAValue(i)) && return false
    end
    return true
end
function reads(@nospecialize(stmt), @nospecialize(x))
    stmt === x && return true
    stmt isa ReturnNode && return Core.isdefined(stmt, :val) && stmt.val === x
    stmt isa GotoIfNot && return stmt.cond === x
    stmt isa Expr || return false
    for k = (stmt.head === :(=) ? 2 : 1):length(stmt.args)
        reads(stmt.args[k], x) && return true
    end
    return false
end

# The variables that can be read after the start of each block before they are assigned again. (Those that only a handler reads are found where the handler starts)
function live_slots(frame::InferenceState)
    code, blocks, n = frame.src.code, frame.cfg.blocks, length(frame.src.slotnames)
    live = BitSet[BitSet() for _ = 1:length(blocks)]
    more = true
    while more
        more = false
        for b = length(blocks):-1:1
            now = BitSet()
            for s in blocks[b].succs
                union!(now, live[s])
            end
            for i = last(blocks[b].stmts):-1:first(blocks[b].stmts)
                stmt = code[i]
                isexpr(stmt, :(=)) && stmt.args[1] isa SlotNumber && delete!(now, stmt.args[1].id)
                stmt isa NewvarNode && delete!(now, stmt.slot.id)
                for v = 1:n
                    v in now || reads(stmt, SlotNumber(v)) && push!(now, v)
                end
            end
            now == live[b] && continue
            live[b] = now
            more = true
        end
    end
    return live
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

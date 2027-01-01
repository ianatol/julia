# The kernel: decides which statements are allowed. `authorize!` is the only function that says yes, by making tickets. Each function here
# ends with a refusal, and says yes only for an entry of tables.jl, a row or a maker of the table, or a body that is read by the same function.

using Base: binding_kind, fieldindex, is_defined_const_binding, lookup_binding_partition,
    partition_restriction, type_parameter, JLOptions, NUM_EFFECTS_OVERRIDES, PARTITION_KIND_BACKDATED_CONST
using ..Compiler: compute_trycatch, findall, get_compileable_sig, is_return_type, limit_type_size, walk_binding_partition, NUM_IR_FLAGS

mutable struct Kernel
    const world::UInt
    const table::RowTable
    const interp::KernelInterpreter
    const reading::IdDict{Method,Any}               # what `how_to_read` found
    const closures::IdDict{Tuple{Int,MethodInstance},Any}   # what `closed` found, by row. All of this is for one world
    const trusted::IdDict{MethodInstance,Any}       # what `walk_code` found below a trusted method
    const widened::IdDict{MethodInstance,Any}       # what `walk_code` found in the native code
    const globals::IdDict{Int,Any}                  # what `globals_changed` found, by row
    const calls::Vector{Tuple{MethodInstance,MethodInstance}}   # which code calls which, in all code that was looked at and is not a body of the ledger
    ledger::Union{Nothing,Ledger}   # `nothing` until `check` starts, or if a single statement is tested
end
Kernel(world::UInt, table::RowTable=RowTable()) =
    Kernel(world, table, KernelInterpreter(world), IdDict{Method,Any}(), IdDict{Tuple{Int,MethodInstance},Any}(), IdDict{MethodInstance,Any}(), IdDict{MethodInstance,Any}(), IdDict{Int,Any}(), Tuple{MethodInstance,MethodInstance}[], nothing)

# For texts. Types and values are not printed, as this may call methods of the user
name_of(t::DataType) = str(t.name.name)
name_of(m::Method) = str(m.name, " at ", m.file, ":", m.line)

evidence!(K::Kernel, @nospecialize(e)) = (K.ledger === nothing || push!(K.ledger.evidence, e); nothing)

##########
# Bodies #
##########

# The flags of a statement in the source that are promises (`Base.@assume_...`)
const PROMISE_FLAGS = ((one(UInt32) << NUM_EFFECTS_OVERRIDES) - one(UInt32)) << NUM_IR_FLAGS

# Does this method promise something about its effects, or a statement in it? `nothing` or the text
function promise_of(m::Method)
    Base.isdefined(m, :source) && m.source isa Union{String,CodeInfo} || return nothing
    m.purity == 0 || return NOT_READABLE_PROMISE
    src = _uncompressed_ir(m)
    for flag in src.ssaflags
        flag & PROMISE_FLAGS == 0 || return NOT_READABLE_CALL_PROMISE
    end
    for stmt in src.code
        promises_c(stmt) && return NOT_READABLE_CALL_PROMISE
    end
    return nothing
end

# Is there a `ccall` with a promise? It is not in the flags of the statement, but in the calling convention: `(name, flags, ...)`
function promises_c(@nospecialize(x))
    x isa Expr || return false
    if x.head === :foreigncall
        cc = length(x.args) >= 5 ? x.args[5] : nothing
        cc isa QuoteNode && (cc = cc.value)
        # the method that the call is written in, and the number of the needed arguments, can stand around it
        cc isa SimpleVector && length(cc) == 3 && (cc = cc[3])
        cc isa Symbol || cc isa Tuple && length(cc) >= 2 && cc[2] === 0x0000 || return true
    end
    for y in x.args
        promises_c(y) && return true
    end
    return false
end

# `nothing`, or why the body of this method cannot be read
function readable(m::Method)
    Base.isdefined(m, :generator) && return refusal(0, :not_readable, NOT_READABLE_GENERATED)
    Base.isdefined(m, :source) && m.source isa Union{String,CodeInfo} || return refusal(0, :not_readable, NOT_READABLE_NO_SOURCE)
    Base.isdefined(m, :ccallable) && return refusal(0, :not_readable, NOT_READABLE_CCALLABLE)
    why = promise_of(m)
    why === nothing || return refusal(0, :not_readable, why)
    return lowered(_uncompressed_ir(m)) ? nothing : refusal(0, :not_readable, NOT_READABLE_SOURCE)
end

# :trusted, `nothing` if the body is read, or a refusal
function how_to_read(K::Kernel, m::Method)
    return get!(K.reading, m) do
        meta = own_meta(m)
        meta === nothing || meta.trusted === nothing ? readable(m) :
            is_julia_module(m.module) ? refusal(0, :not_readable, NOT_READABLE_TRUSTED) : :trusted
    end
end

function kernel_ir(K::Kernel, key::FnKey)
    ir = infer_ir(K.interp, key)
    ir isa IRCode && return ir
    return isempty(K.interp.why[]) ? refusal(0, :inference) : refusal(0, :native, isempty(K.interp.name[]) ? K.interp.why[] : str(K.interp.why[], ": `", K.interp.name[], "`"), nothing, K.interp.line[])
end

# Add a body to the program, if it is not there. Returns `nothing` or a refusal
function add_body!(K::Kernel, key::FnKey)
    L = K.ledger
    L !== nothing && haskey(L.fns, key) && return nothing
    if L !== nothing
        length(L.order) < MAX_BODIES || return refusal(0, :too_large, TOO_LARGE_PROGRAM)
        n = 0
        for fn in L.order
            n += fn.key.mi.def === key.mi.def
        end
        n < MAX_BODIES_OF_METHOD || return refusal(0, :too_large, TOO_LARGE_METHOD)
    end
    is_large_type(key.mi.specTypes) && return refusal(0, :too_large, TOO_LARGE_TYPE)
    ir = kernel_ir(K, key)
    ir isa Refusal && return ir
    if key.consts !== ()
        # there is only one native code, for all values of the constants, and it can have a shape that is not here
        r = kernel_ir(K, FnKey(key.mi))
        r isa Refusal && r.phrase === :native && return r
    end
    why = widened(K, key.mi)
    why === nothing || return refusal(0, :native, why)
    L === nothing || (add_fn!(L, key, ir).maker = maker_id(K, key.mi))
    return nothing
end

function maker_id(K::Kernel, mi::MethodInstance)
    for maker in K.table.makers
        maker.method === mi.def && mi.specTypes <: maker.types && return maker.id
    end
    return 0
end

############
# Operands #
############

# The value of a global that is constant in this world, or `nothing`
function constant_global(K::Kernel, ref::GlobalRef)
    b = convert(Core.Binding, ref)
    worlds, leaf = walk_binding_partition(b, lookup_binding_partition(K.world, b), K.world, false)
    k = binding_kind(leaf.partition)
    is_defined_const_binding(k) && k !== PARTITION_KIND_BACKDATED_CONST || return nothing
    leaf.depwarn && return nothing          # the access prints
    return BindingUse(ref, partition_restriction(leaf.partition), worlds)
end

# A constant that refers to objects that can change is allowed here. `lower!` makes a violation of each use
constant_ok(@nospecialize(x)) = kind(Core.Typeof(x)) === K_TRACKED || literal_ok(x)

# `nothing`, or why this operand is refused: a phrase. Modules are only allowed where a global of them is read, see `module_access`
function operand(K::Kernel, @nospecialize(x), module_ok::Bool=false)
    x isa Union{SSAValue,Argument} && return nothing
    phrase = :operand
    if x isa GlobalRef
        use = constant_global(K, x)
        use === nothing && return :global
        evidence!(K, use)
        x, phrase = use.value, :global
    elseif x isa QuoteNode
        x = x.value
    elseif x isa Union{Expr,SlotNumber,PhiNode,PiNode,PhiCNode,UpsilonNode,GotoNode,GotoIfNot,ReturnNode,EnterNode,LineNumberNode}
        return :operand
    end
    module_ok && x isa Module && return nothing
    return constant_ok(x) ? nothing : phrase
end

function operands(K::Kernel, xs::Vector{Any})
    for i = 1:length(xs)
        isassigned(xs, i) || continue       # in phi nodes: not defined on this way
        phrase = operand(K, xs[i])
        phrase === nothing || return phrase
    end
    return nothing
end

# The type that this is, if inference knows which one. `Type{T}` is not enough, see `is_vague_type`. Otherwise `nothing`
function constant_type(@nospecialize(t))
    t isa Const && return t.val isa Type ? t.val : nothing
    return Compiler.isconstType(t) ? type_parameter(t) : nothing
end

constant_symbol(@nospecialize(t)) = t isa Const && t.val isa Symbol

# `getproperty(M, :x)`, which is how `M.x` is written in code, or `getglobal(M, :x)`, with a module and a name that are constants: the global
# `x` of `M`. Otherwise `nothing`
function module_access(ir::IRCode, @nospecialize(stmt))
    isexpr(stmt, :call) && length(stmt.args) == 3 || return nothing
    f = singleton_type(argextype(stmt.args[1], ir))
    f === Base.getproperty || f === getglobal || return nothing
    m, x = argextype(stmt.args[2], ir), argextype(stmt.args[3], ir)
    return m isa Const && m.val isa Module && constant_symbol(x) ? GlobalRef(m.val, x.val) : nothing
end

# Is the value of this statement only used as the module of `module_access`?
function only_accessed(ir::IRCode, idx::Int)
    value = SSAValue(idx)
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        n = 0
        for use in Compiler.userefs(stmt)
            n += use[] === value
        end
        n == 0 || n == 1 && module_access(ir, stmt) !== nothing && stmt.args[2] === value || return false
    end
    return true
end

# A global as the value of the statement `idx`. This is the same for a `GlobalRef` and the two calls. `nothing` or a phrase
global_value(K::Kernel, ir::IRCode, idx::Int, ref::GlobalRef) = operand(K, ref, only_accessed(ir, idx))

##############
# Statements #
##############

# In each case this is a refusal, but in a method of Julia it is not the program that breaks a rule
refusal_inbounds(fn::KFn, idx::Int) =
    is_julia_method(fn.key.mi.def::Method) ? refusal(idx, :form, "a statement with `@inbounds`") : refusal(idx, :bounds)

# The tickets of one statement, or a refusal
function authorize!(K::Kernel, fn::KFn, idx::Int)
    ir = fn.ir::IRCode
    stmt = ir.stmts[idx][:stmt]
    stmt === nothing && return Ticket[Ticket(idx, T_FORM)]
    holds_pointer(ir.stmts[idx][:type]) && return refusal(idx, :operand, A_POINTER)
    if ir.stmts[idx][:flag] & IR_FLAG_INBOUNDS != 0
        return refusal_inbounds(fn, idx)
    end
    isexpr(stmt, :call) && return authorize_call!(K, fn, idx, stmt)
    (isexpr(stmt, :new) || isexpr(stmt, :splatnew)) && return authorize_new(K, fn, idx, stmt)
    phrase = form(K, ir, idx, stmt)
    phrase === nothing || return refusal(idx, phrase, stmt isa Expr ? str(stmt.head) : stmt isa GlobalRef ? str("`", stmt.mod, ".", stmt.name, "`") : str(typeof(stmt)))
    return Ticket[Ticket(idx, T_FORM)]
end

const A_POINTER = "a pointer, or an object with one"

is_bool(@nospecialize(x), ir::IRCode) = widenconst(argextype(x, ir)) === Bool

# Statements that are not calls and make no object. `nothing` or a phrase
function form(K::Kernel, ir::IRCode, idx::Int, @nospecialize(stmt))
    stmt isa Union{GotoNode,SSAValue,Argument} && return nothing
    if stmt isa GotoIfNot
        phrase = operand(K, stmt.cond)
        phrase === nothing || return phrase
        return is_bool(stmt.cond, ir) ? nothing : :form
    end
    stmt isa ReturnNode && return Core.isdefined(stmt, :val) ? operand(K, stmt.val) : nothing
    stmt isa Union{PhiNode,PhiCNode} && return operands(K, stmt.values)
    stmt isa PiNode && return operand(K, stmt.val)
    stmt isa UpsilonNode && return Core.isdefined(stmt, :val) ? operand(K, stmt.val) : nothing
    stmt isa EnterNode && return Core.isdefined(stmt, :scope) ? :form : nothing
    stmt isa GlobalRef && return global_value(K, ir, idx, stmt)
    stmt isa Expr || return :form
    head, args = stmt.head, stmt.args
    head === :static_parameter && return is_static_parameter(ir, stmt) ? nothing : :form
    # `@isdefined(T)` for a type parameter
    head === :isdefined && return length(args) == 1 && is_static_parameter(ir, args[1]) && is_bool(SSAValue(idx), ir) ? nothing : :form
    (head === :leave || head === :pop_exception) && return only_tokens(ir, args) ? nothing : :form
    head === :throw_undef_if_not && return length(args) == 2 && operand(K, args[2]) === nothing && is_bool(args[2], ir) ? nothing : :form
    head === :the_exception && return only_inspected(ir, idx) ? nothing : :form
    # Counts as true: no `@inbounds` is accepted anywhere above it
    head === :boundscheck && return isempty(args) || length(args) == 1 && args[1] === true ? nothing : :form
    head === :meta && return has_promise(args) ? :form : nothing
    head === :code_coverage_effect && return nothing
    head === :loopinfo && return !isempty(args) && args[1] === Base.Symbol("julia.simdloop") &&
        (length(args) == 1 || length(args) == 2 && args[2] === nothing) ? nothing : :form
    return :form
end

is_static_parameter(ir::IRCode, @nospecialize(x)) =
    isexpr(x, :static_parameter) && length(x.args) == 1 && x.args[1] isa Int && 1 <= x.args[1] <= length(ir.sptypes)

# `:leave` and `:pop_exception` refer to the start of a handler
function only_tokens(ir::IRCode, args::Vector{Any})
    for x in args
        x === nothing && continue
        x isa SSAValue && ir.stmts[x.id][:stmt] isa EnterNode || return false
    end
    return true
end

function has_promise(args::Vector{Any})
    for x in args
        (x === :purity || isexpr(x, :purity)) && return true
    end
    return false
end

# Is the value of this statement only the first argument of `isa` and `typeof`?
function only_inspected(ir::IRCode, idx::Int)
    value = SSAValue(idx)
    for i = 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        for use in Compiler.userefs(stmt)
            use[] === value || continue
            isexpr(stmt, :call) || return false
            f = singleton_type(argextype(stmt.args[1], ir))
            (f === isa || f === typeof) && stmt.args[2] === value || return false
            f === isa && length(stmt.args) == 3 && stmt.args[3] === value && return false
        end
    end
    return true
end

##########
# Fields #
##########

is_index(@nospecialize(t)) = (t = widenconst(t); t === Int || t === Symbol)

# The number of a field that is named by a constant, or 0
function constant_field(t::DataType, @nospecialize(name))
    name isa Const || return 0
    x = name.val
    x isa Symbol && return Int(fieldindex(t, x, false))
    return x isa Int && 1 <= x <= fieldcount(t) ? x : 0
end

function field_ok(@nospecialize(t), @nospecialize(name), write::Bool)
    t isa DataType && isconcretetype(t) || return false
    is_index(name) || return false
    t <: Union{Tuple,NamedTuple} && return !write
    i = constant_field(t, name)
    if !ismutabletype(t)
        write && return false
        has_pointer(t) && return false
        return !is_julia_type(t) || !(t <: Union{Type,Base.SubArray,Base.SubString})
    end
    i == 0 && return false
    if is_julia_type(t)
        for (T, field) in MUTABLE_FIELDS
            t <: T && fieldname(t, i) === field && return true
        end
        return false
    end
    return !has_pointer(t) && !isfieldatomic(t, i)
end

function all_fields_ok(@nospecialize(t), @nospecialize(name), write::Bool)
    for u in uniontypes(widenconst(t))
        field_ok(u, name, write) || return false
    end
    return true
end

# The third argument of `getfield`
function is_checked(ir::IRCode, o::Operand)
    o.type isa Const && return o.type.val === true
    return o.elt == 0 && o.x isa SSAValue && isexpr(ir.stmts[o.x.id][:stmt], :boundscheck)
end

###############
# New objects #
###############

function authorize_new(K::Kernel, fn::KFn, idx::Int, stmt::Expr)
    ir = fn.ir::IRCode
    phrase = operands(K, stmt.args)
    phrase === nothing || return refusal(idx, phrase)
    t = isempty(stmt.args) ? nothing : constant_type(argextype(stmt.args[1], ir))
    t isa DataType && isconcretetype(t) && !isprimitivetype(t) || return refusal(idx, :new, "the type is not known, or has no fields")
    vague_operand(ir, stmt.args) && return refusal(idx, :not_concrete, VAGUE_TYPE)
    given = length(stmt.args) - 1
    if stmt.head === :splatnew
        given == 1 || return refusal(idx, :new, name_of(t))
        T = widenconst(argextype(stmt.args[2], ir))
        T isa DataType && T <: Tuple && isconcretetype(T) || return refusal(idx, :new, "the fields are not known")
        given = fieldcount(T)
    end
    # The compiler does not test if one of the first fields is missing, as no constructor can leave it out
    datatype_min_ninitialized(t) <= given <= fieldcount(t) || return refusal(idx, :new, str(name_of(t), " with ", given, " fields"))
    for i = (given + 1):fieldcount(t)
        allocatedinline(fieldtype(t, i)) && return refusal(idx, :new, str("field ", i, " of ", name_of(t), " is missing"))
    end
    t <: Tuple && return Ticket[Ticket(idx, T_FORM)]
    fieldcount(t) == 0 && issingletontype(t) && return Ticket[Ticket(idx, T_FORM)]
    if !is_julia_type(t) && !is_opaque(t) && !has_pointer(t)
        makes_own(fn.key.mi, t) || is_closure_type(t, K.world) || return refusal(idx, :new, str(name_of(t), " outside of its constructors"))
        return Ticket[Ticket(idx, T_FORM)]
    end
    for maker in K.table.makers
        maker.id == fn.maker && maker.makes === t.name && return Ticket[Ticket(idx, 0, T_MAKER, maker.id, nothing)]
    end
    return refusal(idx, :new, name_of(t))
end

# Is this a constructor of `t` that stands in the `struct`, or the body of one with keywords? There lowering gives this name to the argument that is the type. A macro can put
# `Expr(:new)` anywhere else, and an object could then be without what its constructors make sure of
function makes_own(mi::MethodInstance, t::DataType)
    m = mi.def::Method
    m.module === t.name.module || return false
    names, types = _uncompressed_ir(m).slotnames, (unwrap_unionall(mi.specTypes)::DataType).parameters
    for i = 1:min(Int(m.nargs), length(names), length(types))
        names[i] === Base.Symbol("#ctor-self#") || continue
        x = constant_type(types[i])
        x isa Type && (u = unwrap_unionall(x); u isa DataType && u.name === t.name) && return true
    end
    return false
end
# The type that lowering makes for a function inside of a function. It has no constructor. The name alone does not say this, as `struct var"#F"` is a name too: each field of a closure is a `Core.Box`,
# or its type is a parameter that is called after it. (Not if the variable was declared with `@nospecialize`. This is refused)
function is_closure_type(t::DataType, world::UInt=Base.get_world_counter())
    supertype(t) === Function && !ismutabletype(t) && t.name.singletonname !== t.name.name || return false
    types = Base.datatype_fieldtypes(unwrap_unionall(t.name.wrapper)::DataType)
    for i = 1:length(types)
        u = types[i]
        u === Core.Box || u isa TypeVar && u.name === Base.Symbol(fieldname(t, i), "_type") || return false
    end
    found = findall(Tuple{Type{t},Vararg{Any}}, InternalMethodTable(world); limit=MAX_REACHED)
    found === nothing && return false
    for match in found.matches
        c = unwrap_unionall(unwrap_unionall(match.method.sig).parameters[1])
        Base.isType(c) && (c = unwrap_unionall(type_parameter(c)); c isa DataType && c.name === t.name) && return false
    end
    return true
end

#########
# Calls #
#########

const VAGUE_TYPE = "an operand is a type, and it is not known which one"

function vague_operand(ir::IRCode, xs::Vector{Any})
    for x in xs
        is_vague_type(argextype(x, ir)) && return true
    end
    return false
end

function authorize_call!(K::Kernel, fn::KFn, idx::Int, stmt::Expr)
    ir = fn.ir::IRCode
    isempty(stmt.args) && return refusal(idx, :form)
    ref = module_access(ir, stmt)
    takes_module = ref !== nothing || singleton_type(argextype(stmt.args[1], ir)) === getglobal
    for i = 1:length(stmt.args)
        phrase = operand(K, stmt.args[i], i == 2 && takes_module)
        phrase === nothing || return refusal(idx, phrase, str("operand ", i))
    end
    ops = call_operands(ir, stmt)
    ops === nothing && return refusal(idx, :builtin, "the arguments of `f(x...)` are not known")
    vague_operand(ir, stmt.args) && return refusal(idx, :not_concrete, VAGUE_TYPE)
    f = singleton_type(ops[1].type)
    if f isa IntrinsicFunction
        intrinsic_ok(f, ops) || return refusal(idx, :intrinsic, str(f))
        return Ticket[Ticket(idx, T_INTRINSIC)]
    elseif f isa Builtin
        phrase = builtin(K, ir, idx, f, ops)
        phrase === nothing || return refusal(idx, phrase, str(f))
        return Ticket[Ticket(idx, T_BUILTIN)]
    end
    types = Any[dispatch_type(o.type) for o in ops]
    if ref !== nothing
        match = only_match(K, types)
        match !== nothing && match.method === MODULE_GETPROPERTY || return refusal(idx, :no_method, "`M.x` for a module `M` calls another method")
        phrase = global_value(K, ir, idx, ref)
        phrase === nothing || return refusal(idx, phrase, str("`", ref.name, "` of a module"))
        return Ticket[Ticket(idx, T_FORM)]
    end
    for (g, m) in EXACT_FORMS
        f === g || continue
        match = length(ops) == 3 ? only_match(K, types) : nothing
        match !== nothing && match.method === m || return refusal(idx, :no_method, str("the compiler does not call another method of ", f))
        return Ticket[Ticket(idx, T_FORM)]
    end
    (contains(COMPILER_KNOWS, f) || is_return_type(f)) && return refusal(idx, :form, str("a call of ", f))
    cases = split_cases(types)
    cases === nothing && return refusal(idx, :cases)
    # If there are too many cases for inference, it takes all at once
    if length(cases) > InferenceParams().max_union_splitting
        for match in inferred_matches(K, fn.key.mi.def::Method, types)
            surely_matched(Tuple{types...}, match::MethodMatch) || return refusal(idx, :cases)
        end
    end
    tickets = Ticket[]
    for n = 1:length(cases)
        r = authorize_case!(K, fn, idx, n, cases[n], ops)
        r isa Refusal && return r
        push!(tickets, r)
    end
    return tickets
end

# `nothing` or a phrase
function builtin(K::Kernel, ir::IRCode, idx::Int, @nospecialize(f), ops::Vector{Operand})
    nargs = length(ops) - 1
    for rule in BUILTINS
        rule.f === f || continue
        rule.min <= nargs <= rule.max || return :builtin
        c = rule.condition
        c === B_ANY && return nothing
        t = ops[2].type
        c === B_BOOL && return widenconst(t) === Bool ? nothing : :builtin
        if c === B_GETFIELD
            nargs == 2 || is_checked(ir, ops[4]) || return :field
            return all_fields_ok(t, ops[3].type, false) ? nothing : :field
        end
        c === B_SETFIELD && return all_fields_ok(t, ops[3].type, true) ? nothing : :field
        c === B_TEST && return constant_type(ops[3].type) === nothing ? :builtin : nothing
        if c === B_ISDEFINED
            t = widenconst(t)
            return isconcretetype(t) && t !== Module && ops[3].type isa Const && is_index(ops[3].type) ? nothing : :builtin
        end
        c === B_TYPE && return constant_type(ir.stmts[idx][:type]) === nothing ? :builtin : nothing
        c === B_SIZEOF && return constant_type(t) !== nothing || kind(t) === K_PLAIN ? nothing : :builtin
        if c === B_GLOBAL
            t isa Const && t.val isa Module && constant_symbol(ops[3].type) || return :global
            return global_value(K, ir, idx, GlobalRef(t.val, ops[3].type.val))
        end
        c === B_BARRIER && return constant_symbol(t) ? nothing : :builtin
        return :builtin
    end
    return :builtin
end

function intrinsic_ok(f::IntrinsicFunction, ops::Vector{Operand})
    nargs = length(ops) - 1
    nargs >= 1 || return false
    for rule in INTRINSICS
        rule.f === f || continue
        nargs == rule.nargs || return false
        t = widenconst(ops[2].type)
        isconcretetype(t) || return false
        c = rule.condition
        t <: (c === I_FLOAT ? PlainFloat : c === I_LOGIC ? Union{PlainInt,Bool} : PlainInt) || return false
        if c === I_SHIFT
            u = widenconst(ops[3].type)
            return isconcretetype(u) && u <: PlainInt
        end
        for i = 3:length(ops)
            widenconst(ops[i].type) === t || return false
        end
        c === I_DIV || return true
        d = ops[3].type
        return d isa Const && d.val != 0 && ~d.val != 0     # with all bits set it is -1, also in an unsigned type
    end
    nargs == 2 || return false
    to, from = constant_type(ops[2].type), widenconst(ops[3].type)
    to !== nothing && isconcretetype(to) && isconcretetype(from) || return false
    for rule in CONVERSIONS
        rule.f === f && to <: rule.to && from <: rule.from || continue
        a, b = Core.sizeof(to), Core.sizeof(from)
        rule.size === S_ANY && return true
        rule.size === S_SMALLER && return a < b
        rule.size === S_EQUAL && return a == b
        rule.size === S_LARGER && return a > b
        return false
    end
    return false
end

# Does a call of an object of this type run the method that dispatch finds? Not for a builtin function, and not for an opaque closure, which has code of its own. A program can define a
# method for these types all the same. It never runs
function found_by_dispatch(@nospecialize(t))
    for u in uniontypes(t)
        disjoint(u, Builtin) && disjoint(u, Core.OpaqueClosure) || return false
    end
    return true
end

# The only method for these types, or `nothing`
function only_match(K::Kernel, types::Vector{Any})
    found_by_dispatch(types[1]) || return nothing
    sig = Tuple{types...}
    r = findall(sig, method_table(K.interp); limit=1)
    r !== nothing && length(r.matches) == 1 && !r.ambig || return nothing
    match = r.matches[1]::MethodMatch
    match.fully_covers || return nothing
    evidence!(K, Lookup(sig, match.method, r.valid_worlds))
    return match
end

function all_concrete(types::Vector{Any})
    for t in types
        t !== Union{} && isdispatchelem(t) || return false
    end
    return true
end

# One case of a call: a ticket, or a refusal
function authorize_case!(K::Kernel, fn::KFn, idx::Int, n::Int, types::Vector{Any}, ops::Vector{Operand})
    sig = Tuple{types...}
    all_concrete(types) || return refusal(idx, :not_concrete, "", sig)
    match = only_match(K, types)
    match === nothing && return refusal(idx, :no_method, "", sig)
    m, mi = match.method, specialize_method(match)
    has_row = false
    for row in K.table.rows
        row.method === m || continue
        has_row = true
        mi.specTypes <: row.types && return authorize_row(K, fn, idx, n, types, ops, row, mi)
    end
    has_row && return refusal(idx, :types, "", mi.specTypes)
    how = how_to_read(K, m)
    if how === :trusted
        why = get!(() -> walk_code(K, mi, true), K.trusted, mi)
        return why === nothing ? Ticket(idx, n, T_TRUSTED, 0, FnKey(mi)) : refusal(idx, :not_readable, why, mi.specTypes)
    end
    if how isa Refusal
        for need in K.table.needs
            need.method === m && return refusal(idx, :needs, need.text, mi.specTypes)
        end
        return Refusal(Int32(idx), how.phrase, how.text, mi.specTypes, how.line)
    end
    key = FnKey(mi, constants(ops, m))
    r = add_body!(K, key)
    r isa Refusal && return Refusal(Int32(idx), r.phrase, r.text, mi.specTypes, r.line)
    return Ticket(idx, n, T_BODY, 0, key)
end

# The arguments that are constant symbols, without those that go into the vararg argument
function constants(ops::Vector{Operand}, m::Method)
    consts = Any[]
    for i = 1:length(ops)
        t = ops[i].type
        constant_symbol(t) && (i < Int(m.nargs) || !m.isva) && push!(consts, (i, t.val))
    end
    return (consts...,)
end

function authorize_row(K::Kernel, fn::KFn, idx::Int, n::Int, types::Vector{Any}, ops::Vector{Operand}, row::Row, mi::MethodInstance)
    for i = 1:length(types)
        row_mode(row, i) !== MODE_VALUE || kind(types[i]) !== K_TRACKED ||
            return refusal(idx, :types, str("argument ", i, " is not a plain value"), mi.specTypes)
    end
    for (premise, i) in row.premises
        (premise === P_COUNTABLE ? countable(ops[i].type) : premise_ok(fn, idx, types, premise, i)) || return refusal(idx, :premise, "", mi.specTypes)
    end
    why = closed(K, row, mi)
    why === nothing || return refusal(idx, :closure, why, mi.specTypes)
    return Ticket(idx, n, T_ROW, row.id, FnKey(mi))
end

function premise_ok(fn::KFn, idx::Int, types::Vector{Any}, premise::UInt8, i::Int)
    if premise === P_ANY_BITS
        t = types[i]
        c = constant_type(t)
        c === nothing || (t = c)
        return t isa DataType && t <: Array && any_bits(t.parameters[1])
    elseif premise === P_NO_REFERENCE
        return isbitstype(types[i])
    elseif premise === P_IN_HANDLER
        info = compute_trycatch(fn.ir::IRCode)
        return info !== nothing && info.handler_at[idx][2] != 0
    end
    return false
end

# Is this a range of which it is known that it has less than 2^64 elements? `typemin(Int):typemax(Int)` has 2^64, and its `length` is 0. Of all others the length is right, or a negative number
function countable(@nospecialize(t))
    widenconst(t) === Base.OneTo{Int} && return true
    widenconst(t) === UnitRange{Int} || return false
    t isa Const && return t.val.start !== typemin(Int)
    t isa Compiler.PartialStruct && length(t.fields) == 2 || return false
    start = t.fields[1]
    return start isa Const && start.val isa Int && start.val !== typemin(Int)
end

################
# Audited code #
################

# Does the code of this instance of an audited method only reach what the audit has read? `nothing`, or why not
function closed(K::Kernel, row::Row, mi::MethodInstance)
    return get!(() -> walk_closed(K, row, mi), K.closures, (row.id, mi))
end

function walk_closed(K::Kernel, row::Row, mi::MethodInstance)
    todo = Tuple{Row,FnKey}[(row, FnKey(mi))]
    done = 0
    while done < length(todo)
        done += 1
        done <= MAX_BODIES || return "too much code"
        row, key = todo[done]
        mi = key.mi
        why = get!(() -> globals_changed(K, row), K.globals, row.id)
        why === nothing || return why
        ir = key.consts === () ? nothing : infer_ir(K.interp, key)
        ir === nothing && (ir = infer_ir(K.interp, FnKey(mi)))
        ir isa IRCode || return str("no code for ", name_of(mi.def), isempty(K.interp.why[]) ? "" : ": ", K.interp.why[])
        why = widened(K, mi)
        why === nothing || return why
        for idx = 1:length(ir.stmts)
            why = follow!(K, todo, row, mi, ir, ir.stmts[idx][:stmt])
            why === nothing || return str(why, ", in ", name_of(mi.def))
        end
    end
    return nothing
end

# A record speaks about the globals in the code of its methods as they were when the table was made. This is what makes sure that they still are the same
# in the world of the check. `nothing`, or what has changed
function globals_changed(K::Kernel, row::Row)
    for g in row.globals
        use = constant_global(K, g.ref)
        same = use === nothing ? !g.known : g.known && use.value === g.value
        same || return str("the global ", g.ref.name, " is not what it was when the method was audited")
        use === nothing || evidence!(K, use)
    end
    return nothing
end

function follow!(K::Kernel, todo::Vector{Tuple{Row,FnKey}}, row::Row, mi::MethodInstance, ir::IRCode, @nospecialize(stmt))
    stmt isa Expr || return nothing
    if stmt.head === :foreigncall
        for (name, runs_julia) in row.foreign
            !runs_julia && is_foreign_name(stmt.args[1], name) && return nothing
        end
        return "a C function"
    end
    if stmt.head !== :call
        for head in QUIET_HEADS
            stmt.head === head && return nothing
        end
        return str("a statement `", stmt.head, "`")
    end
    ops = call_operands(ir, stmt, true)
    if ops === nothing
        # `(x...,)` for an array or a tuple `x`: the elements are taken without a call of `iterate`
        types = splatted_types(ir, stmt)
        types isa Vector{Any} && contains(QUIET_BUILTINS, singleton_type(types[1])) || return "a call `f(x...)` with elements that are not known"
        for t in types
            is_vague_type(t, true) && return "a call with a type of which it is not known which one it is"
        end
        return nothing
    end
    for o in ops
        is_vague_type(o.type, true) && return "a call with a type of which it is not known which one it is"
    end
    f = singleton_type(ops[1].type)
    if f isa IntrinsicFunction
        return quiet_intrinsic(f) ? nothing : str("a call of ", f)
    elseif f isa Builtin
        return contains(QUIET_BUILTINS, f) ? nothing : str("a call of ", f)
    end
    types = Any[dispatch_type(o.type) for o in ops]
    cases = split_cases(types)
    for types in (cases === nothing ? Vector{Any}[types] : cases)
        why = follow_case!(K, todo, row, mi, types, ops)
        why === nothing || return why
    end
    return nothing
end

# All methods that these types can reach. The types may be abstract. A builtin function or an opaque closure would not be found here
function follow_case!(K::Kernel, todo::Vector{Tuple{Row,FnKey}}, row::Row, from::MethodInstance, types::Vector{Any}, ops::Vector{Operand})
    contains(types, Union{}) && return nothing      # there is no such value
    sig = Tuple{types...}
    f = types[1]
    isdispatchelem(f) && found_by_dispatch(f) || return str("a call of something that is not known: ", sig)
    r = findall(sig, method_table(K.interp); limit=MAX_REACHED)
    r === nothing && return str("a call that can reach more than ", MAX_REACHED, " methods: ", sig)
    isempty(r.matches) && evidence!(K, Lookup(sig, nothing, r.valid_worlds))
    for match in r.matches
        match = match::MethodMatch
        evidence!(K, Lookup(sig, match.method, r.valid_worlds))
        surely_matched(sig, match) || return str("a call for which it is not sure what can be called: ", sig)
        next = specialize_method(match)
        push!(K.calls, (from, next))
        # With the name in `x.name = y` it is known that y has the type of the field, and then nothing is converted
        why = follow_method!(K, todo, row, match.method, FnKey(next, constants(ops, match.method)))
        why === nothing || return why
    end
    return nothing
end

function follow_method!(K::Kernel, todo::Vector{Tuple{Row,FnKey}}, row::Row, m::Method, key::FnKey)
    mi = key.mi
    has_method(row.below, m) || return str("the method ", name_of(m))
    next = row
    for r in K.table.rows
        r.method === m && mi.specTypes <: r.types || continue
        # A row of its own is audited for itself, so its code is compared with its own record
        isempty(r.premises) || has_method(row.needs, m) || return str("a condition of ", name_of(m))
        next = r
    end
    for (r, i) in todo
        r.id == next.id && i === key && return nothing
    end
    push!(todo, (next, key))
    return nothing
end

function has_method(ms::Vector{Method}, m::Method)
    for x in ms
        x === m && return true
    end
    return false
end

# The first argument of `:foreigncall` is `(:name,)` or `(:name, library)`. A record has this text, or only the name if there is no library
function is_foreign_name(@nospecialize(x), name::String)
    isexpr(x, :tuple) || return false
    for y in x.args
        y isa Union{QuoteNode,String,Symbol,GlobalRef} || return false
    end
    str(x) == name && return true
    return length(x.args) == 1 && x.args[1] isa QuoteNode && str(x.args[1].value) == name
end

################
# Native code  #
################

# The kernel reads a method with the exact types of the arguments. The compiler does not always do this: for an argument that is a type or a function, for one with
# `@nospecialize`, and for many varargs, it may make one code for all types (`get_compileable_sig`). This code does the same, unless inference has a wrong idea of it, and it
# has one where it calls a method with a type that it does not know exactly, see `is_vague_type`. So this looks for such calls in that code, and in all that inference
# looks at for it. `nothing`, or why the native code may not do what the kernel has read.
widened(K::Kernel, mi::MethodInstance) = get!(() -> walk_code(K, mi, false), K.widened, mi)

# This is also how the code below a trusted method is looked at (`trusted`). Such a method keeps its word, but it does not speak for what the compiler does with it:
#
# * With a promise about effects, its own or one of a method that it calls, the compiler may remove the call, or run it only once. Promises of Julia itself are believed for code of Julia. The compiler can know more at
#   a call than this function, as it looks at constants and at each type of a union. So if it is not known here what a call runs, there may be a promise.
# * The type of the result is what inference says, so it has to be right.
# The code for the types of the calls is looked at with `all`: each call in it has to be known. The code for more types only has to do the same
function walk_code(K::Kernel, mi::MethodInstance, trusted::Bool)
    what = trusted ? "the trusted method" : "the compiler makes one code for many types of an argument, and it"
    # `alls`: is `all` true? `under`: does a method of Julia that has a promise call this one?
    todo, alls, under = FnKey[], Bool[], Bool[]
    trusted && (push!(todo, FnKey(mi)); push!(alls, true); push!(under, false))
    wide = MethodInstance[]
    why = add_widened!(wide, mi)
    why === nothing || return why
    for x in wide
        push!(todo, FnKey(x)); push!(alls, false); push!(under, false)
    end
    done = 0
    while done < length(todo)
        done += 1
        done <= MAX_BODIES || return str(what, " reaches too much code to look at")
        key, all, promised = todo[done], alls[done], under[done]
        from = key.mi
        m = from.def::Method
        if trusted && !is_julia_method(m)
            why = Base.isdefined(m, :generator) ? NOT_READABLE_GENERATED : Base.isdefined(m, :source) && m.source isa Union{String,CodeInfo} ? promise_of(m) : NOT_READABLE_NO_SOURCE
            why === nothing || return str(name_of(m), ", for which `trusted` does not speak: ", why)
            promised && return str(what, " reaches ", name_of(m), " by way of a method of Julia that has a promise")
        end
        trusted && !promised && (promised = !Base.isdefined(m, :source) || !(m.source isa Union{String,CodeInfo}) || promise_of(m) !== nothing)
        ir = infer_ir(K.interp, key)
        ir isa IRCode || return str(what, " reaches a method, and there is no code for ", name_of(m), isempty(K.interp.why[]) ? "" : ": ", K.interp.why[])
        for idx = 1:length(ir.stmts)
            stmt = ir.stmts[idx][:stmt]
            global_evidence!(K, stmt)
            # The compiler leaves out a handler if it thinks that nothing can throw, and it can be wrong. Checked code does not rely on a handler, but the author of a trusted method can
            trusted && stmt isa EnterNode && stmt.catch_dest != 0 && return str(what, " has a `try`, and the compiler may leave out what it does after an exception, in ", name_of(m))
            stmt isa Expr || continue
            found = FnKey[]
            why = stmt.head === :call ? reached!(K, found, m, ir, stmt, ir.stmts[idx][:type], all) : all ? reached_otherwise!(K, found, m, ir, stmt) : nothing
            why === nothing || return str(what, " has ", why, ", in ", name_of(m))
            for next in found
                wide = MethodInstance[]
                why = add_widened!(wide, next.mi)
                why === nothing || return why
                push!(K.calls, (from, next.mi))
                is_there(todo, alls, under, next, all, promised) || (push!(todo, next); push!(alls, all); push!(under, promised))
                for x in wide
                    push!(K.calls, (from, x))
                    is_there(todo, alls, under, FnKey(x), false, promised) || (push!(todo, FnKey(x)); push!(alls, false); push!(under, promised))
                end
            end
        end
    end
    return nothing
end
# What this statement calls depends on the values of its globals
function global_evidence!(K::Kernel, @nospecialize(stmt))
    if stmt isa GlobalRef
        use = constant_global(K, stmt)
        use === nothing || evidence!(K, use)
    elseif stmt isa Expr
        for x in stmt.args
            global_evidence!(K, x)
        end
    end
    return nothing
end
function is_there(todo::Vector{FnKey}, alls::Vector{Bool}, under::Vector{Bool}, key::FnKey, all::Bool, promised::Bool)
    for i = 1:length(todo)
        todo[i] === key && alls[i] >= all && under[i] >= promised && return true
    end
    return false
end

# The types of a call `f(x...)` if each `x` is an array or a tuple, maybe with a type like `Vararg{Int}` at the end. Otherwise `nothing`
function splatted_types(ir::IRCode, stmt::Expr)
    length(stmt.args) >= 4 && singleton_type(argextype(stmt.args[2], ir)) === Base.iterate || return nothing
    f = argextype(stmt.args[3], ir)
    singleton_type(f) isa Builtin && !contains(QUIET_BUILTINS, singleton_type(f)) && return nothing
    types, last = Any[widenconst(f)], Union{}
    for i = 4:length(stmt.args)
        t = widenconst(argextype(stmt.args[i], ir))
        t isa DataType || return nothing
        # the elements of an array are taken without a call of `iterate`
        ps = t.name === Tuple.name ? t.parameters : t.name === Core.Array.body.body.name || t.name === Core.GenericMemory.body.body.body.name ? Any[Vararg{Base.eltype(t)}] : return nothing
        for p in ps
            if isvarargtype(p) || last !== Union{}
                # from here on, the number is not known
                last = Union{last, isvarargtype(p) ? Base.unwrapva(p) : p}
            else
                push!(types, p)
            end
        end
    end
    last === Union{} || push!(types, Vararg{last})
    return types
end

const UNKNOWN_CALL = "a call, and it is not known what it runs"

# Adds the methods that a call may run. `nothing`, or a text. If not `all`, a call that inference does not resolve is left out: it then has the type `Any`, and nothing is known of it
function reached!(K::Kernel, found::Vector{FnKey}, m::Method, ir::IRCode, stmt::Expr, @nospecialize(result), all::Bool)
    ops = call_operands(ir, stmt, true)
    if ops === nothing
        # a call `f(x...)`
        types = splatted_types(ir, stmt)
        if types isa Vector{Any}
            for t in types
                is_vague_type(t, true) && return "a call with a type of which it is not known which one it is"
            end
            contains(QUIET_BUILTINS, singleton_type(types[1])) || reached_case!(K, found, types, all ? MAX_REACHED : methods_limit(K, m, types)) || !all || return UNKNOWN_CALL
            return known_to_compiler(singleton_type(types[1]), found)
        end
        all && length(stmt.args) >= 3 || return "a call `f(x...)` that cannot be followed"
        # the elements are found with `iterate`. Then it is a call of `f` with anything
        reached_as_operand!(K, found, argextype(stmt.args[3], ir)) || return UNKNOWN_CALL
        it = widenconst(argextype(stmt.args[2], ir))
        for i = 4:length(stmt.args)
            t = widenconst(argextype(stmt.args[i], ir))
            is_vague_type(t, true) && return "a call with a type of which it is not known which one it is"
            reached_case!(K, found, Any[it, t], MAX_REACHED) && reached_case!(K, found, Any[it, t, Any], MAX_REACHED) || return UNKNOWN_CALL
        end
        return nothing
    end
    f = singleton_type(ops[1].type)
    # `===` is fine if inference does not know the answer. Where one branch then has a smaller type, `infer_ir` has looked at that
    for o in ops
        is_vague_type(o.type, true) && !(f === Core.apply_type && is_any_type(o.type)) && !(f === (===) && !(result isa Const)) && return "a call with a type of which it is not known which one it is"
    end
    f isa IntrinsicFunction && return quiet_intrinsic(f) ? nothing : str("a call of ", f)
    if f isa Builtin
        contains(QUIET_BUILTINS, f) && return nothing
        # Others call something that is not found by dispatch in this world: a `Method`, a `CodeInstance`, or a method of an older world
        all && contains(CALLING_BUILTINS, f) || return str("a call of ", f, " that cannot be followed")
        # the function that it calls is one of the operands
        for i = 2:length(ops)
            reached_as_operand!(K, found, ops[i].type) || return UNKNOWN_CALL
        end
        return nothing
    end
    types = Any[widenconst(o.type) for o in ops]
    cases = split_cases(types)
    for types in (cases === nothing ? Vector{Any}[types] : cases)
        reached_case!(K, found, types, all ? MAX_REACHED : methods_limit(K, m, types), all ? ops : nothing) || !all || return UNKNOWN_CALL
    end
    return known_to_compiler(f, found)
end

# For some functions the compiler does not run the method that dispatch finds, or it takes for granted what it does. So `found` may only have methods that Julia has for `f`
function known_to_compiler(@nospecialize(f), found::Vector{FnKey})
    exact = nothing
    for (g, m) in EXACT_FORMS
        f === g && (exact = m)
    end
    exact === nothing && !contains(COMPILER_KNOWS, f) && !is_return_type(f) && return nothing
    for key in found
        m = key.mi.def::Method
        (exact === nothing ? is_julia_method(m) : m === exact) || return str("a call of ", f, ", for which the compiler does not run each method,")
    end
    return nothing
end

function quiet_intrinsic(f::IntrinsicFunction)
    contains(QUIET_INTRINSICS, f) && return true
    for rule in INTRINSICS
        rule.f === f && return true
    end
    for rule in CONVERSIONS
        rule.f === f && return true
    end
    return false
end

# Is this the type of a type parameter like `T<:Number`? With it, `Vector{T}` can be made: which of several equal types it is does not matter for that, and the result is again such a type.
# If `T` can be a type of types this is not so, as then inference takes `Type{X}` for the type of `X`
function is_any_type(@nospecialize(t))
    t isa UnionAll && Base.isTypeEq(t.body) && type_parameter(t.body) === t.var || return false
    return t.var.lb === Union{} && !has_type_of_type(t.var.ub)
end
function has_type_of_type(@nospecialize(t), depth::Int=0)
    depth <= 20 || return true
    t === Any && return false
    t isa TypeVar && return has_type_of_type(t.ub, depth + 1) || has_type_of_type(t.lb, depth + 1)
    t isa UnionAll && return has_type_of_type(t.var, depth + 1) || has_type_of_type(t.body, depth + 1)
    t isa Union && return has_type_of_type(t.a, depth + 1) || has_type_of_type(t.b, depth + 1)
    t isa TypeofVararg && return Base.isdefined(t, :T) && has_type_of_type(t.T, depth + 1)
    t isa Type && t <: Type && return t !== Union{}
    t isa DataType || return false
    for p in t.parameters
        has_type_of_type(p, depth + 1) && return true
    end
    return false
end

# Other statements of a trusted method that can run something
function reached_otherwise!(K::Kernel, found::Vector{FnKey}, m::Method, ir::IRCode, stmt::Expr)
    if stmt.head === :foreigncall
        # C code can run Julia code that it gets as a pointer, a text or a number, or that it got before
        quiet_c_function(stmt.args[1]) || return str("a call of a C function, and it is not known if it runs Julia code: ", stmt.args[1], ",")
        return nothing
    end
    stmt.head === :foreignglobal && return nothing
    for head in QUIET_HEADS
        stmt.head === head && return nothing
    end
    return str("a statement `", stmt.head, "`")
end

# `(:name,)`, without a library
function quiet_c_function(@nospecialize(x))
    isexpr(x, :tuple) && length(x.args) == 1 && x.args[1] isa QuoteNode || return false
    return contains(QUIET_C_FUNCTIONS, x.args[1].value)
end

# Adds the methods for a call with these types. False if they are not known
function reached_case!(K::Kernel, found::Vector{FnKey}, types::Vector{Any}, limit::Int, ops::Union{Nothing,Vector{Operand}}=nothing)
    contains(types, Union{}) && return true
    f = types[1]
    found_by_dispatch(f) || return false
    sig = Tuple{types...}
    r = findall(sig, method_table(K.interp); limit)
    r === nothing && return false
    isempty(r.matches) && evidence!(K, Lookup(sig, nothing, r.valid_worlds))
    for match in r.matches
        evidence!(K, Lookup(sig, (match::MethodMatch).method, r.valid_worlds))
        surely_matched(sig, match::MethodMatch) || return false
        push!(found, FnKey(specialize_method(match::MethodMatch), ops === nothing ? () : constants(ops, match.method)))
    end
    return true
end

# Adds all methods of something that is given to somebody who may call it
function reached_as_operand!(K::Kernel, found::Vector{FnKey}, @nospecialize(t))
    f = singleton_type(t)
    f isa Union{Builtin,IntrinsicFunction} && return f isa IntrinsicFunction ? quiet_intrinsic(f) : contains(QUIET_BUILTINS, f)
    for u in uniontypes(widenconst(t))
        reached_case!(K, found, Any[u, Vararg{Any}], MAX_REACHED) || return false
    end
    return true
end

# At most so many methods of a call matter for inference. For keyword arguments it asks the function that is called, and not `Core.kwcall`
function methods_limit(K::Kernel, m::Method, types::Vector{Any})
    f = types[1] === typeof(Core.kwcall) && length(types) >= 3 ? types[3] : types[1]
    limit = Compiler.get_max_methods_for_module(m.module)
    return max(Compiler.get_max_methods(K.interp, singleton_type(f)), limit === nothing ? 0 : limit, 16)
end

function inferred_matches(K::Kernel, m::Method, types::Vector{Any})
    r = findall(Tuple{types...}, method_table(K.interp); limit=methods_limit(K, m, types))
    return r === nothing ? Any[] : r.matches
end

# The types with which a method is found are an intersection too
surely_matched(@nospecialize(sig), match::MethodMatch) = match.spec_types === sig || meets(sig, match.method.sig, match.spec_types)

function has_instance(mis::Vector{MethodInstance}, mi::MethodInstance)
    for x in mis
        x === mi && return true
    end
    return false
end

# Adds the instance for which the compiler makes code, if it is another one than `mi`
function add_widened!(todo::Vector{MethodInstance}, mi::MethodInstance)
    m, types = mi.def::Method, unwrap_unionall(mi.specTypes)::DataType
    sig = get_compileable_sig(m, mi.specTypes, mi.sparam_vals)
    (sig === nothing || sig === mi.specTypes) && return nothing
    from, to = types.parameters, unwrap_unionall(sig).parameters
    for i = 1:length(from)
        # `Core.Typeof(Union{})` is `Core.TypeofBottom`, and inference does not know this
        from[i] === Core.TypeofBottom && !(i <= length(to) && to[i] === Core.TypeofBottom) && return "an argument is `Union{}`, and the compiler makes one code for all types"
    end
    wide = specialize_method(m, sig, Base.typeintersect_env(sig, m.sig)[2]::SimpleVector)
    has_instance(todo, wide) || push!(todo, wide)
    return nothing
end

# If a method calls itself with types that are not simple enough, inference replaces them by larger ones to come to an end, and the type that it has for the result of the call
# is that for the larger ones. In these, a type may be one that is not known exactly, as above. So this is refused, in all code that was looked at. Returns a method, or `nothing`
function growing_recursion(K::Kernel)
    L = K.ledger::Ledger
    calls = copy(K.calls)
    for fn in L.order, t in fn.tickets
        t.kind === T_BODY || t.kind === T_ROW || t.kind === T_TRUSTED || continue
        push!(calls, (fn.key.mi, (t.callee::FnKey).mi))
    end
    number, mis, edges = IdDict{MethodInstance,Int}(), MethodInstance[], Vector{Int}[]
    count = IdDict{Method,Int}()
    function number_of(mi::MethodInstance)
        n = get(number, mi, 0)
        n == 0 || return n
        push!(mis, mi); push!(edges, Int[])
        count[mi.def::Method] = get(count, mi.def::Method, 0) + 1
        return number[mi] = length(mis)
    end
    for (a, b) in calls
        i, j = number_of(a), number_of(b)
        j in edges[i] || push!(edges[i], j)
    end
    for i = 1:length(mis)
        m = mis[i].def::Method
        count[m]::Int > 1 || continue
        reached, todo = falses(length(mis)), Int[i]
        while !isempty(todo)
            from = pop!(todo)
            for k in edges[from]
                # If the method does not call itself directly, inference may compare with the types of the method instead of those of the call before
                mis[k].def === m && mis[k] !== mis[i] && (is_larger(m, mis[i].specTypes, mis[k].specTypes) || mis[from].def !== m && is_larger(m, m.sig, mis[k].specTypes, m.sig)) && return m
                reached[k] && continue
                reached[k] = true
                push!(todo, k)
            end
        end
    end
    return nothing
end

# Would inference replace the types `to` in a call below one with the types `from`? With less to compare, it only does it more often
function is_larger(m::Method, @nospecialize(from), @nospecialize(to), @nospecialize(source)=Union{})
    from === to && return false
    return limit_type_size(to, from, source, InferenceParams().tuple_complexity_limit_depth, length(unwrap_unionall(m.sig).parameters) + 1) !== to
end

###############
# The program #
###############

function check(world::UInt, mi::MethodInstance, table::RowTable=ROW_TABLE[])
    try
        return check_program(world, mi, table)
    catch e
        e isa InterruptException && rethrow()
        L = Ledger(world, FnKey(mi), table)
        push!(L.refusals, refusal(0, :internal, str("an exception in the kernel: ", typeof(e))))
        push!(add_fn!(L, L.entry, nothing).refusals, refusal(0, :internal))
        return L
    end
end

function check_program(world::UInt, mi::MethodInstance, table::RowTable)
    K = Kernel(world, table)
    key = FnKey(mi)
    L = K.ledger = Ledger(world, key, table)
    JLOptions().check_bounds == 2 && push!(L.refusals, refusal(0, :setup, "`--check-bounds=no`"))
    (JLOptions().compile_enabled == 0 || JLOptions().compile_enabled == 3) &&
        push!(L.refusals, refusal(0, :setup, JLOptions().compile_enabled == 0 ? "`--compile=no`" : "`--compile=min`"))
    r = mi.def isa Method ? readable(mi.def) : refusal(0, :not_readable, NOT_READABLE_NO_SOURCE)
    r === nothing && (r = add_body!(K, key))
    if r === nothing
        # with these types the body would not be read as it runs
        for t in (unwrap_unionall(mi.specTypes)::DataType).parameters
            t !== Type && t !== Core.AnyType && is_vague_type(t) && (r = refusal(0, :not_concrete, VAGUE_TYPE))
        end
    end
    if r isa Refusal
        push!(add_fn!(L, key, nothing).refusals, r)
        return L
    end
    done = 0
    while done < length(L.order)
        done += 1
        fn = L.order[done]
        for idx = 1:length((fn.ir::IRCode).stmts)
            r = authorize!(K, fn, idx)
            if r isa Refusal
                push!(fn.refusals, r)
                if r.phrase === :too_large
                    push!(L.refusals, r)
                    return L
                end
            else
                append!(fn.tickets, r)
            end
        end
        for t in (fn.ir::IRCode).argtypes
            holds_pointer(t) && (push!(fn.refusals, refusal(0, :operand, A_POINTER)); break)
        end
        # also where inference found that a statement is never reached
        if isempty(fn.refusals)
            for flag in _uncompressed_ir(fn.key.mi.def::Method).ssaflags
                flag & IR_FLAG_INBOUNDS == 0 || (push!(fn.refusals, refusal_inbounds(fn, 0)); break)
            end
        end
    end
    if !refused(L)
        m = growing_recursion(K)
        m === nothing || push!(L.refusals, refusal(0, :native, str("a method calls itself with types that grow, or that are not simple: ", name_of(m))))
    end
    return L
end

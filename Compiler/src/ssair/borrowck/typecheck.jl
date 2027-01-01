# The type checker: a third look at the program, which does not believe inference.
#
# The gate and the audit read code after inference: each statement has a type, and branches that inference takes for dead are gone. Inference is large, and it is wrong
# in some known ways, and so perhaps in others. This file takes all that as a CLAIM. It finds nothing out by itself, but tests with a small number of rules, for one
# statement at a time, that the claimed type follows from the claimed types of the operands, and it goes through the source of the method, as lowering made it, in step with the
# code, to see that each statement that can run is there, with the right operands. Since each step keeps the claims true, they hold for the whole run of a program, also
# for loops and recursion: an error would have to have a first statement where it happens, and there a rule was tested.
#
# What it relies on: `<:` and `isa`, the method lookup of the runtime, the field types of concrete types, that builtin functions and intrinsic functions do what the
# rules below say, and that C functions return what is declared, and that a `T` is read from a `Ptr{T}`. It does not use `typeintersect` for a type, and no tfunc, effect or call of abstract interpretation. (Inference is
# run, to have the claims.)
#
# The types here are those of the inference lattice, of which only these have a meaning: a type, `Const(x)` for exactly `x`, and `PartialStruct` for an object whose fields are known
# better than its type says. If a claim is more exact than what a rule shows, a less exact one takes its place (`widenconst`, then `Any`), and everything that relies on it is tested again.
# So what comes out are types that are confirmed, and the audit goes on with these, and not with those of inference.

using Base: morespecific, type_parameter, isvatuple, uniontypes
using ..Compiler: MethodLookupResult, PartialStruct, basic_blocks_starts, datatype_min_ninitialized, find_free_typevars, findall, ignorelimited, isa_compileable_sig, sptypes_from_meth_instance, validate_sparams

const TYPECHECK_MAX_NODES = 3000
const TYPECHECK_MAX_METHODS = 2000
const TYPECHECK_LAYOUT = Any[typeof(isprimitivetype), typeof(isbitstype), typeof(isconcretetype), typeof(Base.allocatedinline), typeof(Base.datatype_alignment), typeof(Base.aligned_sizeof),
    typeof(Base.datatype_layoutsize), typeof(Base.datatype_arrayelem)]

# An object of which some fields are known better than its type says, and will not change. Two of them are `===` if they mean the same
struct KnownFields
    type::Any
    fields::Tuple
end

# Code that is checked: a method for some types, and arguments of which more is known than their type. With `native`, the claims are those of the interpreter that makes native code
struct TypeKey
    mi::MethodInstance
    known::Tuple            # pairs of a position and a `Const` or `KnownFields`, with increasing positions
    native::Bool
end

struct TypeUndefined end    # stands for a variable or type parameter that has no value

# What a rule knows about an object: its type, and the type of each field, which are all defined
struct TypeParts
    type::Any
    fields::Vector{Any}
end

mutable struct TypeNode
    const key::TypeKey
    const src::Union{Nothing,CodeInfo}      # the source, as lowering made it
    const ir::Union{Nothing,IRCode}         # the code with the claims
    const reads::Union{Nothing,Vector{Any}} # what inference took for the type of each variable that a statement of the source reads, for native code
    const args::Vector{Any}
    const types::Vector{Any}                # what is believed of each statement: at first the claim
    const reached::BitSet                   # the blocks that were found by going through the source
    const open::BitSet                      # the calls of which it is not known what they run
    const entering::BitSet                  # the upsilon nodes whose value is the last one when a statement of a `try` throws, as far as this is found
    const callers::IdSet{TypeNode}
    const inlined::Bool                     # native code that can only run as a part of its callers
    ret::Any                                # what each `return` gives
    fault::String                           # why nothing is known about this code, or ""
    queued::Bool
    changed::Bool                           # is `typecheck_form` to be asked (again)?
end

# Inference as the compiler does it, for the claims about native code. What it finds is not stored for the compiler, so that a check has no effect on what comes after it. The compiler also
# runs a function to get its result, if it knows the arguments and that there are no effects. This must not be done with a program that is not checked yet, so here this is only done with methods
# of Julia. Otherwise the constants are only propagated, but always, and `known` has the calls of which the compiler can know more
struct CompiledInterpreter <: AbstractInterpreter
    seen::Vector{Tuple{MethodInstance,Vector{Any},IRCode,Vector{Any}}}  # each body that it was done with, the types of the arguments, and `reads`
    reads::IdDict{InferenceResult,Vector{Any}}  # for each body and each statement of its source: pairs of a variable that it reads, and its type
    world::UInt
    method_table::CachedMethodTable{InternalMethodTable}
    inf_cache::InferenceCache
    codes::IdDict{MethodInstance,CodeInstance}
    inf_params::InferenceParams
    opt_params::OptimizationParams
    known::Evaluated
end
CompiledInterpreter(world::UInt) = CompiledInterpreter(Tuple{MethodInstance,Vector{Any},IRCode,Vector{Any}}[], IdDict{InferenceResult,Vector{Any}}(), world, CachedMethodTable(InternalMethodTable(world)), InferenceCache(), IdDict{MethodInstance,CodeInstance}(),
    InferenceParams(), OptimizationParams(), Evaluated())
Compiler.InferenceParams(interp::CompiledInterpreter) = interp.inf_params
Compiler.OptimizationParams(interp::CompiledInterpreter) = interp.opt_params
Compiler.get_inference_world(interp::CompiledInterpreter) = interp.world
Compiler.get_inference_cache(interp::CompiledInterpreter) = interp.inf_cache
Compiler.cache_owner(::CompiledInterpreter) = :borrowck_compiled
Compiler.method_table(interp::CompiledInterpreter) = interp.method_table
Compiler.const_prop_methodinstance_heuristic(::CompiledInterpreter, ::Union{InferenceResult,Nothing}, ::MethodInstance, ::ArgInfo, ::AbsIntState) = true
Compiler._concrete_eval_eligible(interp::CompiledInterpreter, @nospecialize(f), effects::Effects, proof::Union{Nothing,InferenceProof}, arginfo::ArgInfo, sv::AbsIntState) =
    may_evaluate(interp, interp.known, f, effects, proof, arginfo, sv)
Compiler.abstract_call_method_with_const_args(interp::CompiledInterpreter, result::MethodCallResult, @nospecialize(f), arginfo::ArgInfo, si::StmtInfo, match::MethodMatch, sv::AbsIntState,
    invokecall::Union{Nothing,InvokeCall}=nothing) = known_result(interp, interp.known, result, f, arginfo, si, match, sv, invokecall)
# What the compiler finds in optimised code is only compared, and the code for these constants is inferred as well, so that it is looked at. This runs nothing
function Compiler.semi_concrete_eval_call(interp::CompiledInterpreter, mi::MethodInstance, result::MethodCallResult, arginfo::ArgInfo, sv::AbsIntState)
    r = invoke(Compiler.semi_concrete_eval_call, Tuple{AbstractInterpreter,MethodInstance,MethodCallResult,ArgInfo,AbsIntState}, interp, mi, result, arginfo, sv)
    (r === nothing || sv isa IRInterpretationState) && return r
    interp.known.semi = r.rt
    return nothing
end
Compiler.code_cache(interp::CompiledInterpreter) = BckCodeCache(interp.codes, InternalCodeCache(nothing, WorldRange(interp.world)))
Compiler.code_cache(interp::CompiledInterpreter, wr::WorldRange) = BckCodeCache(interp.codes, InternalCodeCache(nothing, wr))

# The compiler makes code of what is inferred on the way, too: of a method that was called, perhaps in the middle of a recursion or with constants as arguments. So this keeps all of it
function Compiler.optimize(interp::CompiledInterpreter, opt::OptimizationState{CompiledInterpreter}, caller::InferenceResult)
    if opt.linfo.def isa Method
        own = OptimizationState(opt.linfo, copy(opt.src), nothing, copy(opt.stmt_info), opt.mod, opt.sptypes, copy(opt.slottypes), opt.inlining, copy(opt.cfg), copy(opt.unreachable),
            copy(opt.bb_states), opt.insert_coverage)
        push!(interp.seen, (opt.linfo, copy(caller.argtypes), typecheck_passes(own), get(() -> Any[], interp.reads, caller)))
    end
    return invoke(Compiler.optimize, Tuple{AbstractInterpreter,OptimizationState{CompiledInterpreter},InferenceResult}, interp, opt, caller)
end
# Inference works with the types that variables have at a statement: it infers the methods that are called for these. In the code with values instead of variables they are not all there, as
# `y = x` only is another name for a value. So they are written down here, and `typecheck_reads!` tests them
function Compiler.abstract_eval_basic_statement(interp::CompiledInterpreter, @nospecialize(stmt), sstate::StatementState, sv::InferenceState, result::Union{Nothing,Future{RTEffects}})
    if sstate.vtypes !== nothing
        reads = get!(() -> Any[nothing for _ in sv.src.code], interp.reads, sv.result)
        found = Tuple{Int,Any}[]
        typecheck_find_reads!(found, isexpr(stmt, :(=)) ? stmt.args[2] : stmt, sstate.vtypes)
        reads[sv.currpc] = found
    end
    return invoke(Compiler.abstract_eval_basic_statement, Tuple{AbstractInterpreter,Any,StatementState,InferenceState,Union{Nothing,Future{RTEffects}}}, interp, stmt, sstate, sv, result)
end
function typecheck_find_reads!(found::Vector{Tuple{Int,Any}}, @nospecialize(x), vars::VarTable)
    if x isa SlotNumber
        t = widenslotwrapper(ignorelimited(vars[x.id].typ))
        push!(found, (x.id, t isa Union{Type,Const,PartialStruct} ? t : widenconst(t)))
    elseif x isa Expr && x.head !== :isdefined && x.head !== :meta
        for y in x.args
            typecheck_find_reads!(found, y, vars)
        end
    end
    return nothing
end
# The code with the types of inference, before anything is made faster
function typecheck_passes(opt::OptimizationState)
    ir = run_passes_ipo_safe(opt.src, opt, "CC: SLOT2REG")
    flags = ir.stmts.flag
    for i = 1:length(flags)
        flags[i] &= ~IR_FLAGS_REMOVABLE
    end
    return compact!(ir)
end

mutable struct TypeCheck
    const world::UInt
    const interp::KernelInterpreter
    const compiled::CompiledInterpreter
    const given::IdDict{TypeKey,Tuple{IRCode,Union{Nothing,Vector{Any}}}}   # code that is not to be inferred again, with `reads`: that of the ledger
    const nodes::IdDict{TypeKey,TypeNode}
    const order::Vector{TypeNode}
    const todo::Vector{TypeNode}
    const globals::IdDict{Tuple{Module,Symbol},Any}
    max::Int                                # so many nodes. A test sets it
end
TypeCheck(world::UInt, interp::KernelInterpreter) = TypeCheck(world, interp, CompiledInterpreter(world), IdDict{TypeKey,Tuple{IRCode,Union{Nothing,Vector{Any}}}}(), IdDict{TypeKey,TypeNode}(), TypeNode[], TypeNode[],
    IdDict{Tuple{Module,Symbol},Any}(), TYPECHECK_MAX_NODES)

#########
# Types #
#########

# The only value of this type, as a `Const`, or `nothing`
function typecheck_const(@nospecialize(t))
    t isa Const && return t
    # (nothing but `Union{}` is a subtype of `Union{}`, so no other object is equal to it)
    (t === Core.TypeofBottom || t === Type{Union{}}) && return Const(Union{})
    only_type(t) && return Const(type_parameter(t))
    t isa DataType && Base.issingletontype(t) && Base.isdefined(t, :instance) && typecheck_plain(t) && return Const(t.instance)
    return nothing
end

# Is there only one object for this type? `Vector{Tuple{Integer}}` and `Vector{Tuple{S} where S<:Integer}` are the same type, but may be two objects, and then `typeof(x)` can be either
function typecheck_plain(@nospecialize(t))
    t === Union{} && return true
    t isa DataType || return !(t isa Type || t isa TypeVar || t isa TypeofVararg)
    for p in t.parameters
        typecheck_plain(p) || return false
    end
    return true
end

typecheck_widen(@nospecialize(t)) = t isa Type ? t : t isa TypeParts ? t.type : t isa PartialStruct ? t.typ : widenconst(t)

# The types of all fields of an object, if there is one with this type for each of them, and all are defined. Fields of mutable objects can change, unless they are `const`
function typecheck_fields(@nospecialize(t))
    if t isa TypeParts
        return !isempty(t.fields) && isvarargtype(t.fields[end]) ? nothing : t.fields
    end
    if t isa PartialStruct
        for u in Base.getproperty(t, :undefs)
            u === false || return nothing
        end
        for f in t.fields
            isvarargtype(f) && return nothing
        end
        return t.fields
    end
    if t isa Const
        x = t.val
        (x isa Type || ismutabletype(typeof(x)) || isprimitivetype(typeof(x))) && return nothing
        out = Any[]
        for i = 1:nfields(x)
            isfieldatomic(typeof(x), i) && return nothing
            isdefined(x, i) || return nothing
            push!(out, Const(getfield(x, i)))
        end
        return out
    end
    t isa DataType || return nothing
    if t.name === Tuple.name
        (isvatuple(t) || Base.has_free_typevars(t)) && return nothing
        return Any[p for p in t.parameters]
    end
    isconcretetype(t) && !(t <: Type) && !isprimitivetype(t) && datatype_min_ninitialized(t) == fieldcount(t) || return nothing
    return Any[fieldtype(t, i) for i = 1:fieldcount(t)]
end

# Is each value of `a` one of `b`?
function typecheck_le(@nospecialize(a), @nospecialize(b))
    (a === b || a === Union{} || b === Any) && return true
    c = typecheck_const(a)
    b isa Const && return c !== nothing && c.val === b.val
    if b isa PartialStruct
        typecheck_le(typecheck_widen(a), b.typ) || return false
        xs, ys, undefs = typecheck_fields(a), b.fields, Base.getproperty(b, :undefs)
        a isa TypeParts && xs === nothing && (xs = a.fields)    # the arguments `x...`, of which there can be more
        xs === nothing && return false
        length(xs) == length(ys) == length(undefs) || return false
        for i = 1:length(ys)
            undefs[i] === true && return false
            if isvarargtype(ys[i]) || isvarargtype(xs[i])
                isvarargtype(ys[i]) && isvarargtype(xs[i]) && i == length(ys) && Base.isdefined(xs[i], :T) && Tuple{xs[i]} <: Tuple{ys[i]} || return false
                continue
            end
            typecheck_le(xs[i], ys[i]) || return false
        end
        return true
    end
    b isa Type || return false
    c === nothing || return c.val isa b
    return typecheck_widen(a) <: b
end

function typecheck_join(@nospecialize(a), @nospecialize(b))
    typecheck_le(a, b) && return b
    typecheck_le(b, a) && return a
    return Union{typecheck_widen(a), typecheck_widen(b)}
end

# Is a value of the type `t` in `T` exactly if `t <: T`? So for a concrete type, but not for the types of types: `Int` is a `DataType` and a `Type{Int}`
function typecheck_exact(@nospecialize(t))
    t isa DataType && isconcretetype(t) && !(t <: Type) || return false
    t.name === Tuple.name || return true
    for p in t.parameters
        typecheck_exact(p) || return false
    end
    return true
end

# Are the values of `t`, which is not a `Union`, in `T`? `nothing` if this is not known, or not the same for all
function typecheck_in(@nospecialize(t), @nospecialize(T))
    c = typecheck_const(t)
    c === nothing || return c.val isa T
    t <: T && return true
    return typecheck_exact(t) ? false : nothing
end

# What is left of `t` if it is known that `x isa T` is `yes`. Each member of a `Union` is there or not
function typecheck_narrow(@nospecialize(t), @nospecialize(T), yes::Bool)
    r, all = Union{}, true
    for u in pieces(typecheck_widen(t))
        is = typecheck_in(u, T)
        is === !yes ? (all = false) : (r = Union{r, u})
    end
    return all ? t : r
end

# A tuple with these elements. Its type has the types of the elements: `(Int, 1)` is a `Tuple{DataType,Int}`
function typecheck_tuple(xs::Vector{Any})
    ps, known, all = Any[], false, Any[]
    for x in xs
        x === Union{} && return Union{}
        if isvarargtype(x)
            x === xs[end] && !Base.has_free_typevars(x) || return Tuple
            return known ? TypeParts(Tuple{ps..., x}, xs) : Tuple{ps..., x}
        end
        c = typecheck_const(x)
        push!(ps, c === nothing ? typecheck_widen(x) : typeof(c.val))
        c === nothing || push!(all, c.val)
        known |= !(x isa Type) || c !== nothing && c.val isa Type
    end
    length(all) == length(xs) && return Const(Core.tuple(all...))
    T = Tuple{ps...}
    return known ? TypeParts(T, xs) : T
end

#########
# Code  #
#########

# Is the type parameter `i` of this method known, and defined? The runtime takes it from the instance. It has to be a value with which the signature has the types of the call
# In code for more types than those of one call it has to be the same for all of them, as `T` is for an argument `::Type{T}` that is always the same type
function typecheck_parameter(mi::MethodInstance, i::Int)
    vals = mi.sparam_vals
    m = mi.def::Method
    1 <= i <= length(vals) && (isdispatchtuple(mi.specTypes) || typecheck_named(mi, i)) || return nothing
    s = m.sig
    isdispatchtuple(mi.specTypes) && vals[i] isa TypeVar && return Const(TypeUndefined())   # it has no value
    for x in vals
        (x isa SimpleVector || x isa TypeVar || x isa Type && Base.has_free_typevars(x)) && return nothing
        s isa UnionAll || return nothing
        typecheck_bound(x, s.var) || return nothing
        s = s{x}
    end
    !(s isa UnionAll) && mi.specTypes <: s || return nothing
    return Const(vals[i])
end
# If the compiler infers a method for these types on the way, can it run only as a part of its caller? The compiler makes no code of its own for them, or makes no direct call of it since a
# type parameter is not known. (The code to which a dynamic call can come is looked for by `typecheck_native!`.) As a part of the caller the type parameters are computed, and are those of the call
typecheck_inlined(mi::MethodInstance) = !isdispatchtuple(mi.specTypes) && (!isa_compileable_sig(mi) || !validate_sparams(mi.sparam_vals))
# What is known of `T` in such code: for an argument `x::T` it is the type of `x`
function typecheck_below(mi::MethodInstance, i::Int)
    s = (mi.def::Method).sig
    for _ = 1:(i - 1)
        s = (s::UnionAll).body
    end
    v = (s::UnionAll).var
    ps, ts = unwrap_unionall(s).parameters, unwrap_unionall(mi.specTypes).parameters
    # With `Vector{T}` somewhere else, `T` can be a larger type than that of `x`
    for p in ps
        p === v || typecheck_names(p, v) && return Any
    end
    u = (mi.def::Method).sig
    while u isa UnionAll
        (typecheck_names(u.var.lb, v) || typecheck_names(u.var.ub, v)) && return Any
        u = u.body
    end
    for k = 1:min(length(ps), length(ts))
        (isvarargtype(ps[k]) || isvarargtype(ts[k])) && break
        ps[k] === v && !Base.has_free_typevars(ts[k]) && return Type{T} where T<:ts[k]
    end
    return Any
end
function typecheck_names(@nospecialize(t), v::TypeVar)
    isvarargtype(t) && return Base.isdefined(t, :T) && typecheck_names(t.T, v) || Base.isdefined(t, :N) && t.N === v
    t === v && return true
    Base.has_free_typevars(t) || return false
    for w in find_free_typevars(t)
        w === v && return true
    end
    return false
end
function typecheck_named(mi::MethodInstance, i::Int)
    s = (mi.def::Method).sig
    for _ = 1:(i - 1)
        s isa UnionAll || return false
        s = s.body
    end
    s isa UnionAll || return false
    ps, ts = unwrap_unionall(s).parameters, unwrap_unionall(mi.specTypes).parameters
    for k = 1:min(length(ps), length(ts))
        p = isvarargtype(ps[k]) && Base.isdefined(ps[k], :T) ? ps[k].T : ps[k]
        # `x::T` for an `x` that has this type itself, and `T` stands for nothing else
        c = typecheck_const(ts[k])
        T = c === nothing ? ts[k] : typeof(c.val)
        p === s.var && T === mi.sparam_vals[i] && isconcretetype(T) && typecheck_plain(T) && return true
        (isvarargtype(ps[k]) || isvarargtype(ts[k])) && return false
        Base.isTypeEq(ps[k]) && type_parameter(ps[k]) === s.var || continue
        c !== nothing && c.val === mi.sparam_vals[i] && return true
    end
    # the same for `::Type{Pair{A,B}}`, for an argument that is always the same type
    for k = 1:min(length(ps), length(ts))
        (isvarargtype(ps[k]) || isvarargtype(ts[k])) && return false
        c = typecheck_const(ts[k])
        c !== nothing && c.val isa DataType && Base.isTypeEq(ps[k]) || continue
        P = type_parameter(ps[k])
        P isa DataType && P.name === c.val.name && length(P.parameters) == length(c.val.parameters) || continue
        for j = 1:length(P.parameters)
            P.parameters[j] === s.var && c.val.parameters[j] === mi.sparam_vals[i] && return true
        end
    end
    return false
end
function typecheck_bound(@nospecialize(x), v::TypeVar)
    x isa Type || return v.lb === Union{} && v.ub === Any
    return (Base.has_free_typevars(v.lb) || v.lb <: x) && (Base.has_free_typevars(v.ub) || x <: v.ub)
end

# What can stand in a `TypeKey` for an argument, or `nothing` if nothing more is known than its type
function typecheck_pack(@nospecialize(t))
    t isa Const && return typecheck_const(typecheck_widen(t)) === nothing ? t : nothing
    t isa Union{PartialStruct,TypeParts} || return nothing
    T, fields = typecheck_widen(t), typecheck_fields(t)
    fields === nothing && return nothing
    out = Any[]
    for (i, f) in enumerate(fields)
        if ismutabletype(T) && !isconst(T, i)
            # another value can come in at any time
            push!(out, fieldtype(T, i))
            continue
        end
        x = f isa Const ? f : typecheck_pack(f)
        push!(out, x === nothing ? typecheck_widen(f) : x)
    end
    return KnownFields(T, (out...,))
end
function typecheck_unpack(@nospecialize(x))
    x isa KnownFields || return x
    fields = Any[]
    for f in x.fields
        push!(fields, typecheck_unpack(f))
    end
    return PartialStruct(Compiler.fallback_lattice, x.type, Union{Nothing,Bool}[false for _ in fields], fields)
end

function typecheck_arguments(key::TypeKey)
    mi = key.mi
    m = mi.def::Method
    ps = Any[]
    sig = unwrap_unionall(mi.specTypes)::DataType
    for p in sig.parameters
        push!(ps, isvarargtype(p) ? p : Base.rewrap_unionall(p, mi.specTypes))
    end
    n = Int(m.nargs)
    args = Any[]
    for i = 1:(m.isva ? n - 1 : n)
        # (the signature for more types can end with `T...`)
        p = i <= length(ps) ? ps[i] : isempty(ps) ? Any : ps[end]
        push!(args, !isvarargtype(p) ? p : Base.isdefined(p, :T) && !Base.has_free_typevars(p) ? p.T : Any)
    end
    m.isva && append!(args, length(ps) < n && !isempty(ps) && isvarargtype(ps[end]) ? Any[ps[end]] : Any[ps[i] for i = n:length(ps)])
    for i = 1:nfields(key.known)
        k, x = Core.getfield(key.known, i)
        x = typecheck_unpack(x)
        (1 <= k <= length(args) && !isvarargtype(args[k]) && typecheck_le(x, args[k])) || throw(ArgumentError("an argument of another type"))
        args[k] = x
    end
    if m.isva
        rest = args[n:end]
        resize!(args, n - 1)
        push!(args, typecheck_tuple(rest))
    end
    return args
end

# Inference, for its claims. Nothing that it says is believed, so there is no test here
function typecheck_infer(tc::TypeCheck, key::TypeKey)
    given = get(tc.given, key, nothing)
    given === nothing || return given
    try
        key.native && return typecheck_convert(tc.compiled, key)
        return typecheck_convert(tc.interp, key)
    catch e
        e isa InterruptException && rethrow()
        return nothing, nothing
    end
end
# The code, and `reads` for native code
function typecheck_convert(interp::AbstractInterpreter, key::TypeKey)
    base = InferenceResult(key.mi)
    if key.known === ()
        frame = InferenceState(base, :no, interp)
    else
        argtypes = copy(base.argtypes)
        overridden = falses(length(argtypes))
        for i = 1:nfields(key.known)
            k, x = Core.getfield(key.known, i)
            argtypes[k] = typecheck_unpack(x)
            overridden[k] = true
        end
        frame = InferenceState(InferenceResult(key.mi, argtypes, overridden), :no, interp)
    end
    frame === nothing && return nothing, nothing
    typeinf(interp, frame)
    Compiler.is_inferred(frame) || return nothing, nothing
    return typecheck_passes(OptimizationState(frame, interp)), interp isa CompiledInterpreter ? get(() -> Any[], interp.reads, frame.result) : nothing
end

function typecheck_node!(tc::TypeCheck, key::TypeKey)
    known = get(tc.nodes, key, nothing)
    known === nothing || return known
    nd = typecheck_new_node!(tc, key, nothing, nothing, nothing)
    tc.nodes[key] = nd
    return nd
end
# `code`, `reads` and `given` are the code, the types of variables, and the types of the arguments, if they are not to be looked for
function typecheck_new_node!(tc::TypeCheck, key::TypeKey, code::Union{Nothing,IRCode}, reads::Union{Nothing,Vector{Any}}, given::Union{Nothing,Vector{Any}})
    m = key.mi.def::Method
    fault, src, ir, args, types = "", nothing, nothing, Any[], Any[]
    if length(tc.order) >= tc.max
        fault = "too much code"
    elseif Base.isdefined(m, :generator) || !Base.isdefined(m, :source) || !(m.source isa Union{String,CodeInfo})
        fault = "it has no source"
    else
        src = _uncompressed_ir(m)
        ir, reads = code === nothing ? typecheck_infer(tc, key) : (code, reads)
        ir === nothing && (fault = "there is no code")
    end
    if ir !== nothing
        args = given === nothing ? typecheck_arguments(key) : given
        length(ir.new_nodes.stmts) == 0 && length(ir.argtypes) == length(args) || (fault = "the code has another form")
        for i = 1:min(length(args), length(ir.argtypes))
            typecheck_le(args[i], ir.argtypes[i]) || (fault = str("argument ", i, " has not the type that it is said to have"))
        end
        for i = 1:length(ir.stmts)
            stmt, t = ir.stmts.stmt[i], ir.stmts.type[i]
            push!(types, stmt === nothing ? Const(nothing) : t isa Type || t isa Const || t isa PartialStruct ? t : widenconst(t))
        end
    end
    nd = TypeNode(key, src, ir, reads, args, types, BitSet(), BitSet(), BitSet(), IdSet{TypeNode}(), given !== nothing && typecheck_inlined(key.mi), Union{}, fault, true, true)
    isempty(fault) ? (nd.ret = typecheck_returns(tc, nd)) : (nd.ret = Any)
    push!(tc.order, nd)
    isempty(fault) && push!(tc.todo, nd)
    return nd
end

function typecheck_returns(tc::TypeCheck, nd::TypeNode)
    r = Union{}
    for i = 1:length(nd.types)
        stmt = (nd.ir::IRCode).stmts.stmt[i]
        stmt isa ReturnNode && isdefined(stmt, :val) && (r = typecheck_join(typecheck_operand(tc, nd, stmt.val), r))
    end
    return r
end

# Goes on until each claim that is left follows from the others
function typecheck_solve!(tc::TypeCheck)
    more = true
    while more
        while !isempty(tc.todo)
            nd = pop!(tc.todo)
            nd.queued = false
            isempty(nd.fault) && typecheck_types!(tc, nd)
        end
        more = false
        i = 0
        while (i += 1) <= length(tc.order)
            nd = tc.order[i]
            isempty(nd.fault) && nd.changed || continue
            nd.changed = false
            seen = length(nd.entering)
            why = typecheck_form(tc, nd)
            if isempty(why)
                length(nd.entering) == seen && continue
                push!(tc.todo, nd)
                more = true
                continue
            end
            nd.fault = why
            typecheck_returns!(tc, nd, Any)
            more = true
        end
    end
    return nothing
end

function typecheck_returns!(tc::TypeCheck, nd::TypeNode, @nospecialize(r))
    typecheck_le(r, nd.ret) && return nothing
    nd.ret = r
    for c in nd.callers
        c.queued && continue
        c.queued = true
        push!(tc.todo, c)
    end
    return nothing
end

function typecheck_types!(tc::TypeCheck, nd::TypeNode)
    ir = nd.ir::IRCode
    more = true
    while more
        more = false
        for i = 1:length(nd.types)
            nd.types[i] === Any && !isexpr(ir.stmts.stmt[i], :call) && continue     # (a call also says what else is to be tested)
            t = typecheck_statement(tc, nd, i, ir.stmts.stmt[i])
            now = nd.types[i]
            typecheck_le(t, now) && continue
            wide = typecheck_widen(now)
            nd.types[i] = wide !== now && typecheck_le(t, wide) ? wide : Any
            nd.changed = more = true
        end
    end
    typecheck_returns!(tc, nd, typecheck_returns(tc, nd))
    return nothing
end

#########
# Rules #
#########

# A global counts only if it is constant in the world of the check. This asks the runtime
function typecheck_global(tc::TypeCheck, mod::Module, name::Symbol)
    return get!(tc.globals, (mod, name)) do
        x = Core.invoke_in_world(tc.world, account_binding, GlobalRef(mod, name))
        x isa SimpleVector ? Const(x[1]) : Any
    end
end

function typecheck_operand(tc::TypeCheck, nd::TypeNode, @nospecialize(x))
    x isa SSAValue && return 1 <= x.id <= length(nd.types) ? nd.types[x.id] : Any
    x isa Argument && return 1 <= x.n <= length(nd.args) ? nd.args[x.n] : Any
    x isa QuoteNode && return Const(x.value)
    x isa GlobalRef && return typecheck_global(tc, x.mod, x.name)
    if x isa Expr
        x.head === :boundscheck && return Bool
        if x.head === :static_parameter
            t = typecheck_parameter(nd.key.mi, x.args[1]::Int)
            t === nothing && return nd.inlined ? typecheck_below(nd.key.mi, x.args[1]::Int) : Any
            return t.val === TypeUndefined() ? Union{} : t
        end
        return Any
    end
    return Const(x)
end

# What a statement gives. `Any` if there is no rule
function typecheck_statement(tc::TypeCheck, nd::TypeNode, i::Int, @nospecialize(stmt))
    if stmt isa PhiNode || stmt isa PhiCNode
        r = Union{}
        b = typecheck_block_of(nd.ir::IRCode, i)
        stmt isa PhiCNode && !typecheck_upsilons(nd.ir::IRCode, stmt) && return Any
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) || continue
            stmt isa PhiCNode && !(stmt.values[k].id in nd.entering) && continue
            t = typecheck_way(tc, nd, stmt.values[k], nd.types[i], stmt isa PhiNode ? Int(stmt.edges[k]) : 0, b)
            typecheck_le(t, nd.types[i]) || (r = typecheck_join(t, r))
        end
        return r
    elseif stmt isa PiNode
        b = typecheck_block_of(nd.ir::IRCode, i)
        return typecheck_way(tc, nd, stmt.val, nd.types[i], typecheck_only_way(nd.ir::IRCode, b), b)
    elseif stmt isa UpsilonNode
        return isdefined(stmt, :val) ? typecheck_operand(tc, nd, stmt.val) : Union{}
    elseif stmt isa GotoNode || stmt isa GotoIfNot || stmt isa ReturnNode || stmt isa EnterNode
        return Union{}      # it has no value
    elseif stmt isa Expr
        head = stmt.head
        head === :call && return typecheck_call(tc, nd, i, stmt)
        head === :new && return typecheck_new(tc, nd, stmt)
        head === :leave && return Any
        head === :the_exception && nd.key.native && typecheck_only_tested(nd, i) && return nd.types[i]
        (head === :pop_exception || head === :meta || head === :loopinfo || head === :gc_preserve_end) && return Const(nothing)
        if head === :splatnew
            T = typecheck_const(typecheck_operand(tc, nd, stmt.args[1]))
            T !== nothing && T.val isa DataType && isconcretetype(T.val) || return Any
            t = typecheck_operand(tc, nd, stmt.args[2])
            t === Union{} && return Union{}
            fields = typecheck_widen(t) <: Tuple ? typecheck_fields(t) : nothing
            return fields === nothing ? T.val : typecheck_object(T.val, copy(fields))
        elseif head === :isdefined
            x = stmt.args[1]
            isexpr(x, :static_parameter) || return Bool
            t = typecheck_parameter(nd.key.mi, x.args[1]::Int)
            return t === nothing ? Bool : Const(t.val !== TypeUndefined())
        elseif head === :throw_undef_if_not
            c = typecheck_const(typecheck_operand(tc, nd, stmt.args[2]))
            return c !== nothing && c.val === false ? Union{} : Any
        elseif head === :foreigncall
            # The declared result. `Ref{T}` stands for a `T`, and `Union{}` for a function that never returns
            T = stmt.args[2]
            T === Union{} && return Union{}
            T isa Type && !Base.has_free_typevars(T) && (T isa DataType && T.name !== Ref.body.name) || return Any
            return T
        end
        return typecheck_operand(tc, nd, stmt)
    end
    return typecheck_operand(tc, nd, stmt)
end

# The compiler has a wrong idea of what an exception can be: it does not know that a stack can overflow. If the native code only asks for its type, or throws it again, it can only take
# another branch than it should. The checked code goes into both, as there an exception can be anything, and nothing in a branch relies on the condition, but the type of the exception itself
function typecheck_only_tested(nd::TypeNode, i::Int)
    ir = nd.ir::IRCode
    for j = 1:length(ir.stmts)
        stmt = ir.stmts.stmt[j]
        if stmt isa PiNode
            stmt.val === SSAValue(i) && !typecheck_only_tested(nd, j) && return false
        elseif isexpr(stmt, :call) && length(stmt.args) >= 2 && stmt.args[2] === SSAValue(i)
            f = stmt.args[1]
            f isa SSAValue && (f = nd.types[f.id])
            f isa Const && (f = f.val)
            f === isa || f === throw || f === rethrow || return false
            # The compiler puts a result that it knows into some uses, and in others it can be computed. So it may only choose a branch
            f === isa && nd.types[j] isa Const && !typecheck_only_chooses((nd.src::CodeInfo).code, Int(ir.debuginfo.codelocs[3j-2])) && return false
            typecheck_uses(Expr(:call, stmt.args[3:end]...), i) && return false
        else
            typecheck_uses(stmt, i) && return false
        end
    end
    return true
end
# Is the value of the statement `p` of the source only a condition?
function typecheck_only_chooses(code::Vector{Any}, p::Int)
    1 <= p <= length(code) && isexpr(code[p], :call) || return false
    for x in code
        x isa GotoIfNot || !typecheck_uses(x, p) || return false
    end
    return true
end
function typecheck_uses(@nospecialize(stmt), i::Int)
    stmt === SSAValue(i) && return true
    stmt isa Union{ReturnNode,UpsilonNode} && return isdefined(stmt, :val) && stmt.val === SSAValue(i)
    stmt isa GotoIfNot && return stmt.cond === SSAValue(i)
    if stmt isa Expr
        for x in stmt.args
            typecheck_uses(x, i) && return true
        end
    elseif stmt isa PhiNode || stmt isa PhiCNode
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && stmt.values[k] === SSAValue(i) && return true
        end
    end
    return false
end

function typecheck_upsilons(ir::IRCode, stmt::PhiCNode)
    for k = 1:length(stmt.values)
        isassigned(stmt.values, k) || continue
        x = stmt.values[k]
        x isa SSAValue && ir.stmts.stmt[x.id] isa UpsilonNode || return false
    end
    return true
end

function typecheck_new(tc::TypeCheck, nd::TypeNode, stmt::Expr)
    c = typecheck_const(typecheck_operand(tc, nd, stmt.args[1]))
    c === nothing && return Any
    T = c.val
    T isa DataType && isconcretetype(T) || return Any
    given = Any[]
    for i = 2:length(stmt.args)
        push!(given, typecheck_operand(tc, nd, stmt.args[i]))
    end
    return typecheck_object(T, given)
end
# A new object of the concrete type `T`
function typecheck_object(T::DataType, given::Vector{Any})
    n = length(given)
    n <= fieldcount(T) || return Any
    fields, vals = Any[], Any[]
    for i = 1:n
        t, F = given[i], fieldtype(T, i)
        (t === Union{} || t isa Type && typecheck_in(t, F) === false || t isa Const && !(t.val isa F)) && return Union{}      # `new` tests this
        fits = typecheck_le(t, F)
        push!(fields, fits && (!ismutabletype(T) || isconst(T, i)) ? t : F)
        c = typecheck_const(t)
        fits && c !== nothing && push!(vals, c.val)
    end
    n == fieldcount(T) || return T
    typecheck_const(T) === nothing || return typecheck_const(T)
    # Immutable objects with the same fields are the same object
    length(vals) == n && !ismutabletype(T) && return Const(ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), T, vals, n % UInt32))
    return TypeParts(T, fields)
end

# Inference knows more after a branch, in a pi node or in the operand of a phi node. The claim has to follow from the conditions on the only way to this place, with subtyping alone.
# This is what is known of `x` on the way from the block `from` to the block `b`
function typecheck_way(tc::TypeCheck, nd::TypeNode, @nospecialize(x), @nospecialize(claim), from::Int, b::Int)
    ir = nd.ir::IRCode
    t = typecheck_operand(tc, nd, x)
    v = typecheck_root(ir, x)
    n = length(ir.cfg.blocks)
    for _ = 1:(n + 1)
        (typecheck_le(t, claim) || !(1 <= from <= n)) && return t
        jump = ir.stmts.stmt[last(ir.cfg.blocks[from].stmts)]
        if jump isa GotoIfNot && jump.dest != from + 1 && (b == from + 1 || b == jump.dest)
            t = typecheck_condition(tc, nd, jump.cond, b == from + 1, v, t, claim)
        end
        b = from
        from = typecheck_only_way(ir, b)
    end
    return t
end
# The block before `b`, or 0 if there is not exactly one. `typecheck_form` tests that `preds` has all ways to a block
typecheck_only_way(ir::IRCode, b::Int) = b != 1 && length(ir.cfg.blocks[b].preds) == 1 ? ir.cfg.blocks[b].preds[1] : 0

function typecheck_block_of(ir::IRCode, i::Int)
    for k = 1:length(ir.cfg.blocks)
        i in ir.cfg.blocks[k].stmts && return k
    end
    return 0
end

# The value without the pi nodes around it
function typecheck_root(ir::IRCode, @nospecialize(x))
    while x isa SSAValue && ir.stmts.stmt[x.id] isa PiNode
        x = ir.stmts.stmt[x.id].val
    end
    return x
end

# What is known of `v`, which is a `t`, if the condition `c` is `yes`
function typecheck_condition(tc::TypeCheck, nd::TypeNode, @nospecialize(c), yes::Bool, @nospecialize(v), @nospecialize(t), @nospecialize(claim))
    ir = nd.ir::IRCode
    while true
        c = typecheck_root(ir, c)
        c isa SSAValue || return t
        stmt = ir.stmts.stmt[c.id]
        isexpr(stmt, :call) || return t
        f = typecheck_const(typecheck_operand(tc, nd, stmt.args[1]))
        f === nothing && return t
        f = f.val
        if f === Core.Intrinsics.not_int && length(stmt.args) == 2
            typecheck_le(typecheck_operand(tc, nd, stmt.args[2]), Bool) || return t
            c, yes = stmt.args[2], !yes
            continue
        end
        if !(f isa Builtin) && !(f === Core.:(!==)) && length(stmt.args) <= 3
            # A function of the program or of Base: the possible values are tried one after the other. Those are left with which it can have this result
            ts = typecheck_operands(tc, nd, stmt)::Vector{Any}
            for k = 2:length(ts)
                if typecheck_root(ir, stmt.args[k]) === v
                    r = Union{}
                    for u in pieces(typecheck_widen(t))
                        typecheck_result(tc, nd, ts, k, u, !yes) || (r = Union{r, u})
                    end
                    return typecheck_le(t, r) ? t : r
                end
            end
            length(ts) == 2 && typecheck_le(ts[2], Bool) || return t
            no = typecheck_result(tc, nd, ts, 2, Const(false), !yes)
            no === typecheck_result(tc, nd, ts, 2, Const(true), !yes) && return t
            c, yes = stmt.args[2], no
            continue
        end
        length(stmt.args) == 3 || return t
        f === Core.:(!==) && ((f, yes) = (===, !yes))
        if f === isa
            if typecheck_root(ir, stmt.args[2]) !== v
                typecheck_root(ir, stmt.args[3]) === v || return t
                # the type is what is asked for: of its possible values, those are left with which the test can have this result
                x, r = typecheck_operand(tc, nd, stmt.args[2]), Union{}
                for u in pieces(typecheck_widen(t))
                    T = typecheck_const(u)
                    T !== nothing && T.val isa Type && typecheck_le(typecheck_builtin(tc, isa, Any[Const(isa), x, T]), Const(!yes)) || (r = Union{r, u})
                end
                return r
            end
            T = typecheck_const(typecheck_operand(tc, nd, stmt.args[3]))
            T !== nothing && T.val isa Type || return t
            yes && typecheck_le(T.val, claim) && return T.val
            return typecheck_narrow(t, T.val, yes)
        elseif f === (===)
            for k = 2:3
                typecheck_root(ir, stmt.args[k]) === v || continue
                x = typecheck_const(typecheck_operand(tc, nd, stmt.args[5-k]))
                x === nothing && continue
                yes && return x
                # it is another object: this only leaves out a type that has no other one
                r = Union{}
                for u in pieces(typecheck_widen(t))
                    y = typecheck_const(u)
                    y !== nothing && y.val === x.val || (r = Union{r, u})
                end
                return r
            end
        end
        return t
    end
end

# Does this call always have the result `yes` if operand `k` is a `u`?
function typecheck_result(tc::TypeCheck, nd::TypeNode, ts::Vector{Any}, k::Int, @nospecialize(u), yes::Bool)
    xs = copy(ts)
    xs[k] = u
    r = typecheck_known_call(tc, nd, Const(yes), xs)
    return r !== nothing && typecheck_le(r, Const(yes))
end

# The operands of a call. For `f(a, t...)`, those of `f`, with a `Vararg` as the last one if their number is not known. `nothing` if they are not known
function typecheck_operands(tc::TypeCheck, nd::TypeNode, stmt::Expr)
    ts = Any[]
    for x in stmt.args
        push!(ts, typecheck_operand(tc, nd, x))
    end
    f = typecheck_const(ts[1])
    f !== nothing && f.val === Core._apply_iterate || return ts
    length(ts) >= 3 || return nothing
    it = typecheck_const(ts[2])
    it !== nothing && (it.val === iterate || it.val === Core.iterate) || return nothing
    out = Any[ts[3]]
    for k = 4:length(ts)
        T = typecheck_widen(ts[k])
        T isa DataType && T.name === Tuple.name || return nothing
        if k == length(ts) && isvatuple(T) && ts[k] isa Type
            append!(out, T.parameters)
            return out
        end
        fields = typecheck_fields(ts[k])
        fields === nothing && return nothing
        append!(out, fields)
    end
    return out
end

function typecheck_call(tc::TypeCheck, nd::TypeNode, i::Int, stmt::Expr)
    push!(nd.open, i)
    ts = typecheck_operands(tc, nd, stmt)
    ts === nothing && return Any
    f = typecheck_const(ts[1])
    f !== nothing && f.val === Core.finalizer && return Const(nothing)      # what it runs later is not known here
    t = isvarargtype(ts[end]) ? typecheck_open_call(tc, nd, ts, nd.types[i]) : typecheck_known_call(tc, nd, nd.types[i], ts)
    t === nothing && return Any
    delete!(nd.open, i)
    return t
end
# `nothing` if it is not known what is called
function typecheck_known_call(tc::TypeCheck, nd::TypeNode, @nospecialize(claim), ts::Vector{Any})
    for t in ts
        t === Union{} && return Union{}
    end
    f = typecheck_const(ts[1])
    if f !== nothing
        f = f.val
        f isa IntrinsicFunction && return typecheck_intrinsic(f, ts)
        if f === typeof && length(ts) == 2
            r = typecheck_builtin(tc, f, ts)
            T = typecheck_widen(ts[2])
            typecheck_le(r, claim) && return r
            # It is known that this is a `DataType`. For an object of the type `T` it is also a type below `T`: only `Type{X}`, and a tuple with one, has objects for which this is not so
            return T isa DataType && !(T <: Tuple) && !Base.isType(T) && !Base.has_free_typevars(T) ? (Type{S} where S<:T) : r
        end
        f isa Builtin && return account_runs_nothing(f) || f === Core.svec || f === Core._svec_len || f === Core.has_free_typevars || f === Core.bitsizeof ?
            typecheck_builtin(tc, f, ts) : nothing
        if (f === Core.:(!==) || f === Core.:(>:)) && length(ts) == 3
            # The compiler has these built in. That the methods are those of Core is a rule of the audit
            r = typecheck_const(f === Core.:(!==) ? typecheck_builtin(tc, ===, ts) : typecheck_builtin(tc, <:, Any[ts[1], ts[3], ts[2]]))
            return r === nothing ? Bool : f === Core.:(!==) ? Const(!r.val) : r
        end
    end
    # calls of methods, one case after the other
    cases = Vector{Any}[Any[]]
    for t in ts
        more = Vector{Any}[]
        for c in cases, u in (t isa Type ? uniontypes(t) : Any[t])
            push!(more, push!(copy(c), u))
        end
        length(more) <= ACCOUNT_MAX_CASES || return nothing
        cases = more
    end
    r = Union{}
    for c in cases
        t = typecheck_method(tc, nd, c, claim)
        t === nothing && return nothing
        r = typecheck_join(t, r)
    end
    return r
end

# The call of one method: what each `return` in its code gives. The code is checked by itself, and as long as this is not done, or for a recursion, its claim is believed.
# `nothing` if it is not known which method this is
function typecheck_method(tc::TypeCheck, nd::TypeNode, ts::Vector{Any}, @nospecialize(claim))
    types = Any[]
    exact = true
    for t in ts
        w = typecheck_widen(t)
        w isa Type && w !== Union{} && !Base.has_free_typevars(w) || return nothing
        exact &= isdispatchelem(w)
        push!(types, w)
    end
    account_dispatched(types[1]) || return nothing
    r = findall(Tuple{types...}, method_table(tc.interp); limit=ACCOUNT_MAX_MATCHES)
    r isa MethodLookupResult || return nothing
    exact || return typecheck_wide(tc, nd, ts, types, r, claim)
    isempty(r.matches) && return Union{}        # a `MethodError`
    length(r.matches) == 1 && r.matches[1].fully_covers || return nothing
    m = r.matches[1].method
    Tuple{types...} <: m.sig || return nothing
    if length(ts) == 2 && account_in(types[1], TYPECHECK_LAYOUT) && account_in(m, ACCOUNT_METHODS)
        # These read the bits of a type that are fixed when it is made. They are run in the world of the caller, but only as they are in Julia: no more special method may be found for the
        # call, and what a method for one type of the user could change is part of `below` of the records
        c = typecheck_const(ts[2])
        if c !== nothing && c.val isa DataType && isconcretetype(c.val)
            try
                return Const(types[1].instance(c.val))
            catch e
                e isa InterruptException && rethrow()       # it has no layout
            end
        end
    end
    if length(ts) == 3 && types[1] === typeof(Base.diff_names) && account_in(m, ACCOUNT_METHODS)
        # Lowering makes this call for each method with keywords. It gives the names in the first tuple that are not in the second one, as its record says
        a, b = typecheck_const(ts[2]), typecheck_const(ts[3])
        a !== nothing && b !== nothing && return Const(typecheck_diff(a.val::Tuple{Vararg{Symbol}}, b.val::Tuple{Vararg{Symbol}}))
    end
    mi = specialize_method(r.matches[1])
    mi.specTypes == Tuple{types...} || return nothing
    if m === ACCOUNT_MODULE_FIELD && ts[2] isa Const && ts[3] isa Const
        return typecheck_global(tc, ts[2].val::Module, ts[3].val::Symbol)
    end
    # A name that is a constant, like that of a field, is known in the method, as in the bodies of the ledger. For all names, `x.name = y` could convert y to anything
    names = Tuple{Int,Any}[]
    for k = 2:min(length(ts), Int(m.nargs) - m.isva)
        ts[k] isa Const && ts[k].val isa Symbol && push!(names, (k, ts[k]))
    end
    if !isempty(names)
        named = typecheck_node!(tc, TypeKey(mi, (names...,), false))
        push!(named.callers, nd)
        typecheck_le(named.ret, claim) && return named.ret
    end
    callee = typecheck_node!(tc, TypeKey(mi, (), false))
    push!(callee.callers, nd)
    typecheck_le(callee.ret, claim) && return callee.ret
    # The claim may rely on arguments of which more is known. Then the code is checked for these
    known = Tuple{Int,Any}[]
    for k = 2:length(ts)
        x = typecheck_pack(ts[k])
        x === nothing || push!(known, (k, x))
    end
    if nd.key.native
        # What the native code of the method returns, that for its own types and that for more types
        t = Union{}
        for x in (mi, account_larger(mi))
            x isa MethodInstance || continue
            code = typecheck_node!(tc, TypeKey(x, (), true))
            push!(code.callers, nd)
            t = typecheck_join(code.ret, t)
        end
        typecheck_le(t, claim) && return t
    end
    return typecheck_special(tc, nd, mi, known, callee.ret)
end
function typecheck_diff(a::Tuple{Vararg{Symbol}}, b::Tuple{Vararg{Symbol}})
    left = Any[]
    for i = 1:nfields(a)
        x, found = getfield(a, i), false
        for k = 1:nfields(b)
            found |= getfield(b, k) === x
        end
        found || push!(left, x)
    end
    return (left...,)::Tuple{Vararg{Symbol}}
end
# What the method returns for these arguments. For all of its arguments it returns a `t`
function typecheck_special(tc::TypeCheck, nd::TypeNode, mi::MethodInstance, known::Vector{Tuple{Int,Any}}, @nospecialize(t))
    isempty(known) && return t
    special = typecheck_node!(tc, TypeKey(mi, (known...,), false))
    push!(special.callers, nd)
    return typecheck_le(special.ret, t) ? special.ret : t
end

# `f(a, t...)` where the number of the elements of `t` is not known: what each method returns that can be called. `ts` ends with a `Vararg`
function typecheck_open_call(tc::TypeCheck, nd::TypeNode, ts::Vector{Any}, @nospecialize(claim))
    types = Any[]
    for t in ts
        t === Union{} && return Union{}
        w = isvarargtype(t) ? t : typecheck_widen(t)
        w !== Union{} && !Base.has_free_typevars(w) || return nothing
        push!(types, w)
    end
    account_dispatched(types[1]) || return nothing
    r = findall(Tuple{types...}, method_table(tc.interp); limit=ACCOUNT_MAX_MATCHES)
    r isa MethodLookupResult || return nothing
    return typecheck_wide(tc, nd, ts, types, r, claim)
end

# The call for types that are larger than those of one object, such as `DataType`. If there is only one method, then what is known of the arguments counts too
function typecheck_wide(tc::TypeCheck, nd::TypeNode, ts::Vector{Any}, types::Vector{Any}, r::MethodLookupResult, @nospecialize(claim))
    t = typecheck_methods(tc, nd, types, r)
    (t === nothing || typecheck_le(t, claim)) && return t
    length(r.matches) == 1 && r.matches[1].fully_covers || return t
    known = Tuple{Int,Any}[]
    for k = 2:length(ts)
        isvarargtype(ts[k]) && break
        x = typecheck_pack(ts[k])
        x === nothing || push!(known, (k, x))
    end
    return typecheck_special(tc, nd, specialize_method(r.matches[1]), known, t)
end

# What any of the methods returns for such types. The method table takes intersections of types for this, and these can be wrong. So each
# method of the function has to be found, or is not chosen, or cannot be for any of these values, and nothing may be left out by the types that it is found with
function typecheck_methods(tc::TypeCheck, nd::TypeNode, types::Vector{Any}, found::MethodLookupResult)
    is_no_type(types[1]) || only_type(types[1]) || return nothing
    sig = Tuple{types...}
    all = findall(Tuple{types[1],Vararg{Any}}, method_table(tc.interp); limit=TYPECHECK_MAX_METHODS)
    all isa MethodLookupResult || return nothing
    for x in all.matches
        some = false
        for y in found.matches
            # or one that is for all of these values is chosen before it
            some |= x.method === y.method || sig <: y.method.sig && morespecific(y.method, x.method)
        end
        some || disjoint(x.method.sig, sig) || return nothing
    end
    t = Union{}
    for x in found.matches
        account_right(sig, x::MethodMatch) || return nothing
        callee = typecheck_node!(tc, TypeKey(specialize_method(x), (), false))
        push!(callee.callers, nd)
        t = typecheck_join(callee.ret, t)
    end
    return t
end

############
# Builtins #
############

# The field that `name` says, or 0
function typecheck_field(@nospecialize(T), @nospecialize(name))
    name isa Int && return 1 <= name <= fieldcount(T) ? name : 0
    name isa Symbol || return 0
    for i = 1:fieldcount(T)
        fieldname(T, i) === name && return i
    end
    return 0
end

function typecheck_getfield(tc::TypeCheck, @nospecialize(x), @nospecialize(name))
    c, name = typecheck_const(x), typecheck_const(name)
    c !== nothing && c.val isa Module && return name !== nothing && name.val isa Symbol ? typecheck_global(tc, c.val, name.val) : Any
    c !== nothing && (x = typeof(c.val))
    r = Union{}
    for T in uniontypes(typecheck_widen(x))
        if T isa DataType && T.name === Tuple.name && isvatuple(T) && !Base.has_free_typevars(T)
            for p in T.parameters
                r = typecheck_join(isvarargtype(p) ? (Base.isdefined(p, :T) ? p.T : Any) : p, r)
            end
            continue
        end
        # `Tuple{Any,Int}` is not concrete, but has two fields too
        T isa DataType && (T.name === Tuple.name ? !isvatuple(T) && !Base.has_free_typevars(T) : isconcretetype(T)) || return Any
        if c !== nothing && ismutabletype(T)
            # A field that is `const` and has a value keeps it
            i = name === nothing ? 0 : typecheck_field(T, name.val)
            # (`super` and `types` of a type are not declared so, but are written once, when they are first needed)
            i != 0 && (isconst(T, i) && !isfieldatomic(T, i) || T === DataType && (fieldname(T, i) === :super || fieldname(T, i) === :types)) &&
                isdefined(c.val, i) && return Const(getfield(c.val, i))
        end
        fields = c === nothing ? typecheck_fields(x) : typecheck_fields(c)
        for i = 1:fieldcount(T)
            name === nothing || i == typecheck_field(T, name.val) || continue
            r = typecheck_join(fields === nothing ? fieldtype(T, i) : fields[i], r)
        end
    end
    return r        # without a field it throws
end

# The types that `typeof` can give, if there is only one
function typecheck_typeof(@nospecialize(t))
    c = typecheck_const(t)
    c === nothing || return typeof(c.val)
    t = typecheck_widen(t)
    return isconcretetype(t) ? t : nothing
end

function typecheck_builtin(tc::TypeCheck, @nospecialize(f), ts::Vector{Any})
    n = length(ts) - 1
    x = n >= 1 ? ts[2] : nothing
    y = n >= 2 ? ts[3] : nothing
    c = n >= 1 ? typecheck_const(x) : nothing
    d = n >= 2 ? typecheck_const(y) : nothing
    if f === tuple
        return typecheck_tuple(ts[2:end])
    elseif f === getfield
        return n >= 2 ? typecheck_getfield(tc, x, y) : Union{}
    elseif f === setfield!
        return n >= 3 ? ts[4] : Union{}
    elseif f === (===)
        n == 2 || return Union{}
        c !== nothing && d !== nothing && return Const(c.val === d.val)
        for a in pieces(typecheck_widen(x)), b in pieces(typecheck_widen(y))
            T, U = typecheck_typeof(a), typecheck_typeof(b)
            (T === nothing || U === nothing || T == U) && return Bool
        end
        return Const(false)
    elseif f === isa
        n == 2 && d !== nothing && d.val isa Type || return Bool
        c === nothing || return Const(c.val isa d.val)
        some, all = false, true
        for u in pieces(typecheck_widen(x))
            is = typecheck_in(u, d.val)
            is === nothing && return Bool
            some |= is
            all &= is
        end
        return some === all ? Const(all) : Bool
    elseif f === (<:)
        return n == 2 && c !== nothing && d !== nothing && c.val isa Type && d.val isa Type ? Const(c.val <: d.val) : Bool
    elseif f === typeof
        n == 1 || return Union{}
        c === nothing || return Const(typeof(c.val))
        r = Union{}
        for u in uniontypes(typecheck_widen(x))
            T = typecheck_typeof(u)
            r = typecheck_join(T === nothing || !typecheck_plain(T) ? DataType : Const(T), r)
        end
        return r
    elseif f === typeassert
        n == 2 || return Union{}
        d !== nothing && d.val isa Type || return x
        typecheck_le(x, d.val) && return x
        r = Union{}
        for u in pieces(typecheck_widen(x))
            is = typecheck_in(u, d.val)
            is === nothing && return d.val
            is && (r = Union{r, u})
        end
        return r
    elseif f === Core.ifelse
        n == 3 || return Union{}
        c !== nothing && c.val isa Bool && return c.val ? y : ts[4]
        return typecheck_join(y, ts[4])
    elseif f === Core.apply_type || f === fieldtype
        # A type that is made of constants. The builtin itself says which one
        vals = Any[]
        for k = 2:length(ts)
            v = typecheck_const(ts[k])
            v === nothing && return f === fieldtype ? typecheck_field_type(c, y) : typecheck_applied(c)
            push!(vals, v.val)
        end
        try
            return Const(f(vals...))
        catch e
            e isa InterruptException && rethrow()
            return Any
        end
    elseif f === nfields
        T = n == 1 ? typecheck_typeof(x) : nothing
        return T === nothing ? Int : Const(fieldcount(T))
    elseif f === Core.has_free_typevars && c !== nothing
        return Const(f(c.val))
    elseif f === isdefined && n == 2 && d !== nothing
        return typecheck_isdefined(typecheck_typeof(x), d.val)
    elseif f === isdefined || f === Core.memoryref_isassigned || f === Core.has_free_typevars || f === Core.isdefinedglobal
        return Bool
    elseif (f === Core.sizeof || f === Core.bitsizeof) && n == 1
        # For a type its own size, and for a value of a simple type the size of the type
        T = c !== nothing && c.val isa Type ? c.val : typecheck_typeof(x)
        T isa DataType && isconcretetype(T) && (f === Core.sizeof ? isbitstype(T) : isprimitivetype(T)) || return Int
        return Const(f(T))
    elseif f === Core.sizeof || f === Core.bitsizeof || f === Core.memoryrefoffset || f === Core._svec_len
        return Int
    elseif f === Core.getglobal
        return c !== nothing && c.val isa Module && d !== nothing && d.val isa Symbol ? typecheck_global(tc, c.val, d.val) : Any
    elseif f === throw || f === Core.throw_methoderror
        return Union{}
    elseif f === Core.donotdelete
        return Const(nothing)
    elseif f === Core.compilerbarrier
        return n == 2 ? y : Union{}
    elseif f === Core.svec
        return SimpleVector
    elseif f === Core.memorynew
        T = c !== nothing && c.val isa DataType && c.val <: GenericMemory && isconcretetype(c.val) ? c.val : Any
        # The length never changes
        return T !== Any && d !== nothing && d.val isa Int ? TypeParts(T, Any[d, fieldtype(T, 2)]) : T
    elseif f === Core.memoryrefnew
        T = typecheck_widen(x)
        T isa DataType && isconcretetype(T) || return Any
        T <: GenericMemoryRef && return T
        return T <: GenericMemory ? GenericMemoryRef{T.parameters...} : Any
    elseif f === Core.memoryrefget
        T = typecheck_widen(x)
        return T isa DataType && isconcretetype(T) && T <: GenericMemoryRef && T.parameters[1] === :not_atomic ? T.parameters[2] : Any
    elseif f === Core.memoryrefset!
        return n >= 2 ? y : Union{}
    elseif f === Core.memoryrefunset!
        return n == 3 ? Const(nothing) : Union{}
    end
    return Any
end
# Does each object of this type have the field? `new` tests how many are given, and nothing takes a value away. For a module this is about a global
function typecheck_isdefined(@nospecialize(T), @nospecialize(name))
    T isa DataType && isconcretetype(T) && !(T <: Type) && T !== Module && !isprimitivetype(T) || return Bool
    if name isa Symbol
        i = 0
        for k = 1:fieldcount(T)
            fieldname(T, k) === name && (i = k)
        end
    elseif name isa Int
        i = 1 <= name <= fieldcount(T) ? name : 0
    else
        return Bool
    end
    return i == 0 ? Const(false) : i <= datatype_min_ninitialized(T) ? Const(true) : Bool
end
# `apply_type` gives a type, but for `Vararg` and a number
typecheck_applied(@nospecialize(c)) = c !== nothing && c.val isa Type ? (c.val === Core.TypeEgal ? Core.TypeEgal : Type) : Any
# The type of a field of which it is not known which one it is
function typecheck_field_type(@nospecialize(c), @nospecialize(name))
    c !== nothing && c.val isa DataType && isconcretetype(c.val) && typecheck_const(name) === nothing || return Any
    r = Union{}
    for i = 1:fieldcount(c.val)
        F = fieldtype(c.val, i)
        r = typecheck_join(Const(F), r)
    end
    return r
end

##############
# Intrinsics #
##############

const TYPECHECK_SAME = let I = Core.Intrinsics      # the result has the type of all operands
    IntrinsicFunction[I.add_int, I.sub_int, I.mul_int, I.neg_int, I.not_int, I.and_int, I.or_int, I.xor_int, I.flipsign_int, I.bswap_int, I.ctpop_int, I.ctlz_int, I.cttz_int,
        I.checked_sdiv_int, I.checked_srem_int, I.checked_udiv_int, I.checked_urem_int, I.sdiv_int, I.udiv_int, I.srem_int, I.urem_int]
end
const TYPECHECK_SAME_FLOAT = let I = Core.Intrinsics
    IntrinsicFunction[I.add_float, I.sub_float, I.mul_float, I.div_float, I.neg_float, I.abs_float, I.copysign_float, I.fma_float, I.muladd_float,
        I.max_float, I.min_float, I.ceil_llvm, I.floor_llvm, I.trunc_llvm, I.rint_llvm, I.sqrt_llvm]
end
const TYPECHECK_SHIFT = let I = Core.Intrinsics     # the type of the first operand. The second one may have another
    IntrinsicFunction[I.shl_int, I.lshr_int, I.ashr_int]
end
const TYPECHECK_COMPARE = let I = Core.Intrinsics
    IntrinsicFunction[I.eq_int, I.ne_int, I.slt_int, I.sle_int, I.ult_int, I.ule_int]
end
const TYPECHECK_COMPARE_FLOAT = let I = Core.Intrinsics
    IntrinsicFunction[I.eq_float, I.ne_float, I.lt_float, I.le_float, I.fpiseq]
end
const TYPECHECK_CHECKED = let I = Core.Intrinsics   # the result and whether it was too large
    IntrinsicFunction[I.checked_sadd_int, I.checked_ssub_int, I.checked_smul_int, I.checked_uadd_int, I.checked_usub_int, I.checked_umul_int]
end
const TYPECHECK_CONVERT = let I = Core.Intrinsics   # the first operand is the type of the result
    IntrinsicFunction[I.sitofp, I.uitofp, I.fptosi, I.fptoui, I.fptrunc, I.fpext, I.trunc_int, I.sext_int, I.zext_int, I.bitcast]
end

# Is there one right result for these constants, whatever the rounding mode is, if numbers near zero are taken for zero, and if there are more bits for what is computed?
# This is so for comparisons, for conversions of numbers that exist in both types, and for arithmetic if the exact result exists in the type, see `typecheck_exact`. Everything else is
# not known: NaN, infinity, numbers near zero, and numbers that are out of the range of the integer, where the result of the conversion is not defined at all
function typecheck_one_result(f::IntrinsicFunction, vals::Vector{Any})
    I = Core.Intrinsics
    if account_in(f, TYPECHECK_COMPARE_FLOAT)
        return length(vals) == 2 && typecheck_exponent(vals[1]) !== nothing && typecheck_exponent(vals[2]) !== nothing
    elseif f === I.sitofp || f === I.uitofp
        T, x = vals[1], vals[2]
        limit = T === Float64 ? Int64(1) << 53 : T === Float32 ? Int64(1) << 24 : Int64(-1)
        return x isa Union{Int8,Int16,Int32,Int64} && f === I.sitofp ? -limit <= x <= limit :
               x isa Union{UInt8,UInt16,UInt32,UInt64} && f === I.uitofp ? limit >= 0 && x <= limit % UInt64 : false
    elseif f === I.fptosi
        # the exponent is that of the highest bit
        e = typecheck_exponent(vals[2])
        T = vals[1]
        return e !== nothing && (T === Int8 || T === Int16 || T === Int32 || T === Int64) && e < 8 * Core.sizeof(T) - 1
    elseif f === I.fpext
        return vals[1] === Float64 && vals[2] isa Float32 && typecheck_exponent(vals[2]) !== nothing
    elseif f === I.neg_float || f === I.abs_float
        return typecheck_exponent(vals[1]) !== nothing      # only the sign changes
    elseif f === I.add_float || f === I.sub_float || f === I.mul_float || f === I.div_float
        return typecheck_exact(f, vals[1], vals[2])
    end
    return false
end
# Is the exact result of this arithmetic a number of the same type, so that nothing is rounded? This is found with integers. A result of zero does not count: its sign can depend on the rounding mode
function typecheck_exact(f::IntrinsicFunction, @nospecialize(x), @nospecialize(y))
    I = Core.Intrinsics
    typeof(x) === typeof(y) && typecheck_exponent(x) !== nothing && typecheck_exponent(y) !== nothing || return false
    (m, a) = typecheck_odd(x)
    (n, b) = typecheck_odd(y)
    if f === I.mul_float || f === I.div_float
        m == 0 || n == 0 ? (return false) : nothing
        if f === I.mul_float
            r, e = Int128(m) * n, a + b
        else
            rem(m, n) == 0 || return false
            r, e = Int128(div(m, n)), a - b
        end
    else
        f === I.sub_float && (n = -n)
        n == 0 && (b = a)
        m == 0 && (a = b)
        e = min(a, b)
        a - e <= 64 && b - e <= 64 || return false      # no such number has so many digits, unless one of them is zero
        r = (Int128(m) << (a - e)) + (Int128(n) << (b - e))
    end
    r == 0 && return false
    z = trailing_zeros(r)
    r, e = abs(r >> z), e + z
    top = 128 - leading_zeros(r)        # the number of digits
    (digits, limit) = x isa Float64 ? (53, 1023) : (24, 127)
    return top <= digits && 1 - limit <= e + top - 1 <= limit
end
# The odd number `m` and `e` with x == m * 2^e, or 0 and 0. `x` is a number for which there is a `typecheck_exponent`
function typecheck_odd(@nospecialize(x))
    if x isa Float64
        u = Core.Intrinsics.bitcast(UInt64, x)
        m, e, negative = Int64(u & 0x000fffffffffffff), Int((u >> 52) & 0x7ff), u >> 63 != 0
        m, e = m | Int64(1) << 52, e - 1023 - 52
        u << 1 == 0 && return (Int64(0), 0)
    else
        v = Core.Intrinsics.bitcast(UInt32, x::Float32)
        m, e, negative = Int64(v & 0x007fffff), Int((v >> 23) & 0xff), v >> 31 != 0
        m, e = m | Int64(1) << 23, e - 127 - 23
        v << 1 == 0 && return (Int64(0), 0)
    end
    z = trailing_zeros(m)
    m >>= z
    return (negative ? -m : m, e + z)
end
# e for a number x with 2^e <= abs(x) < 2^(e + 1), and a small number for zero. `nothing` for all that `typecheck_one_result` does not know
function typecheck_exponent(@nospecialize(x))
    if x isa Float64
        n = Int((Core.Intrinsics.bitcast(UInt64, x) >> 52) & 0x7ff)
        return n == 0x7ff ? nothing : n != 0 ? n - 1023 : Core.Intrinsics.bitcast(UInt64, x) << 1 == 0 ? -1023 : nothing
    elseif x isa Float32
        n = Int((Core.Intrinsics.bitcast(UInt32, x) >> 23) & 0xff)
        return n == 0xff ? nothing : n != 0 ? n - 127 : Core.Intrinsics.bitcast(UInt32, x) << 1 == 0 ? -127 : nothing
    end
    return nothing
end

function typecheck_intrinsic(f::IntrinsicFunction, ts::Vector{Any})
    length(ts) >= 2 || return Any
    if f === Core.Intrinsics.pointerref || f === Core.Intrinsics.pointerset || f === Core.Intrinsics.add_ptr || f === Core.Intrinsics.sub_ptr
        # Only in code below a trusted method. Who reads from a `Ptr{T}` says that there is a `T`, as with the declared type of a C function
        P = typecheck_widen(ts[2])
        P isa DataType && isconcretetype(P) && P <: Ptr || return Any
        return f === Core.Intrinsics.pointerref ? P.parameters[1] : f === Core.Intrinsics.pointerset ? ts[2] : P
    end
    if account_in(f, TYPECHECK_CONVERT)
        c = typecheck_const(ts[2])
        length(ts) == 3 && c !== nothing && c.val isa DataType && isprimitivetype(c.val) && typecheck_primitive(ts[3]) !== nothing || return Any
        r = c.val
        float = f === Core.Intrinsics.fptosi || f === Core.Intrinsics.fptoui || f === Core.Intrinsics.fptrunc || f === Core.Intrinsics.fpext ||
            f === Core.Intrinsics.sitofp || f === Core.Intrinsics.uitofp
    else
        T = typecheck_primitive(ts[2])
        T === nothing && return Any
        for k = 3:length(ts)
            U = typecheck_primitive(ts[k])
            U === nothing && return Any
            U === T || account_in(f, TYPECHECK_SHIFT) || return Any
        end
        float = false       # is it not to be run here?
        if account_in(f, TYPECHECK_SAME) || account_in(f, TYPECHECK_SHIFT)
            r = T
            # these stop the process for some operands
            I = Core.Intrinsics
            float = f === I.sdiv_int || f === I.udiv_int || f === I.srem_int || f === I.urem_int
        elseif account_in(f, TYPECHECK_COMPARE)
            r = Bool
        elseif account_in(f, TYPECHECK_CHECKED)
            r = Tuple{T,Bool}
        else
            float = true
            r = account_in(f, TYPECHECK_SAME_FLOAT) ? T : account_in(f, TYPECHECK_COMPARE_FLOAT) ? Bool : Any
        end
    end
    r === Any && return Any
    # One operand can be enough
    if r === Bool && (f === Core.Intrinsics.and_int || f === Core.Intrinsics.or_int)
        for k = 2:length(ts)
            c = typecheck_const(ts[k])
            c !== nothing && c.val === (f === Core.Intrinsics.or_int) && return c
        end
    end
    # For constants, the intrinsic function itself says the result. But compiled code may do the arithmetic of floating point numbers in another way
    vals = Any[]
    for k = 2:length(ts)
        c = typecheck_const(ts[k])
        c === nothing && return r
        push!(vals, c.val)
    end
    float && !typecheck_one_result(f, vals) && return r
    try
        return Const(f(vals...))
    catch e
        e isa InterruptException && rethrow()
        return r
    end
end
function typecheck_primitive(@nospecialize(t))
    t = typecheck_widen(t)
    return isprimitivetype(t) && isconcretetype(t) ? t : nothing
end

##################################
# Is everything there?           #
##################################

# Goes through the source and the code together, block by block. For each variable and each statement of the source it keeps the set of all values of the code that are equal to it at this
# point. Where two ways meet, only those stay that are right on both, and a phi node is equal to a variable if this is so for its value on each way. A statement of the source needs its counterpart in the
# code, with operands out of these sets. A way is only left out if a condition is a constant, or if a statement never returns, after the rules above. A statement in a `try` can always throw.

struct TypeCurrent      # the value that the phic node `id` would have if the handler were entered now
    id::Int
end

struct TypeState
    at::Int                             # the statement of the source
    sets::Vector{Vector{Any}}           # for each variable: its values, for each variable: is it defined, for each statement: its values
    ups::BitSet                         # the upsilon nodes that can be the last ones of their phic node
    tries::Vector{NTuple{3,Int}}        # for each `try` around it: the `EnterNode` in the source, the start of the handler there, and in the code
end

mutable struct TypeForm
    const check::TypeCheck
    const node::TypeNode
    const src::CodeInfo
    const ir::IRCode
    const slots::Int
    const states::Vector{Union{Nothing,TypeState}}
    const todo::Vector{Int}
    const owner::IdDict{Int,Int}        # the phic node of each upsilon node
    const starts::BitSet                # where the blocks of the source start
    fault::String
end

typecheck_value(@nospecialize(x)) = x isa Union{SSAValue,Argument,GlobalRef,QuoteNode} ? x : QuoteNode(x)
typecheck_same(@nospecialize(a), @nospecialize(b)) = a === b || a isa GlobalRef && b isa GlobalRef && a.mod === b.mod && a.name === b.name
function typecheck_has(set::Vector{Any}, @nospecialize(x))
    for y in set
        typecheck_same(x, y) && return true
    end
    return false
end
function typecheck_add!(set::Vector{Any}, @nospecialize(x))
    typecheck_has(set, x) || push!(set, x)
    return set
end
typecheck_drop(set::Vector{Any}, @nospecialize(x)) = Any[y for y in set if !typecheck_same(x, y)]

typecheck_line(f::TypeForm, j::Int) = Int(f.ir.debuginfo.codelocs[3j-2])
typecheck_block(f::TypeForm, b::Int) = f.ir.cfg.blocks[b].stmts

# Something in the code that is not a statement of the source, but another name for a value, or belongs to phic nodes and variables without a value
typecheck_extra(@nospecialize(stmt)) = !(stmt isa Expr || stmt isa GotoNode || stmt isa GotoIfNot || stmt isa ReturnNode || stmt isa EnterNode || stmt isa PhiNode || stmt isa PhiCNode ||
    stmt isa GlobalRef) || isexpr(stmt, :throw_undef_if_not)

# The value of the statement `j` of the code is new: names for its last value do not count any more
function typecheck_define!(sets::Vector{Vector{Any}}, j::Int)
    for x = 1:length(sets)
        typecheck_has(sets[x], SSAValue(j)) && (sets[x] = typecheck_drop(sets[x], SSAValue(j)))
    end
    return nothing
end
# `set` is equal to it, and so to the constant that it is, which the compiler writes in its place
function typecheck_name!(f::TypeForm, set::Vector{Any}, j::Int)
    typecheck_add!(set, SSAValue(j))
    c = f.node.types[j]
    c isa Const && typecheck_add!(set, QuoteNode(c.val))
    return set
end

# "" if the code of this node has everything that can run
function typecheck_form(tc::TypeCheck, nd::TypeNode)
    ir, src = nd.ir::IRCode, nd.src::CodeInfo
    empty!(nd.reached)
    n = length(ir.cfg.blocks)
    f = TypeForm(tc, nd, src, ir, length(src.slotnames), Union{Nothing,TypeState}[nothing for _ = 1:n], Int[], IdDict{Int,Int}(), basic_blocks_starts(src.code), "")
    next = 1
    for b in ir.cfg.blocks
        first(b.stmts) == next && last(b.stmts) >= next || return "the blocks are wrong"
        next = last(b.stmts) + 1
    end
    next == length(ir.stmts) + 1 && length(ir.debuginfo.codelocs) >= 3 * length(ir.stmts) || return "the blocks are wrong"
    for i = 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        stmt isa PhiCNode || continue
        for x in stmt.values
            x isa SSAValue && ir.stmts.stmt[x.id] isa UpsilonNode && !haskey(f.owner, x.id) || return "a phic node has another form"
            f.owner[x.id] = i
        end
    end
    sets = Vector{Any}[Any[] for _ = 1:(2 * f.slots + length(src.code))]
    nargs = Int((nd.key.mi.def::Method).nargs)
    for x = 1:f.slots
        x <= nargs && push!(sets[x], Argument(x))
        x <= nargs || push!(sets[x], TypeUndefined())
        push!(sets[f.slots+x], QuoteNode(x <= nargs))
    end
    # The first block can also be the start of a loop
    typecheck_edge!(f, 0, 1, 1, sets, BitSet(), NTuple{3,Int}[], false)
    while !isempty(f.todo) && isempty(f.fault)
        typecheck_walk!(f, pop!(f.todo))
    end
    isempty(f.fault) || return f.fault
    typecheck_handlers(tc, nd) || return "what a variable is in a handler depends on where in the `try` the exception comes from"
    for b = 1:n
        f.states[b] === nothing || push!(nd.reached, b)
    end
    return ""
end

# In which statements of a `try` something can go wrong is not known in the same way to everybody: the compiler leaves out those of which it thinks that they never throw, and this depends on much. So
# a phic node can only have one value, and then it makes no difference which statements the compiler takes. That the values have the same type is not enough, as it can know more of one of them
function typecheck_handlers(tc::TypeCheck, nd::TypeNode)
    ir = nd.ir::IRCode
    for i = 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        stmt isa PhiCNode || continue
        first, val = nothing, nothing
        for x in stmt.values
            x.id in nd.entering || continue
            t = typecheck_operand(tc, nd, x)
            up = ir.stmts.stmt[x.id]::UpsilonNode
            isdefined(up, :val) || continue     # no value: another phic node says if there is one
            y = typecheck_value(up.val)
            while y isa SSAValue && ir.stmts.stmt[y.id] isa PiNode      # another name
                y = typecheck_value((ir.stmts.stmt[y.id]::PiNode).val)
            end
            first === nothing && ((first, val) = (t, y))
            typecheck_same(y, val) && typecheck_le(t, first) && typecheck_le(first, t) || return false
        end
    end
    return true
end

function typecheck_fail!(f::TypeForm, p::Int, text::String)
    isempty(f.fault) && (f.fault = str("statement ", p, " of the source, `", 1 <= p <= length(f.src.code) ? f.src.code[p] : nothing, "`: ", text))
    return nothing
end

# One way from the block `from` (0 is the start of the code) to the block `to`, where the source goes on at `at`
function typecheck_edge!(f::TypeForm, from::Int, to::Int, at::Int, sets::Vector{Vector{Any}}, ups::BitSet, tries::Vector{NTuple{3,Int}}, throws::Bool)
    blocks = f.ir.cfg.blocks
    1 <= to <= length(blocks) && 1 <= at <= length(f.src.code) || return typecheck_fail!(f, at, "a jump to nowhere")
    (from == 0 || throws || to in blocks[from].succs && from in blocks[to].preds) || return typecheck_fail!(f, at, "a jump that is not in the graph")
    at in f.starts || return typecheck_fail!(f, at, "a jump into a block")
    out = Vector{Any}[]
    phis = Int[]
    for j in blocks[to].stmts
        stmt = f.ir.stmts.stmt[j]
        stmt isa PhiNode || stmt isa PhiCNode ? push!(phis, j) : stmt === nothing || break
    end
    for set in sets
        new = Any[x for x in set if !(x isa SSAValue && x.id in phis)]
        for j in phis
            phi = f.ir.stmts.stmt[j]
            if phi isa PhiCNode
                typecheck_has(set, TypeCurrent(j)) && typecheck_name!(f, new, j)
            elseif !throws
                for k = 1:length(phi.edges)
                    phi.edges[k] == from || continue
                    typecheck_has(set, isassigned(phi.values, k) ? typecheck_value(phi.values[k]) : TypeUndefined()) && typecheck_name!(f, new, j)
                    break
                end
            end
        end
        push!(out, new)
    end
    if throws
        for j in phis
            phi = f.ir.stmts.stmt[j]
            phi isa PhiCNode || continue
            for x in phi.values
                x.id in ups && push!(f.node.entering, x.id)
            end
        end
    end
    old = f.states[to]
    if old === nothing
        f.states[to] = TypeState(at, out, copy(ups), copy(tries))
        push!(f.todo, to)
        return nothing
    end
    old.at == at && old.tries == tries || return typecheck_fail!(f, at, "two ways meet that are not at the same place")
    less = false
    for x = 1:length(out)
        both = Any[y for y in old.sets[x] if typecheck_has(out[x], y)]
        length(both) == length(old.sets[x]) && continue
        old.sets[x] = both
        less = true
    end
    for u in ups
        u in old.ups || (push!(old.ups, u); less = true)
    end
    less && !(to in f.todo) && push!(f.todo, to)
    return nothing
end

# At any time in a `try` the handler can be entered, or the one of the next `try` around it, if the compiler has left out the first one
function typecheck_throw!(f::TypeForm, sets::Vector{Vector{Any}}, ups::BitSet, tries::Vector{NTuple{3,Int}})
    for k = length(tries):-1:1
        (_, at, to) = tries[k]
        typecheck_edge!(f, 0, to, at, sets, ups, tries[1:k-1], true)
    end
    return nothing
end

# Is `y` of the code the operand `x` of the source? `tested` are the conditions that were tested before this statement
function typecheck_match(f::TypeForm, p::Int, @nospecialize(x), @nospecialize(y), sets::Vector{Vector{Any}}, tested::Vector{Any})
    if x isa SlotNumber || x isa SSAValue
        set = typecheck_read(f, p, x, sets, tested)
        return set !== nothing && typecheck_has(set, typecheck_value(y))
    elseif isexpr(x, :static_parameter)
        typecheck_shared(f, x) && return false
        # It is a statement of its own in the code, or the constant that it is
        y isa SSAValue && (y = f.ir.stmts.stmt[y.id])
        isexpr(y, :static_parameter) && y.args[1] === x.args[1] && return true
        t = typecheck_parameter(f.node.key.mi, x.args[1]::Int)
        return t isa Const && t.val !== TypeUndefined() && typecheck_value(y) === QuoteNode(t.val)
    elseif x isa Expr
        x.head === :isdefined && isexpr(x.args[1], :static_parameter) && typecheck_shared(f, x.args[1]) && return false
        y isa Expr && x.head === y.head && length(x.args) == length(y.args) || return false
        for k = 1:length(x.args)
            typecheck_match(f, p, x.args[k], y.args[k], sets, tested) || return false
        end
        return true
    end
    typecheck_literal(x) || return false
    return typecheck_same(typecheck_value(x), typecheck_value(y))
end
# Lowering never makes these as operands. If a macro does, the compiler takes them for something else
typecheck_literal(@nospecialize(x)) = !(x isa Union{Argument,GotoNode,GotoIfNot,ReturnNode,EnterNode,NewvarNode,PhiNode,PhiCNode,PiNode,UpsilonNode,CodeInfo,IRCode})

# In native code for more types than those of one call, a type parameter can be another one than that of the call, or have no value
typecheck_shared(f::TypeForm, x::Expr) = f.node.key.native && !isdispatchtuple(f.node.key.mi.specTypes) && !f.node.inlined && typecheck_parameter(f.node.key.mi, x.args[1]::Int) === nothing

# The values of an operand, `nothing` if the code does not test that it has one
function typecheck_read(f::TypeForm, p::Int, @nospecialize(x), sets::Vector{Vector{Any}}, tested::Vector{Any})
    x isa SSAValue && return sets[2*f.slots+x.id]
    x = x.id
    if !typecheck_has(sets[f.slots+x], QuoteNode(true))
        some = false
        for c in tested
            some |= typecheck_has(sets[f.slots+x], c)
        end
        some || return typecheck_fail!(f, p, "a variable may have no value, and the code does not test it")
    end
    return sets[x]
end

# Does this statement read a variable that has no value for certain? Then it throws
function typecheck_unassigned(f::TypeForm, @nospecialize(x), sets::Vector{Vector{Any}})
    x isa SlotNumber && return typecheck_has(sets[f.slots+x.id], QuoteNode(false))
    x isa ReturnNode && return isdefined(x, :val) && typecheck_unassigned(f, x.val, sets)
    x isa GotoIfNot && return typecheck_unassigned(f, x.cond, sets)
    x isa Expr && x.head !== :isdefined && x.head !== :meta || return false
    for k = 1:length(x.args)
        x.head === :(=) && k == 1 && continue
        typecheck_unassigned(f, x.args[k], sets) && return true
    end
    return false
end

# Does each variable that this statement reads have the type that inference took for it?
# `before` are statements of the code that stand before this one and were not looked at yet: pi nodes give a variable another name after a condition
function typecheck_reads!(f::TypeForm, p::Int, sets::Vector{Vector{Any}}, before::UnitRange{Int})
    f.node.key.native || return true
    reads = f.node.reads
    # (what is said of a jump or `return` is not written down. It is seen in what the code does)
    x = f.src.code[p]
    (x isa GotoIfNot || x isa ReturnNode || x isa GotoNode || x isa EnterNode || isexpr(x, :leave)) && return true
    reads !== nothing && length(reads) == length(f.src.code) && reads[p] !== nothing || return false
    for j in before
        f.ir.stmts.stmt[j] isa PiNode || continue
        sets = copy(sets)
        typecheck_extra!(f, j, sets, BitSet())
    end
    return typecheck_have(f, reads[p]::Vector{Tuple{Int,Any}}, sets)
end
function typecheck_have(f::TypeForm, reads::Vector{Tuple{Int,Any}}, sets::Vector{Vector{Any}})
    for (v, t) in reads
        fine = false
        for y in sets[v]
            y isa Union{SSAValue,Argument,QuoteNode,GlobalRef} || continue
            fine |= typecheck_le(typecheck_operand(f.check, f.node, y), t)
        end
        fine || v in typecheck_idle(f.src.code) || return false
    end
    return true
end

function typecheck_mention!(used::BitSet, taken::BitSet, @nospecialize(x))
    if x isa SlotNumber
        push!(used, x.id)
    elseif x isa SSAValue
        push!(taken, x.id)
    elseif x isa Expr
        for y in x.args
            typecheck_mention!(used, taken, y)
        end
    elseif x isa GotoIfNot
        typecheck_mention!(used, taken, x.cond)
    elseif x isa ReturnNode && isdefined(x, :val)
        typecheck_mention!(used, taken, x.val)
    elseif x isa EnterNode && isdefined(x, :scope)
        typecheck_mention!(used, taken, x.scope)
    end
    return nothing
end

# The variables whose values are only given to other such variables: the value of `if c; x = 1; end` that nobody asked for. The code has no phi node for them, and it makes no difference
# what inference takes for their type, as no call, condition or `return` ever sees it
function typecheck_idle(code::Vector{Any})
    used, taken = BitSet(), BitSet()        # variables, and statements
    while true
        n = length(used) + length(taken)
        for p = 1:length(code)
            x = code[p]
            to = isexpr(x, :(=)) && x.args[1] isa SlotNumber ? x.args[1].id : 0
            to == 0 || (x = x.args[2])
            (x isa SlotNumber || x isa SSAValue) && !(p in taken) && !(to in used) && continue
            typecheck_mention!(used, taken, x)
        end
        length(used) + length(taken) == n && break
    end
    out = BitSet()
    for p = 1:length(code)
        x = code[p]
        isexpr(x, :(=)) && x.args[1] isa SlotNumber && !(x.args[1].id in used) && push!(out, x.args[1].id)
    end
    return out
end

# A statement of the code that is only another name, or belongs to a phic node
function typecheck_extra!(f::TypeForm, j::Int, sets::Vector{Vector{Any}}, ups::BitSet)
    stmt = f.ir.stmts.stmt[j]
    if stmt === nothing || isexpr(stmt, :throw_undef_if_not)
    elseif stmt isa UpsilonNode
        id = get(f.owner, j, 0)
        c = TypeCurrent(id)
        for u in collect(ups)
            get(f.owner, u, 0) == id && delete!(ups, u)
        end
        push!(ups, j)
        val = isdefined(stmt, :val) ? typecheck_value(stmt.val) : TypeUndefined()
        for x = 1:length(sets)
            is = typecheck_has(sets[x], val)
            is == typecheck_has(sets[x], c) || (sets[x] = is ? push!(copy(sets[x]), c) : typecheck_drop(sets[x], c))
        end
    else
        val = typecheck_value(stmt isa PiNode ? stmt.val : stmt)
        typecheck_define!(sets, j)
        for x = 1:length(sets)
            typecheck_has(sets[x], val) && (sets[x] = typecheck_name!(f, copy(sets[x]), j))
        end
    end
    return nothing
end

# The block where the code goes on, if there is nothing left in this one but a jump that is not from the source
function typecheck_moved(f::TypeForm, j::Int, stop::Int)
    stmts = f.ir.stmts.stmt
    while j < stop && stmts[j] === nothing
        j += 1
    end
    j == stop || return 0
    y = stmts[j]
    return y isa GotoNode && typecheck_line(f, j) == 0 ? y.label : 0
end

function typecheck_walk!(f::TypeForm, b::Int)
    st = f.states[b]::TypeState
    sets, ups, tries, p = copy(st.sets), copy(st.ups), copy(st.tries), st.at
    code, stmts = f.src.code, f.ir.stmts.stmt
    j, stop = first(typecheck_block(f, b)), last(typecheck_block(f, b))
    while j <= stop && (stmts[j] isa PhiNode || stmts[j] isa PhiCNode || stmts[j] === nothing)
        j += 1
    end
    while isempty(f.fault)
        x = code[p]
        if !(x isa GotoNode) && p in f.starts
            # The compiler may put this block of the source to another place, and then a jump to there
            to = typecheck_moved(f, j, stop)
            to == 0 || return typecheck_edge!(f, b, to, p, sets, ups, tries, false)
        end
        # (a jump and `leave` do nothing that can throw)
        x isa GotoNode || isexpr(x, :leave) || typecheck_throw!(f, sets, ups, tries)
        # the counterpart of this statement, and what stands before it
        main = j
        tested = Any[]
        while main <= stop && (stmts[main] === nothing || typecheck_line(f, main) == p) && (typecheck_extra(stmts[main]) || typecheck_added(x, stmts[main]))
            isexpr(stmts[main], :throw_undef_if_not) && push!(tested, typecheck_value(stmts[main].args[2]))
            main += 1
        end
        y = main <= stop && typecheck_line(f, main) == p ? stmts[main] : nothing
        if y !== nothing
            for k = j:(main-1)
                typecheck_added(x, stmts[k]) ? typecheck_define!(sets, k) : typecheck_extra!(f, k, sets, ups)
            end
            j = main + 1
        end
        typecheck_unassigned(f, x, sets) && return nothing
        typecheck_reads!(f, p, sets, y === nothing ? (j:(main-1)) : (1:0)) || return typecheck_fail!(f, p, "it is not shown that a variable has the type that inference takes for it")

        # the end of a block
        if x isa ReturnNode
            y isa ReturnNode && isdefined(x, :val) && isdefined(y, :val) && typecheck_match(f, p, x.val, y.val, sets, tested) || return typecheck_fail!(f, p, "the code does not return this")
            return nothing
        elseif x isa GotoNode || x isa GotoIfNot
            return typecheck_jump!(f, b, p, x, y, j, sets, ups, tries, tested)
        elseif x isa EnterNode
            y isa EnterNode && y.catch_dest != 0 && !isdefined(x, :scope) && !isdefined(y, :scope) &&
                y.catch_dest in f.ir.cfg.blocks[b].succs && b in f.ir.cfg.blocks[y.catch_dest].preds || return typecheck_fail!(f, p, "the code has no handler")
            typecheck_define!(sets, main)
            sets[2*f.slots+p] = Any[SSAValue(main)]
            push!(tries, (p, x.catch_dest, y.catch_dest))
            typecheck_edge!(f, b, b + 1, p + 1, sets, ups, tries, false)
            return nothing
        end

        # what it gives
        to = 0
        if isexpr(x, :(=))
            x.args[1] isa SlotNumber || return typecheck_fail!(f, p, "a global variable changes")
            to, x = x.args[1].id, x.args[2]
            typecheck_literal(x) || return typecheck_fail!(f, p, "something that lowering does not make")
        end
        val = typecheck_step!(f, p, x, y, main, sets, tested)
        val === nothing && return typecheck_fail!(f, p, "the code does not have it, or with other operands")
        if isexpr(x, :leave)
            for k = 1:length(x.args)
                x.args[k] === nothing && continue
                x.args[k] isa SSAValue && !isempty(tries) && tries[end][1] == x.args[k].id || return typecheck_fail!(f, p, "it leaves another `try`")
                pop!(tries)
            end
        end
        y !== nothing && f.node.types[main] === Union{} && return nothing       # it never returns
        sets[2*f.slots+p] = val
        if to != 0
            sets[to] = val
            sets[f.slots+to] = Any[QuoteNode(true)]
        elseif x isa NewvarNode
            sets[x.slot.id] = Any[TypeUndefined()]
            sets[f.slots+x.slot.id] = Any[QuoteNode(false)]
        end
        while j <= stop && (stmts[j] === nothing || typecheck_extra(stmts[j]) && typecheck_line(f, j) == p)
            typecheck_extra!(f, j, sets, ups)
            j += 1
        end
        p += 1
        p <= length(code) || return typecheck_fail!(f, p, "the source has no end")
        if p in f.starts
            to = typecheck_target(f, b, j)
            to == 0 && return typecheck_fail!(f, p, "the code goes on in a block that is at its end")
            return typecheck_edge!(f, b, to, p, sets, ups, tries, false)
        end
    end
    return nothing
end

# A type parameter as an operand is a statement of its own in the code
typecheck_added(@nospecialize(x), @nospecialize(y)) = isexpr(y, :static_parameter) && !isexpr(isexpr(x, :(=)) ? x.args[2] : x, :static_parameter)

# Where the block goes from the statement `j` on, if only a jump is left. 0 if there is more
function typecheck_target(f::TypeForm, b::Int, j::Int)
    stop = last(typecheck_block(f, b))
    while j <= stop
        y = f.ir.stmts.stmt[j]
        y isa GotoNode && j == stop && return y.label
        y === nothing || return 0
        j += 1
    end
    return b + 1
end

function typecheck_jump!(f::TypeForm, b::Int, p::Int, @nospecialize(x), @nospecialize(y), j::Int, sets::Vector{Vector{Any}}, ups::BitSet, tries::Vector{NTuple{3,Int}}, tested::Vector{Any})
    if y isa GotoIfNot
        # (it throws if the condition is no `Bool`)
        x isa GotoIfNot && j == last(typecheck_block(f, b)) + 1 && typecheck_match(f, p, x.cond, y.cond, sets, tested) || return typecheck_fail!(f, p, "the code has another condition")
        typecheck_edge!(f, b, b + 1, p + 1, typecheck_branch(f, y.cond, true, sets), ups, tries, false)
        typecheck_edge!(f, b, y.dest, x.dest, typecheck_branch(f, y.cond, false, sets), ups, tries, false)
        return nothing
    end
    to = y === nothing ? typecheck_target(f, b, j) : y isa GotoNode && j == last(typecheck_block(f, b)) + 1 ? y.label : 0
    to == 0 && return typecheck_fail!(f, p, "the code has something else than a jump")
    if x isa GotoNode
        at = x.label
    else
        # The code has one way, so the condition has to be a constant, or both ways are the same
        set = x.cond isa SlotNumber || x.cond isa SSAValue ? typecheck_read(f, p, x.cond, sets, tested) : Any[typecheck_value(x.cond)]
        set === nothing && return nothing
        at, bool = 0, false
        for v in set
            v isa Union{SSAValue,Argument,QuoteNode,GlobalRef} || continue
            t = typecheck_operand(f.check, f.node, v)
            c = typecheck_const(t)
            bool |= typecheck_le(t, Bool)
            c !== nothing && c.val isa Bool && (at = c.val ? p + 1 : x.dest)
        end
        at == 0 && bool && x.dest == p + 1 && (at = p + 1)
        at == 0 && return typecheck_fail!(f, p, "the code leaves out a branch, and there is no reason for it")
    end
    typecheck_edge!(f, b, to, at, sets, ups, tries, false)
    return nothing
end

# After a test if a variable has a value, this is known
function typecheck_branch(f::TypeForm, @nospecialize(cond), yes::Bool, sets::Vector{Vector{Any}})
    out = copy(sets)
    for x = (f.slots + 1):(2 * f.slots)
        typecheck_has(sets[x], typecheck_value(cond)) && (out[x] = typecheck_add!(copy(sets[x]), QuoteNode(yes)))
    end
    return out
end

# A statement that is not a jump. `y` is its counterpart, the statement `j`, or `nothing`. Gives the values that are equal to its result, or `nothing` if the code is wrong
function typecheck_step!(f::TypeForm, p::Int, @nospecialize(x), @nospecialize(y), j::Int, sets::Vector{Vector{Any}}, tested::Vector{Any})
    if x isa SlotNumber || x isa SSAValue
        y === nothing || return nothing
        return typecheck_read(f, p, x, sets, tested)
    elseif isexpr(x, :isdefined) && x.args[1] isa SlotNumber
        return y === nothing ? sets[f.slots+x.args[1].id] : nothing
    elseif x === nothing || x isa NewvarNode || isexpr(x, :meta)
        return y === nothing ? Any[QuoteNode(nothing)] : nothing
    elseif !(x isa Expr)
        typecheck_literal(x) || return nothing
        if x isa GlobalRef
            t = typecheck_global(f.check, x.mod, x.name)
            y === nothing && return t isa Const ? Any[x, QuoteNode(t.val)] : nothing
            y isa GlobalRef && typecheck_same(x, y) || return nothing
            typecheck_define!(sets, j)
            out = typecheck_name!(f, Any[], j)
            return t isa Const ? typecheck_add!(typecheck_add!(out, x), QuoteNode(t.val)) : out
        end
        return y === nothing ? Any[typecheck_value(x)] : nothing
    end
    if y === nothing
        x.head === :static_parameter || return nothing
        t = typecheck_parameter(f.node.key.mi, x.args[1]::Int)
        return t isa Const && t.val !== TypeUndefined() ? Any[QuoteNode(t.val)] : nothing
    end
    y isa Expr && typecheck_match(f, p, x, y, sets, tested) || return nothing
    typecheck_define!(sets, j)
    return typecheck_name!(f, Any[], j)
end

####################
# For the audit    #
####################

# The code of the ledger, with the types that are confirmed instead of those that are claimed
function typecheck_confirmed(nd::TypeNode)
    ir = copy(nd.ir::IRCode)
    for i = 1:length(nd.types)
        t = nd.types[i]
        ir.stmts.type[i] = t isa Union{Type,Const,PartialStruct} ? t : typecheck_widen(t)
    end
    return ir
end

# A13: what is wrong with the body `nd`, as pairs of a statement and a text. The gate relied on the type of each statement, so each has to be confirmed. That something is a constant can be
# lost: then the audit does not know it either
# With `strict`, for native code, each claim has to be confirmed as it is, since the compiler uses all of it
function typecheck_faults(nd::TypeNode, strict::Bool=false)
    out = Tuple{Int,String}[]
    isempty(nd.fault) || return push!(out, (0, nd.fault))
    ir = nd.ir::IRCode
    for i = 1:length(nd.types)
        stmt, t = ir.stmts.stmt[i], ir.stmts.type[i]
        stmt === nothing || (strict ? typecheck_le(nd.types[i], t) : typecheck_le(typecheck_widen(nd.types[i]), typecheck_widen(t))) || push!(out, (i, str("it is not shown that `", stmt, "` gives a ", t)))
    end
    return out
end

# The native code of each instance that can run: that for its own types, and that for more types, if the compiler makes such code. Everything that is called has code of its own that is
# looked at too, so this goes on until there is nothing new
function typecheck_native!(tc::TypeCheck)
    i = 0
    while true
        typecheck_seen!(tc)
        typecheck_solve!(tc)        # this may look at more code
        isempty(tc.compiled.seen) || continue
        (i += 1) <= length(tc.order) || break
        mi = tc.order[i].key.mi
        tc.order[i].key.native && continue
        isdispatchtuple(mi.specTypes) || continue
        typecheck_defined!(tc, typecheck_node!(tc, TypeKey(mi, (), true)), mi)
        more = account_larger(mi)
        if more isa MethodInstance
            nd = typecheck_node!(tc, TypeKey(more, (), true))
            typecheck_defined!(tc, nd, mi)
            for k = 1:length(more.sparam_vals)
                t = typecheck_parameter(more, k)
                t === nothing && continue
                t.val === mi.sparam_vals[k] && continue
                nd.fault = "it has another type parameter than the code for the types of the call"
                typecheck_returns!(tc, nd, Any)
            end
        end
    end
    # Code that can only be a part of its callers, for each call of the same method
    for nd in tc.order
        nd.inlined || continue
        for x in tc.order
            x.key.native || !isdispatchtuple(x.key.mi.specTypes) || x.key.mi.def !== nd.key.mi.def || typecheck_defined!(tc, nd, x.key.mi)
        end
    end
    return nothing
end
# If a type parameter has no value for the types of the call `mi`, the compiler has to know this: else it deletes the handler for the error
function typecheck_defined!(tc::TypeCheck, nd::TypeNode, mi::MethodInstance)
    nd.src === nothing && return nothing
    vals = sptypes_from_meth_instance(nd.key.mi)
    for k = 1:length(mi.sparam_vals)
        mi.sparam_vals[k] isa TypeVar && k <= length(vals) && !vals[k].undef && typecheck_reads(nd.src.code, k) || continue
        nd.fault = "a type parameter has no value, and the compiler does not know this"
        typecheck_returns!(tc, nd, Any)
    end
    return nothing
end
function typecheck_reads(xs::Vector{Any}, k::Int)
    for x in xs
        x isa ReturnNode && isdefined(x, :val) && (x = x.val)
        x isa GotoIfNot && (x = x.cond)
        x isa Expr || continue
        x.head === :static_parameter && x.args[1] === k && return true
        typecheck_reads(x.args, k) && return true
    end
    return false
end
# What was inferred on the way. The arguments are what the callers have, whose code is tested too, with the types of their variables
function typecheck_seen!(tc::TypeCheck)
    while !isempty(tc.compiled.seen)
        x, ts, ir, reads = pop!(tc.compiled.seen)
        args = Any[]
        for t in ts
            push!(args, t isa Type || t isa Const || t isa PartialStruct || isvarargtype(t) ? t : widenconst(t))
        end
        m = x.def::Method
        if m.isva
            rest = args[Int(m.nargs):end]
            resize!(args, Int(m.nargs) - 1)
            push!(args, typecheck_tuple(rest))
        end
        typecheck_new_node!(tc, TypeKey(x, (), true), ir, reads, args)
        # The caller may call the code for more types directly
        more = account_larger(x)
        more isa MethodInstance && validate_sparams(more.sparam_vals) && typecheck_node!(tc, TypeKey(more, (), true))
    end
    return nothing
end

# The native code that is there already, perhaps since Julia was built: what callers believe of it. `""`, or what is wrong
function typecheck_stored(tc::TypeCheck, nd::TypeNode)
    mi = nd.key.mi
    Base.isdefined(mi, :cache) || return ""
    code = mi.cache
    while true
        if code.owner === nothing && Base.isdefined(code, :rettype) && code.min_world <= tc.world <= code.max_world
            t = Compiler.cached_return_type(code)
            t isa Union{Type,Const,PartialStruct} || (t = widenconst(t))
            typecheck_le(nd.ret, t) || return str("its stored code is said to give a ", t)
        end
        Base.isdefined(code, :next) || return ""
        code = code.next
    end
end

# The nodes for the types of one call that can be reached from `roots` without the methods in `stop`
function typecheck_reached(tc::TypeCheck, roots::Vector{MethodInstance}, stop::IdSet{MethodInstance})
    calls = IdDict{TypeNode,Vector{TypeNode}}()
    for nd in tc.order, c in nd.callers
        push!(get!(() -> TypeNode[], calls, c), nd)
    end
    out, todo = IdSet{TypeNode}(), TypeNode[]
    for nd in tc.order
        nd.key.native || !(nd.key.mi in roots) || push!(todo, nd)
    end
    while !isempty(todo)
        nd = pop!(todo)
        nd in out && continue
        push!(out, nd)
        for x in get(calls, nd, TypeNode[])
            x.key.native || x.key.mi in stop || push!(todo, x)
        end
    end
    return out
end

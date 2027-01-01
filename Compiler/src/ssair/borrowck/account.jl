# The accounting audit: a second look at the program. It walks through the code of a program again and asks one question: is everything
# that can run, and every statement, in the ledger?
#
# It was written from the plan and from interface.md, without looking at gate.jl or tables.jl, and shares with them only the types of
# interface.jl, inference and method lookup. (Only A10, A11, A12, what A3 and A8 say about trusted methods, and what is said about globals of
# modules and of rows, are by authors who knew them.)
# So it has its own lists, its own kinds of types, and its own way to take a call apart.
# Keep it like this: what looks like a double here is the reason why this file exists. A failure is a bug of the checker, and never the
# fault of the program. The rules, by the codes that failures start with:
#
# A1    each method that dispatch can find is claimed as a body, a row or a trusted method, and nothing else is claimed
# A2    the ledger has the same bodies and statements as this walk, with one ticket of the right kind for each statement or case
# A3    a claimed row is that of the method, fits to the types, and only relies on methods that Base had when it was built, and on globals
#       that are what they were then
# A4    what the method of a row can reach is in the record of the row
# A5    no mutable object is reached through a global or a constant
# A6    only makers create objects of the types of Base
# A7    the fields of the objects of Base are left alone
# A8    a body that is read has no promise in its source
# A9    each statement has the operations that it should have
# A11   the operations of a statement are about the values that the statement has as operands
# A14   no value is a pointer or has one in it, and the type of a test is known
# A15   no code has a shape that the compiler is known to get wrong, such as a `try`
# A16   no reference is stored twice in the same object without that one of the two was created in between
# A12   no code that the compiler makes for more types than those of the call depends on a type that it does not know. Below a trusted method, no method of the program has a
#       promise about its effects, no promise of Julia speaks for code of the program, each call is known, and there is no `try`
# A13   the type of each statement follows from those of its operands, and the code has everything that can run (typecheck.jl)
# A10   what can happen after an operation in the code, can happen after it in the blocks of the solver too

using Base: isvatuple, type_parameter, unwrapva
using ..Compiler: compute_trycatch, gethandler, MethodLookupResult, NUM_EFFECTS_OVERRIDES, NUM_IR_FLAGS, PartialStruct, findall, is_return_type

##############
# Own lists  #
##############

# Statements that run no code of anybody. Calls and `new` are looked at in detail
const ACCOUNT_HEADS = Symbol[:static_parameter, :leave, :pop_exception, :throw_undef_if_not, :the_exception, :boundscheck, :meta,
    :code_coverage_effect, :loopinfo]

# Builtin functions that programs may call. All others can run a method, or change something that no operation describes
const ACCOUNT_BUILTINS = Any[===, isa, <:, typeof, nfields, Core.ifelse, typeassert, tuple, getfield, setfield!, isdefined, Core.apply_type,
    fieldtype, Core.sizeof, Core.bitsizeof, Core.getglobal, throw, Core.donotdelete, Core.compilerbarrier]

# Those that read plain data of each operand
const ACCOUNT_READS = Any[===, <:, isa, typeof, nfields, isdefined, throw, Core.donotdelete]

# Those whose result is one of the operands
const ACCOUNT_COPIES = Any[typeassert, Core.ifelse, Core.compilerbarrier]

# Further ones that methods of rows may call, because they run no method. What they do with memory is the subject of the record
const ACCOUNT_ROW_BUILTINS = Any[Core.memorynew, Core.memoryrefnew, Core.memoryrefoffset, Core.memoryrefget, Core.memoryrefset!, Core.memoryrefunset!,
    Core.memoryref_isassigned, Core.svec, Core._svec_len, Core._svec_ref, Core._typevar, Core._expr, Core.isdefinedglobal,
    Core.get_binding_type, Core.has_free_typevars, Core.throw_methoderror, Core.current_scope]

# Code that is not the body of a program and not that of a row, but is only looked at for what it runs, may have these too
const ACCOUNT_REACH_BUILTINS = Any[Core.swapfield!, Core.replacefield!, Core.setfieldonce!, Core.const_memoryrefget, Core.memoryrefswap!,
    Core.memoryrefreplace!, Core.memoryrefsetonce!]
account_runs_nothing(@nospecialize(f)) = account_in(f, ACCOUNT_BUILTINS) || account_in(f, ACCOUNT_ROW_BUILTINS) || account_in(f, ACCOUNT_REACH_BUILTINS)

const ACCOUNT_INTRINSICS = let I = Core.Intrinsics
    IntrinsicFunction[I.add_int, I.sub_int, I.mul_int, I.neg_int, I.not_int, I.and_int, I.or_int, I.xor_int,
        I.shl_int, I.lshr_int, I.ashr_int, I.eq_int, I.ne_int, I.slt_int, I.sle_int, I.ult_int, I.ule_int, I.flipsign_int,
        I.bswap_int, I.ctpop_int, I.ctlz_int, I.cttz_int,
        I.checked_sadd_int, I.checked_ssub_int, I.checked_smul_int, I.checked_sdiv_int, I.checked_srem_int,
        I.checked_uadd_int, I.checked_usub_int, I.checked_umul_int, I.checked_udiv_int, I.checked_urem_int,
        I.sdiv_int, I.udiv_int, I.srem_int, I.urem_int,
        I.add_float, I.sub_float, I.mul_float, I.div_float, I.neg_float, I.abs_float, I.copysign_float, I.fma_float, I.muladd_float,
        I.max_float, I.min_float, I.eq_float, I.ne_float, I.lt_float, I.le_float, I.fpiseq,
        I.ceil_llvm, I.floor_llvm, I.trunc_llvm, I.rint_llvm, I.sqrt_llvm,
        I.sitofp, I.uitofp, I.fptosi, I.fptoui, I.fptrunc, I.fpext, I.trunc_int, I.sext_int, I.zext_int, I.bitcast]
end

# Further ones for code that is not a body. They run nothing either. (`llvmcall`, `cglobal` and `atomic_pointermodify` are missing: they can run or find anything)
const ACCOUNT_ROW_INTRINSICS = let I = Core.Intrinsics
    IntrinsicFunction[I.add_float_fast, I.sub_float_fast, I.mul_float_fast, I.div_float_fast, I.neg_float_fast, I.sqrt_llvm_fast, I.max_float_fast, I.min_float_fast,
        I.eq_float_fast, I.ne_float_fast, I.lt_float_fast, I.le_float_fast, I.have_fma, I.cpu_supports, I.add_ptr, I.sub_ptr, I.pointerref, I.pointerset,
        I.atomic_fence, I.atomic_pointerref, I.atomic_pointerset, I.atomic_pointerswap, I.atomic_pointerreplace]
end
account_plain_intrinsic(f::IntrinsicFunction) = account_in(f, ACCOUNT_INTRINSICS) || account_in(f, ACCOUNT_ROW_INTRINSICS)

# Builtin functions that call an operand like any call does, by dispatch in the newest world. (`invoke` can also run a `Method` or `CodeInstance` that dispatch does not find)
const ACCOUNT_CALLERS = Any[Core.invokelatest, Core.finalizer, Core.modifyfield!, Core.memoryrefmodify!]

# Functions of the C library that call nothing back. Any other one could run Julia code of the program: it can have got a pointer to it, or a text, now or earlier
const ACCOUNT_C_FUNCTIONS = Symbol[:memcpy, :memmove, :memset, :memcmp, :memchr, :strlen, :malloc, :calloc, :realloc, :free, :abs, :labs, :rand, :srand, :time, :clock, :getpid,
    :jl_alloc_string, :jl_pchar_to_string, :jl_stored_inline, :jl_genericmemory_copyto, :jl_get_tls_world_age, :jl_get_current_task, :jl_object_id, :jl_rethrow, :jl_rethrow_other]

# Functions for which the compiler has its own idea of what a call does, instead of asking for the method
const ACCOUNT_OWN_IDEA = Any[Core.:(!==), Core.:(>:), UnionAll, TypeVar, Tuple, Core.typename, Core._hasmethod, Core.OptimizedGenerics.KeyValue.get, Core.OptimizedGenerics.KeyValue.set]

# The method that `M.x` calls for a module `M`
const ACCOUNT_MODULE_FIELD = Compiler._findsup(Tuple{typeof(getproperty),Module,Symbol}, nothing, Base.get_world_counter())[1].method

const ACCOUNT_MAX_MATCHES = 32
const ACCOUNT_MAX_CASES = 16
const ACCOUNT_MAX_INSTANCES = 3000      # below one row

function account_in(@nospecialize(x), list::Vector)
    for i = 1:length(list)
        list[i] === x && return true
    end
    return false
end

# Is this the code of Julia itself? Libraries that come with Julia do not count
account_in_base(mod::Module) = (r = moduleroot(mod); r === Base || r === Core || r === moduleroot(Compiler))

# All methods of Base and Core, as they were when Base was built. `account_freeze!` has to be called once, at the end of the build of Base.
# If it was not, then no row passes. When this file is loaded into a complete Julia, it is called here.
const ACCOUNT_METHODS = Method[]
function account_freeze!()
    isempty(ACCOUNT_METHODS) || throw(ArgumentError("the methods of Base are stored already"))
    all = ACCOUNT_METHODS
    Base.visit(Core.methodtable) do m
        m isa Method && account_in_base(m.module) && push!(all, m)
        return true
    end
    return nothing
end
Base.isdefined(Base, :end_base_include) && account_freeze!()

##################
# Kinds of types #
##################

# Can a value of this type refer to something that can change? Everything that is not known counts as such
function account_tracked(@nospecialize(t), depth::Int=0)
    t === Union{} && return false
    t isa Union && return account_tracked(t.a, depth) || account_tracked(t.b, depth)
    t isa Type || return true
    t <: Type && return false
    (t isa DataType && isconcretetype(t) && depth < 8) || return true
    (t === String || t === Symbol || t === Module) && return false
    t <: Ptr && return true
    isprimitivetype(t) && return false
    t <: Builtin && return false
    if ismutabletype(t)
        account_in_base(t.name.module) && moduleroot(t.name.module) === Core && return true
        for i = 1:fieldcount(t)
            isconst(t, i) || return true
        end
    end
    for i = 1:fieldcount(t)
        isfieldatomic(t, i) && return true
        account_tracked(fieldtype(t, i), depth + 1) && return true
    end
    return false
end
account_tracked_value(@nospecialize(x)) = !(x isa Type) && account_tracked(typeof(x))

# Does this value, which inference has found, refer to something that can change? Here the type is not enough: `ArgumentError("text")` can be
# a constant, and its field has the type `AbstractString`
function account_changing_value(@nospecialize(x), depth::Int=0)
    account_tracked_value(x) || return false
    T = typeof(x)
    (ismutabletype(T) || isprimitivetype(T) || depth >= 8) && return true
    for i = 1:nfields(x)
        isfieldatomic(T, i) && return true
        isdefined(x, i) && account_changing_value(getfield(x, i), depth + 1) && return true
    end
    return false
end

# Does every value of this type that is tracked have an identity? Such a value is never represented by its parts, so it has a variable
function account_whole(@nospecialize(t))
    t isa Union && return account_whole(t.a) && account_whole(t.b)
    account_tracked(t) || return true
    return t isa DataType && isconcretetype(t) && ismutabletype(t)
end

############
# The walk #
############

mutable struct AccountWalk
    const world::UInt
    const ledger::Ledger
    const interp::KernelInterpreter
    const found::Vector{Refusal}
    const todo::Vector{FnKey}
    const seen::IdDict{FnKey,Nothing}
    const rows::IdDict{MethodInstance,String}   # instances of rows, and what is wrong with them
    const methods::IdDict{Method,Bool}          # is this a method that Base had when it was built?
    const native::IdDict{MethodInstance,String} # instances, and what is wrong with the code that the compiler makes for them
    const trusted::IdDict{MethodInstance,String}    # the same for trusted methods, and all that they reach
    const calls::Vector{Tuple{FnKey,FnKey}}     # which code calls which, bodies and all other
    const globals::IdDict{Int,String}           # rows, and what is wrong with their globals
    name::String                                # the body that is looked at
    const types::TypeCheck
end
AccountWalk(world::UInt, L::Ledger) = AccountWalk(world, L, KernelInterpreter(world), Refusal[], FnKey[], IdDict{FnKey,Nothing}(),
    IdDict{MethodInstance,String}(), IdDict{Method,Bool}(), IdDict{MethodInstance,String}(), IdDict{MethodInstance,String}(), Tuple{FnKey,FnKey}[], IdDict{Int,String}(), "", TypeCheck(world, KernelInterpreter(world)))

function account_fail!(w::AccountWalk, idx::Int, code::String, text::String, @nospecialize(sig)=nothing)
    push!(w.found, refusal(idx, :accounting, str(code, " ", isempty(w.name) ? "program" : w.name, ": ", text), sig))
    return nothing
end

# Is everything that can run in the ledger? An empty result is one of the conditions for a yes
function account(world::UInt, mi::MethodInstance, L::Ledger)
    w = AccountWalk(world, L)
    try
        account_program!(w, mi)
    catch e
        e isa InterruptException && rethrow()
        account_fail!(w, 0, "A2", str("the walk ended with an exception: ", typeof(e)))
    end
    return w.found
end

function account_program!(w::AccountWalk, mi::MethodInstance)
    L = w.ledger
    L.world == w.world || account_fail!(w, 0, "A2", "the ledger is for another world")
    L.entry === FnKey(mi) || account_fail!(w, 0, "A2", "the ledger is for another entry point")
    refused(L) && account_fail!(w, 0, "A2", "the ledger has refusals")
    violated(L) && account_fail!(w, 0, "A2", "the ledger has violations")
    n = length(L.order)
    (n >= 1 && L.order[1].key === FnKey(mi)) || account_fail!(w, 0, "A2", "the first body is not the entry point")
    length(L.fns) == n || account_fail!(w, 0, "A2", "the two lists of bodies do not agree")
    for i = 1:n
        fn = L.order[i]
        (fn.number == i && get(L.fns, fn.key, nothing) === fn) || account_fail!(w, 0, "A2", str("body ", i, " is not in both lists of bodies"))
    end
    isempty(w.found) || return nothing      # the rest relies on this
    account_types!(w)
    account_visit!(w, FnKey(mi))
    while !isempty(w.todo)
        key = pop!(w.todo)
        fn = L.fns[key]
        w.name = fn.cfn isa CFn ? fn.cfn.name : cfn_name(key, fn.number)
        account_body!(w, fn)
    end
    w.name = ""
    for i = 1:n
        haskey(w.seen, L.order[i].key) || account_fail!(w, 0, "A2", str("nothing calls body ", cfn_name(L.order[i].key, i)))
    end
    account_recursion!(w)
    isempty(w.found) && account_stores!(w)  # it goes along the calls, and relies on them
    return nothing
end

# A13: the types of all bodies, tested by typecheck.jl. The claims are those of the ledger
function account_type_key(key::FnKey)
    known = Tuple{Int,Any}[]
    for i = 1:nfields(key.consts)
        k, x = Core.getfield(key.consts, i)
        push!(known, (k, Const(x)))
    end
    return TypeKey(key.mi, (known...,), false)
end
function account_types!(w::AccountWalk)
    for fn in w.ledger.order
        fn.ir isa IRCode && (w.types.given[account_type_key(fn.key)] = (fn.ir, nothing))
    end
    for fn in w.ledger.order
        typecheck_node!(w.types, account_type_key(fn.key))
    end
    typecheck_solve!(w.types)
    typecheck_native!(w.types)
    for mi in w.types.compiled.known.lost
        account_fail!(w, 0, "A13", str("the compiler can run code while it compiles, and then knows more than the check: a call of ", mi), mi.specTypes)
    end
    for nd in w.types.order
        key = nd.key
        shape = nd.src isa CodeInfo && nd.ir isa IRCode ? account_shape(w, nd.src, nd.ir) : ""
        isempty(shape) || account_fail!(w, 0, "A15", str(shape, ", in ", key.mi))
        # (the walk through the code of a row looks at a method with the names that it gets, and finds what it reaches by the types that were found for them)
        exact = isdispatchtuple(key.mi.specTypes)
        for (_, c) in key.known
            exact &= c isa Const && c.val isa Symbol
        end
        # Code of a program, of a row and of what a row or a trusted method calls: all that runs is of one of these instances
        (key.native || exact) && !haskey(w.types.given, key) || continue
        for (_, what) in typecheck_faults(nd, true)
            account_fail!(w, 0, "A13", str(key.native ? "native code of " : "", key.mi, ": ", what), key.mi.specTypes)
        end
        what = key.native && key.known === () && isempty(nd.fault) ? typecheck_stored(w.types, nd) : ""
        isempty(what) || account_fail!(w, 0, "A13", str("native code of ", key.mi, ": ", what), key.mi.specTypes)
    end
    # What a trusted method calls is known to its author. A12 says what has to be known there
    roots, trusted = MethodInstance[], IdSet{MethodInstance}()
    for fn in w.ledger.order
        push!(roots, fn.key.mi)
        for t in fn.tickets
            t.kind === T_TRUSTED && t.callee !== nothing && push!(trusted, t.callee.mi)
        end
    end
    for nd in typecheck_reached(w.types, roots, trusted)
        nd.key.native || !isdispatchtuple(nd.key.mi.specTypes) || nd.key.known !== () || !isempty(nd.fault) || continue
        for i in nd.open
            account_fail!(w, 0, "A13", str("it is not known what `", (nd.ir::IRCode).stmts.stmt[i], "` calls in ", nd.key.mi), nd.key.mi.specTypes)
        end
    end
    return nothing
end

function account_visit!(w::AccountWalk, key::FnKey)
    haskey(w.seen, key) && return nothing
    w.seen[key] = nothing
    push!(w.todo, key)
    return nothing
end

# A8: what the source of a method promises to the compiler, or `""`
function account_promise(m::Method)
    isdefined(m, :generator) && return "it is generated"
    isdefined(m, :ccallable) && return "it can be called from C"
    (isdefined(m, :source) && m.source !== nothing) || return "it has no source"
    for flag in _uncompressed_ir(m).ssaflags
        flag & IR_FLAG_INBOUNDS == 0 || return "it has `@inbounds`"
    end
    return account_effect_promise(m)
end
function account_effect_promise(m::Method)
    m.purity == 0 || return "it has a promise about its effects"
    src = _uncompressed_ir(m)
    src.purity == 0 || return "it has a promise about its effects"
    mask = ((UInt32(1) << NUM_EFFECTS_OVERRIDES) - UInt32(1)) << NUM_IR_FLAGS
    flags = src.ssaflags
    length(flags) == length(src.code) || return "its flags are not known"
    for i = 1:length(flags)
        flags[i] & mask == 0 || return "a statement in it has a promise about its effects"
        account_c_effects(src.code[i]) && return "a call of a C function in it has a promise about its effects"
    end
    return ""
end

# `@ccall` puts a promise in the calling convention: `(:ccall, 0x04ef, ...)`, with 0 for none
function account_c_effects(@nospecialize(x))
    todo = Any[x]
    while !isempty(todo)
        x = pop!(todo)
        x isa Expr || continue
        append!(todo, x.args)
        x.head === :foreigncall || continue
        length(x.args) >= 5 || return true
        how = x.args[5] isa QuoteNode ? x.args[5].value : x.args[5]
        how isa SimpleVector && (how = how[length(how)])
        how isa Tuple && (length(how) >= 2 && iszero(how[2]) || return true)
        how isa Union{Symbol,Tuple} || return true
    end
    return false
end

function account_body!(w::AccountWalk, fn::KFn)
    m = fn.key.mi.def
    m isa Method || return account_fail!(w, 0, "A8", "it is not the body of a method")
    promise = account_promise(m)
    isempty(promise) || account_fail!(w, 0, "A8", promise)
    nd = w.types.nodes[account_type_key(fn.key)]
    for (i, what) in typecheck_faults(nd)
        account_fail!(w, i, "A13", what)
    end
    native = account_native(w, fn.key.mi)
    isempty(native) || account_fail!(w, 0, "A12", native)
    ir = infer_ir(w.interp, fn.key)
    ir === nothing && return account_fail!(w, 0, "A2", "there is no code")
    fn.ir isa IRCode || return account_fail!(w, 0, "A2", "the ledger has no code")
    idx = account_compare(ir, fn.ir)
    idx == -1 || return account_fail!(w, idx, "A2", "the ledger has other code")
    claimed, ir = ir, isempty(nd.fault) ? typecheck_confirmed(nd) : ir      # from here on, only what is confirmed. (If nothing is, there is an A13 already)
    account_pointers!(w, claimed)
    n = length(ir.stmts)
    tickets = Vector{Ticket}[]
    ops = Vector{Op}[]
    for _ = 1:n
        push!(tickets, Ticket[])
        push!(ops, Op[])
    end
    for t in fn.tickets
        if 1 <= t.idx <= n
            push!(tickets[t.idx], t)
        else
            account_fail!(w, Int(t.idx), "A2", "a ticket for a statement that does not exist")
        end
    end
    c = fn.cfn
    if c === nothing || !(1 <= fn.number <= length(w.ledger.cfns)) || w.ledger.cfns[fn.number] !== c
        account_fail!(w, 0, "A9", "it was not translated")
        c = nothing
    else
        for b in c.blocks, op in b.ops
            1 <= op.idx <= n && push!(ops[op.idx], op)
        end
    end
    used = account_used(ir)
    origins = c === nothing ? Vector{Int}[] : account_origins(c, ops)
    for i = 1:n
        stmt = ir.stmts.stmt[i]
        account_constants!(w, claimed, i, stmt)
        claims = account_statement!(w, fn, ir, i, stmt, tickets[i])
        c === nothing && continue
        account_ops!(w, c, ir, i, stmt, claims, ops[i], i in used)
        account_values!(w, c, ir, i, stmt, claims, ops[i], i in used, origins)
    end
    c === nothing || account_flow!(w, c, ir)
    return nothing
end

# A15: no code that can run, of the program or of Julia, and no native code for it, has a shape that the compiler gets wrong. This does not ask if it is wrong here. It was written after
# `wrong_shape` of interface.jl, which is what the kernel asks, but asks in another way: it goes from the values to their uses.
function account_shape(w::AccountWalk, src::CodeInfo, ir::IRCode)
    any_try = false
    for x in src.code
        any_try |= (x isa Const ? x.val : x) isa EnterNode
    end
    any_try && return "a `try`"
    results = Any[]
    for block in ir.cfg.blocks, i in block.stmts
        x = ir.stmts.stmt[i]
        T = widenconst(ir.stmts.type[i])
        if x isa PhiNode
            # each way into the block has to bring a value, and there is no other way
            for from in block.preds
                k = 0
                for j = 1:length(x.edges)
                    x.edges[j] == from && isassigned(x.values, j) && (k = j)
                end
                k == 0 && return "a variable that may have no value"
                account_bools(Any[x.values[k]], ir, T) || return "a variable that is not always a `Bool`"
                account_join_bools(Any[argextype(x.values[k], ir)], T) || return "a variable with a part that is not always a `Bool`"
            end
            length(x.edges) == length(block.preds) || return "a variable with values from nowhere"
        elseif x isa Union{EnterNode,PhiCNode,UpsilonNode} || isexpr(x, :the_exception) || isexpr(x, :leave) || isexpr(x, :pop_exception)
            return "a `try`"
        elseif isexpr(x, :throw_undef_if_not)
            return "a variable that may have no value"
        elseif isexpr(x, :isdefined)
            isexpr(x.args[1], :static_parameter) || return "a variable that may have no value"
        elseif x isa ReturnNode
            isdefined(x, :val) && push!(results, x.val)
        elseif isexpr(x, :new) || isexpr(x, :splatnew)
            fields = T isa DataType && isconcretetype(T) && T.name !== Tuple.name ? Any[fieldtype(T, k) for k = 1:fieldcount(T)] : T isa DataType && T.name === Tuple.name ? nothing : Any[]
            for k = 2:length(x.args)
                fields === nothing && break
                if isexpr(x, :splatnew)
                    account_join_bools(Any[argextype(x.args[k], ir)], isconcretetype(T) ? Tuple{fields...} : Any) || return "a field that is not only for a `Bool` gets one"
                    continue
                end
                into = k - 1 <= length(fields) ? fields[k-1] : Any
                account_bools(Any[x.args[k]], ir, into) && account_join_bools(Any[argextype(x.args[k], ir)], into) || return "a field that is not only for a `Bool` gets one"
            end
        elseif isexpr(x, :call)
            f = singleton_type(argextype(x.args[1], ir))
            for a in x.args
                t = argextype(a, ir)
                f isa IntrinsicFunction && (account_16_bits(T) || account_16_bits(widenconst(t))) && return "arithmetic with 16 bits"
            end
            if f === setfield! || f === Core.ifelse
                S = widenconst(argextype(x.args[2], ir))
                into, from = T, 3
                if f === setfield!
                    name = length(x.args) >= 4 ? argextype(x.args[3], ir) : nothing
                    into, from = S isa DataType && isconcretetype(S) && name isa Const ? fieldtype(S, name.val) : Any, 4
                end
                for a in x.args[from:end]
                    account_bools(Any[a], ir, into) && account_join_bools(Any[argextype(a, ir)], into) || return "a place that is not only for a `Bool` gets one"
                end
            end
            f isa Builtin && f !== Core._apply_iterate && continue
            # (if all results have the same type, then a `Bool` in it was put there by a statement that is looked at itself)
            f isa IntrinsicFunction || T === Union{} || isconcretetype(T) || account_part_bools(Any[Tuple{T}], Union{}) || account_single_call(w, ir, x) ||
                return "a call whose result is not always a `Bool`"
            account_kinds(ir, x) || account_simple_methods(w, ir, x) || return "an argument that is a type, of which only the kind is known"
        end
    end
    account_bools(results, ir, Union{}) || return "a result that is not always a `Bool`"
    types = Any[argextype(x, ir) for x in results]
    return account_join_bools(types, Union{}) ? "" : "a result with a part that is not always a `Bool`"
end
# The same for the parts of values of the types `ts`, which become values of the type `T`. If all have the same type, then nothing is joined here
function account_join_bools(ts::Vector{Any}, @nospecialize(T))
    U = T === Union{} && !isempty(ts) ? widenconst(ts[1]) : T
    return all(t -> widenconst(t) === U, ts) || account_part_bools(ts, T)
end
# The same for what is in tuples and other objects, which the compiler takes apart: the types of all parts of all these values, by their place. The values themselves are not looked at here
function account_part_bools(ts::Vector{Any}, @nospecialize(T))
    parts = Pair{Vector{Int},Any}[]
    for t in (ts..., T)
        account_parts!(parts, Int[], widenconst(t))
    end
    for (at, t) in parts
        t === Bool && !isempty(at) || continue      # (`account_bools` looks at the values themselves)
        for (other, u) in parts
            # something else at the same place, or a place of which nothing is known
            u === Bool || (u === nothing ? length(other) <= length(at) && at[1:length(other)] == other && all(>(0), at) : map(abs, other) == map(abs, at)) && return false
        end
    end
    return true
end
# `nothing` as a type means that this part can be anything
function account_parts!(parts::Vector{Pair{Vector{Int},Any}}, at::Vector{Int}, @nospecialize(t))
    for u in uniontypes(t)
        u === Union{} && continue
        known = u isa DataType && (isconcretetype(u) || u.name === Tuple.name && !isvatuple(u))
        push!(parts, at => (known ? u : nothing))
        known && isstructtype(u) && length(at) < 10 || continue
        for i = 1:fieldcount(u)
            !ismutabletype(u) || isconst(u, i) || continue
            # (a negative number is a field of an object with an identity. It is not compared with what is not known at all, as all that is thrown is stored in such places)
            account_parts!(parts, Int[at..., ismutabletype(u) ? -i : i], fieldtype(u, i))
        end
    end
    return nothing
end
# Are all arguments, and the elements of all `x...`, something of which inference has the right type?
function account_kinds(ir::IRCode, call::Expr)
    n = singleton_type(argextype(call.args[1], ir)) === Core._apply_iterate ? 3 : length(call.args)     # after this, only elements
    for (k, a) in enumerate(call.args)
        t = argextype(a, ir)
        account_kind(t) && return false
        k <= n && continue
        T = widenconst(t)
        T <: Tuple && continue
        # nobody follows what other objects give as elements
        T isa DataType && (T <: Array || T <: Memory) && !account_kind(eltype(T)) || return false
    end
    return true
end
# Only one method can be called, and none of the arguments has a type for which the compiler makes several cases
function account_single_call(w::AccountWalk, ir::IRCode, call::Expr)
    ops = account_operands(ir, call, true)
    ops === nothing && return false
    ts = account_types(ops)
    any(t -> length(uniontypes(t)) > 1, ts) && return false
    ms = account_lookup(w, ts)
    return ms !== nothing && length(ms) == 1
end
# What inference says about such an argument only matters if a method has a type parameter
function account_simple_methods(w::AccountWalk, ir::IRCode, call::Expr)
    ops = account_operands(ir, call, true)
    if ops === nothing
        # the elements of `x...` are not known, so this can be any method of the function
        length(call.args) < 3 && return false
        ms = account_lookup(w, Any[widenconst(argextype(call.args[3], ir)), Vararg{Any}])
    else
        ms = account_lookup(w, account_types(ops))
    end
    ms === nothing && return false
    for m in ms
        m.method.sig isa UnionAll && return false
    end
    return !isempty(ms)
end
# These values, and one of the type `T`, are all a `Bool`, or none of them is one that was computed: a `Bool` in the source is not the result of a test
function account_bools(xs::Vector{Any}, ir::IRCode, @nospecialize(T))
    computed, all = false, T <: Bool
    for x in xs
        t = widenconst(argextype(x, ir))
        all &= t <: Bool
        t === Bool && (computed |= x isa Union{SSAValue,Argument})
    end
    return all || !computed
end
account_16_bits(@nospecialize(t)) = t isa DataType && isprimitivetype(t) && t <: AbstractFloat && Core.sizeof(t) == 2
# Can this be a `DataType`, `UnionAll` or `Union`, or a tuple with one, of which it is not known which one it is? (Larger types as `Any` are no such claim, and `Type{X}` is a matter of `account_unsure`)
function account_kind(@nospecialize(t))
    t isa Const && return false
    if t isa PartialStruct
        for f in t.fields
            account_kind(f) && return true
        end
        return false
    end
    t = unwrapva(t)
    t = t isa TypeVar ? t.ub : widenconst(t)
    for u in uniontypes(unwrap_unionall(t))
        (u === DataType || u === UnionAll || u === Union) && return true
        u isa DataType && u.name === Tuple.name || continue
        for p in u.parameters
            account_kind(p) && return true
        end
    end
    return false
end

# A14: nobody knows how long a pointer is valid
function account_pointers!(w::AccountWalk, ir::IRCode)
    for t in ir.argtypes
        account_pointer(t) && account_fail!(w, 0, "A14", "an argument is a pointer, or has one")
    end
    for i = 1:length(ir.stmts)
        account_pointer(ir.stmts.type[i]) && account_fail!(w, i, "A14", "the value is a pointer, or has one")
    end
    return nothing
end
# Is there a `Ptr` in the type, in one of its parameters, or in a field of a type of the program?
function account_pointer(@nospecialize(t))
    todo, seen = Any[widenconst(t)], IdSet{Any}()
    while !isempty(todo)
        x = unwrapva(pop!(todo))
        x isa TypeVar && (x = x.ub)
        x isa Type && !(x in seen) || continue
        length(seen) < 1000 || return true
        push!(seen, x)
        if x isa Union
            push!(todo, x.a, x.b)
        elseif x isa UnionAll
            push!(todo, x.var, x.body)
        elseif x isa DataType       # (a type as a value has a type that is none)
            x <: Ptr && return true
            base = account_in_base(x.name.module)
            base && account_in(x.name.name, Any[:Cstring, :Cwstring, :LLVMPtr]) && return true
            # an array has a pointer that only Julia uses
            base && append!(todo, x.parameters)
            base || append!(todo, Base.datatype_fieldtypes(x))
        end
    end
    return false
end

#########################
# The same code, twice  #
#########################

# The first statement in which they differ, 0 if it is something else, -1 if there is none
function account_compare(a::IRCode, b::IRCode)
    n = length(a.stmts)
    length(b.stmts) == n || return 0
    (length(a.new_nodes.stmts) == 0 && length(b.new_nodes.stmts) == 0) || return 0
    length(a.argtypes) == length(b.argtypes) || return 0
    for i = 1:length(a.argtypes)
        account_same_type(a.argtypes[i], b.argtypes[i]) || return 0
    end
    length(a.cfg.blocks) == length(b.cfg.blocks) || return 0
    for i = 1:length(a.cfg.blocks)
        x, y = a.cfg.blocks[i], b.cfg.blocks[i]
        (first(x.stmts) == first(y.stmts) && last(x.stmts) == last(y.stmts) && x.succs == y.succs && x.preds == y.preds) || return 0
    end
    for i = 1:n
        account_same(a.stmts.stmt[i], b.stmts.stmt[i]) || return i
        account_same_type(a.stmts.type[i], b.stmts.type[i]) || return i
        a.stmts.flag[i] & IR_FLAG_INBOUNDS == b.stmts.flag[i] & IR_FLAG_INBOUNDS || return i
    end
    return -1
end

function account_same_type(@nospecialize(t), @nospecialize(u))
    t === u && return true
    if t isa Const || u isa Const
        return t isa Const && u isa Const && account_same(t.val, u.val)
    end
    t, u = widenconst(t), widenconst(u)
    return t isa Type && u isa Type && t == u
end

# This never calls `==` for a value of the program, as that could be a method of the user
function account_same(@nospecialize(a), @nospecialize(b))
    a === b && return true
    typeof(a) === typeof(b) || return a isa Type && b isa Type && a == b
    if a isa Expr
        return a.head === (b::Expr).head && account_same_list(a.args, b.args)
    elseif a isa PhiNode
        return a.edges == (b::PhiNode).edges && account_same_list(a.values, b.values)
    elseif a isa PhiCNode
        return account_same_list(a.values, (b::PhiCNode).values)
    elseif a isa PiNode
        return account_same(a.val, (b::PiNode).val) && account_same_type(a.typ, b.typ)
    elseif a isa ReturnNode
        return isdefined(a, :val) && isdefined(b, :val) && account_same(a.val, (b::ReturnNode).val)
    elseif a isa UpsilonNode
        return isdefined(a, :val) && isdefined(b, :val) && account_same(a.val, (b::UpsilonNode).val)
    elseif a isa GotoIfNot
        return a.dest == (b::GotoIfNot).dest && account_same(a.cond, b.cond)
    elseif a isa QuoteNode
        return account_same(a.value, (b::QuoteNode).value)
    end
    return a isa Type && b isa Type && a == b
end
function account_same_list(a::Vector{Any}, b::Vector{Any})
    length(a) == length(b) || return false
    for i = 1:length(a)
        isassigned(a, i) == isassigned(b, i) || return false
        isassigned(a, i) && (account_same(a[i], b[i]) || return false)
    end
    return true
end

#############
# Constants #
#############

# A5: no tracked object comes from a global or a literal, or was found by inference
function account_constants!(w::AccountWalk, ir::IRCode, i::Int, @nospecialize(stmt))
    t = ir.stmts.type[i]
    t isa Const && account_changing_value(t.val) && account_fail!(w, i, "A5", "the value is a constant that can change")
    account_modules!(w, ir, i, stmt)
    if stmt isa Expr
        (stmt.head === :meta || stmt.head === :code_coverage_effect || stmt.head === :loopinfo) && return nothing
        for k = 1:length(stmt.args)
            stmt.head === :throw_undef_if_not && k == 1 && continue     # a name
            account_operand!(w, ir, i, stmt.args[k])
        end
    elseif stmt isa PhiNode || stmt isa PhiCNode
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && account_operand!(w, ir, i, stmt.values[k])
        end
    elseif stmt isa PiNode
        account_operand!(w, ir, i, stmt.val)
    elseif stmt isa ReturnNode || stmt isa UpsilonNode
        isdefined(stmt, :val) && account_operand!(w, ir, i, stmt.val)
    elseif stmt isa GotoIfNot
        account_operand!(w, ir, i, stmt.cond)
    elseif stmt isa GotoNode || stmt isa EnterNode
    else
        account_operand!(w, ir, i, stmt)
    end
    return nothing
end

# A module that is a constant is not a value of the program: everything can be reached from it. It is only there to say which global is meant
function account_modules!(w::AccountWalk, ir::IRCode, i::Int, @nospecialize(stmt))
    if stmt isa Expr
        stmt.head === :meta && return nothing
        named = account_named_global(ir, stmt) !== nothing
        for k = 1:length(stmt.args)
            named && k == 2 && continue
            account_is_module(ir, stmt.args[k]) && account_fail!(w, i, "A5", "a module as a value")
        end
    elseif stmt isa PhiNode || stmt isa PhiCNode
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && account_is_module(ir, stmt.values[k]) && account_fail!(w, i, "A5", "a module as a value")
        end
    elseif stmt isa PiNode || (stmt isa ReturnNode || stmt isa UpsilonNode) && isdefined(stmt, :val)
        account_is_module(ir, stmt.val) && account_fail!(w, i, "A5", "a module as a value")
    elseif !(stmt isa GlobalRef) && account_is_module(ir, stmt)
        account_fail!(w, i, "A5", "a module as a value")
    end
    return nothing
end
function account_is_module(ir::IRCode, @nospecialize(x))
    if x isa SSAValue
        1 <= x.id <= length(ir.stmts) || return false       # this is found elsewhere
        t = ir.stmts.type[x.id]
        return t isa Const && t.val isa Module
    end
    x isa QuoteNode && return x.value isa Module
    x isa GlobalRef || return x isa Module
    t = argextype(x, ir)
    return t isa Const && t.val isa Module
end

# The global that `M.x` or `getglobal(M, :x)` means, if the module and the name are known, else `nothing`
function account_named_global(ir::IRCode, stmt::Expr)
    stmt.head === :call && length(stmt.args) == 3 || return nothing
    f = singleton_type(argextype(stmt.args[1], ir))
    f === getproperty || f === Core.getglobal || return nothing
    mod, name = argextype(stmt.args[2], ir), argextype(stmt.args[3], ir)
    mod isa Const && name isa Const || return nothing
    mod, name = mod.val, name.val
    return mod isa Module && name isa Symbol ? GlobalRef(mod, name) : nothing
end

function account_operand!(w::AccountWalk, ir::IRCode, i::Int, @nospecialize(x))
    if x isa SSAValue
        1 <= x.id <= length(ir.stmts) || account_fail!(w, i, "A2", "an operand does not exist")
    elseif x isa Argument
        1 <= x.n <= length(ir.argtypes) || account_fail!(w, i, "A2", "an operand does not exist")
    elseif x isa GlobalRef
        t = argextype(x, ir)
        if !(t isa Const)
            account_fail!(w, i, "A5", str("the global `", x, "` is not constant"))
        elseif account_tracked_value(t.val)
            account_fail!(w, i, "A5", str("the global `", x, "` can change"))
        end
    elseif x isa Expr
        x.head === :static_parameter || x.head === :boundscheck || account_fail!(w, i, "A2", str("an operand of the form `", x.head, "`"))
    else
        account_tracked_value(x isa QuoteNode ? x.value : x) && account_fail!(w, i, "A5", "a literal can change")
    end
    return nothing
end

##############
# Statements #
##############

# What a statement is, for the rule A9. `target` is a builtin function, or `nothing` for a call of methods, whose cases are in `cases`
struct AccountOperand
    x::Any              # the operand, or the tuple that it is an element of
    element::Bool
    type::Any           # an element of the inference lattice
end
struct AccountCall
    target::Any
    operands::Vector{AccountOperand}
    claims::Vector{Tuple{Ticket,Vector{Any}}}   # each right ticket, with the types of its case
end

# A2: one ticket without a case, for a statement that is not the call of a method
function account_single!(w::AccountWalk, i::Int, ts::Vector{Ticket}, kind::UInt8)
    length(ts) == 1 || return account_fail!(w, i, "A2", str(length(ts), " tickets, not one"))
    t = ts[1]
    (t.kind === kind && t.n == 0 && t.id == 0 && t.callee === nothing) || account_fail!(w, i, "A2", "a ticket for something else")
    return nothing
end

# Looks at a statement and its tickets. Returns an `AccountCall` for a call that could be followed, else `nothing`
function account_statement!(w::AccountWalk, fn::KFn, ir::IRCode, i::Int, @nospecialize(stmt), ts::Vector{Ticket})
    if stmt isa Expr
        head = stmt.head
        head === :call && return account_call!(w, fn, ir, i, stmt, ts)
        if head === :new || head === :splatnew
            account_new!(w, fn, ir, i, stmt, ts)
            return nothing
        end
        if head === :isdefined && length(stmt.args) == 1 && account_parameter(ir, stmt.args[1])
            # is this type parameter known? It says nothing else, and runs nothing
            widenconst(ir.stmts.type[i]) === Bool || account_fail!(w, i, "A2", "`isdefined` with a result that is not a `Bool`")
        elseif !account_in(head, ACCOUNT_HEADS)
            account_fail!(w, i, "A2", str("the ledger cannot have a statement `", head, "`"))
        elseif head === :meta && !isempty(stmt.args) && (stmt.args[1] === :purity || isexpr(stmt.args[1], :purity))
            account_fail!(w, i, "A8", "a promise about effects")
        elseif head === :static_parameter && !account_parameter(ir, stmt)
            account_fail!(w, i, "A2", "a type parameter that does not exist")
        elseif head === :loopinfo && !account_plain_loop(stmt)
            account_fail!(w, i, "A8", "a promise about a loop")
        end
    elseif stmt isa EnterNode
        isdefined(stmt, :scope) && account_fail!(w, i, "A2", "the ledger cannot have a scope")
    elseif !(stmt === nothing || stmt isa GotoNode || stmt isa GotoIfNot || stmt isa ReturnNode || stmt isa PhiNode || stmt isa PiNode ||
             stmt isa PhiCNode || stmt isa UpsilonNode || stmt isa SSAValue || stmt isa Argument || stmt isa GlobalRef || stmt isa QuoteNode ||
             stmt isa Number || stmt isa Char || stmt isa String || stmt isa Type)
        account_fail!(w, i, "A2", str("the ledger cannot have a statement of the type ", typeof(stmt)))
    end
    account_single!(w, i, ts, T_FORM)
    return nothing
end

function account_parameter(ir::IRCode, @nospecialize(x))
    x isa Expr && x.head === :static_parameter && length(x.args) == 1 || return false
    n = x.args[1]
    return n isa Int && 0 < n && n <= length(ir.sptypes)
end

function account_plain_loop(stmt::Expr)
    for x in stmt.args
        x === nothing || x === Base.Symbol("julia.simdloop") || return false
    end
    return true
end

# A6: `new`. The type has to be known
function account_new!(w::AccountWalk, fn::KFn, ir::IRCode, i::Int, stmt::Expr, ts::Vector{Ticket})
    T = isempty(stmt.args) ? nothing : account_new_type(ir, stmt)
    T === nothing && return account_fail!(w, i, "A6", "a new object of a type that is not known")
    for x in stmt.args
        account_unsure(argextype(x, ir)) && return account_fail!(w, i, "A6", "a new object with a type that is not known")
    end
    if length(ts) == 1 && ts[1].kind === T_MAKER
        t = ts[1]
        (t.n == 0 && t.callee === nothing && t.id != 0 && Int(t.id) == fn.maker) ||
            return account_fail!(w, i, "A6", "the ticket is not that of the maker")
        for k in w.ledger.table.makers
            k.id == t.id || continue
            (k.method === fn.key.mi.def && fn.key.mi.specTypes <: k.types && k.makes === T.name && account_stored(w, k.method)) && return nothing
        end
        return account_fail!(w, i, "A6", str("this method is no maker of ", T))
    end
    account_single!(w, i, ts, T_FORM)
    (T <: Tuple || fieldcount(T) == 0 || !account_in_base(T.name.module)) ||
        return account_fail!(w, i, "A6", str("a new ", T, " outside of a maker"))
    (T <: Tuple || fieldcount(T) == 0 || account_constructs(fn.key.mi, T, w.world)) || account_fail!(w, i, "A6", str("a new ", T, ", and this is not one of its constructors"))
    return nothing
end
# A trusted function may rely on what a constructor makes sure of. So only that may use `new`: lowering calls its first argument `#ctor-self#`, which is later the last one but the arguments of the
# method if there are keywords. Other statements `new` come from macros. The type of a closure has no constructor, and its functions are named after the one around it
function account_constructs(mi::MethodInstance, T::DataType, world::UInt)
    account_closure(T, world) && return true
    m = mi.def::Method
    m.module === T.name.module || return false
    names = _uncompressed_ir(m).slotnames
    for (k, t) in enumerate(unwrap_unionall(mi.specTypes).parameters)
        k <= Int(m.nargs) && k <= length(names) && names[k] === Base.Symbol("#ctor-self#") || continue
        only_type(t) || continue
        u = unwrap_unionall(type_parameter(t))
        u isa DataType && u.name === T.name && return true
    end
    return false
end
# Lowering makes a parameter `x_type` for the type of a variable `x` that a closure uses, or puts the variable into a `Core.Box`. A struct of the program can have a name like that of a closure,
# but then it has a constructor, or other fields
function account_closure(T::DataType, world::UInt=Base.get_world_counter())
    supertype(T) === Function && T.name.singletonname !== T.name.name && !ismutabletype(T) || return false
    D = unwrap_unionall(T.name.wrapper)
    for (name, t) in zip(D.name.names, Base.datatype_fieldtypes(D))
        t === Core.Box || t isa TypeVar && str(t.name) == str(name, "_type") || return false
    end
    found = findall(Tuple{Type{T},Vararg{Any}}, Compiler.InternalMethodTable(world); limit=ACCOUNT_MAX_MATCHES)
    found === nothing && return false
    for match in found.matches
        c = unwrap_unionall(unwrap_unionall(match.method.sig).parameters[1])
        Base.isType(c) && (c = unwrap_unionall(type_parameter(c)); c isa DataType && c.name === T.name) && return false
    end
    return true
end
function account_new_type(ir::IRCode, stmt::Expr)
    t = argextype(stmt.args[1], ir)
    T = t isa Const ? t.val : t isa Core.TypeEgal ? type_parameter(t) : nothing
    return T isa DataType && isconcretetype(T) ? T : nothing
end

# What a call calls. `f(a, t...)` is the call of `f` with the elements of `t`. `nothing` if they are not known. For a tuple, `iterate` is
# never called. Even so, the plan only accepts that of Base in programs. The code of rows may also have that of Core, which is another function
function account_operands(ir::IRCode, stmt::Expr, in_row::Bool=false)
    args = stmt.args
    isempty(args) && return nothing
    ops = AccountOperand[]
    if singleton_type(argextype(args[1], ir)) !== Core._apply_iterate
        for x in args
            push!(ops, AccountOperand(x, false, argextype(x, ir)))
        end
        return ops
    end
    length(args) >= 3 || return nothing
    it = singleton_type(argextype(args[2], ir))
    (it === iterate || (in_row && it === Core.iterate)) || return nothing
    push!(ops, AccountOperand(args[3], false, argextype(args[3], ir)))
    for k = 4:length(args)
        t = argextype(args[k], ir)
        T = widenconst(t)
        (T isa DataType && T <: Tuple && T.name === Tuple.name) || return nothing
        np = length(T.parameters)
        for j = 1:np
            isvarargtype(T.parameters[j]) && return nothing
        end
        for j = 1:np
            e = T.parameters[j]
            if t isa Const
                e = Const(getfield(t.val, j))
            elseif t isa PartialStruct && length(t.fields) == np
                e = t.fields[j]
            end
            push!(ops, AccountOperand(args[k], true, e))
        end
    end
    return ops
end

# All combinations of the types, one for each `Union`
function account_cases(types::Vector{Any})
    cases = Vector{Any}[Any[]]
    for t in types
        us = uniontypes(t)
        more = Vector{Any}[]
        for c in cases, u in us
            length(more) < ACCOUNT_MAX_CASES || return nothing
            d = copy(c)
            push!(d, u)
            push!(more, d)
        end
        cases = more
    end
    return cases
end

# The types that dispatch sees, as interface.md has them for tickets: a type `T` as a value is seen as `Core.TypeEgal{T}`, which is what `widenconst` gives
function account_types(ops::Vector{AccountOperand})
    ts = Any[]
    for o in ops
        push!(ts, widenconst(o.type))
    end
    return ts
end

# Is there only one type that dispatch can see at run time?
account_known(@nospecialize(t)) = t !== Union{} && isdispatchelem(t)

# Can this operand be a type (or a tuple with one) for which inference has something else than the one type that dispatch sees? `Type{T}` is not the type of
# any object: that is `DataType`, `UnionAll`, `Union` or `Core.TypeofBottom`, and only if it is one of these, or is known exactly, can methods be found for it.
# With `wide`, `Type` is fine too: it has all of them.
function account_unsure(@nospecialize(t), wide::Bool=false)
    t isa Const && return false
    if t isa PartialStruct && widenconst(t) <: Tuple
        for f in t.fields
            account_unsure(isvarargtype(f) ? unwrapva(f) : f, wide) && return true
        end
        return isvatuple(widenconst(t)) && account_unsure(widenconst(t), wide)
    end
    for u in uniontypes(widenconst(t))
        u === Union{} && continue
        if u <: Type
            (isdispatchelem(u) || u === DataType || u === UnionAll || u === Union || u === Core.TypeofBottom || (wide && u === Type)) || return true
        elseif u <: Tuple
            v = unwrap_unionall(u)
            v isa DataType || return true
            for p in v.parameters
                p = isvarargtype(p) ? unwrapva(p) : p
                p isa TypeVar && (p = p.ub)
                p isa Type && account_unsure(p, wide) && return true
            end
        end
    end
    return false
end
function account_unsure_operand(ops::Vector{AccountOperand}, wide::Bool=false)
    for o in ops
        account_unsure(o.type, wide) && return true
    end
    return false
end

# Builtin functions and opaque closures run code of their own, also if a program defines a method for their types. Such an object can also be behind a larger type, like `Function`
account_dispatched(@nospecialize(t)) = t isa Union ? account_dispatched(t.a) && account_dispatched(t.b) : disjoint(t, Builtin) && disjoint(t, Core.OpaqueClosure)

function account_lookup(w::AccountWalk, types::Vector{Any})
    account_dispatched(types[1]) || return nothing
    r = findall(Tuple{types...}, method_table(w.interp); limit=ACCOUNT_MAX_MATCHES)
    r isa MethodLookupResult || return nothing
    ms = MethodMatch[]
    for m in r.matches
        push!(ms, m::MethodMatch)
    end
    return ms
end

# The arguments that are part of the key of a body, as they are constant symbols
function account_consts(m::Method, ops::Vector{AccountOperand})
    consts = Tuple{Int,Symbol}[]
    last = m.isva ? Int(m.nargs) - 1 : Int(m.nargs)
    for k = 1:min(last, length(ops))
        t = ops[k].type
        t isa Const || continue
        s = t.val
        s isa Symbol && push!(consts, (k, s))
    end
    return (consts...,)
end

function account_call!(w::AccountWalk, fn::KFn, ir::IRCode, i::Int, stmt::Expr, ts::Vector{Ticket})
    ir.stmts.flag[i] & IR_FLAG_INBOUNDS == 0 || account_fail!(w, i, "A8", "a call with `@inbounds`")
    ops = account_operands(ir, stmt)
    ops === nothing && return account_fail!(w, i, "A1", "a call that cannot be followed")
    for x in stmt.args
        account_unsure(argextype(x, ir)) && return account_fail!(w, i, "A1", "an operand is a type that is not known")
    end
    f = singleton_type(ops[1].type)
    none = Tuple{Ticket,Vector{Any}}[]
    if f isa IntrinsicFunction
        account_single!(w, i, ts, T_INTRINSIC)
        account_in(f, ACCOUNT_INTRINSICS) || return account_fail!(w, i, "A2", str("the ledger cannot have the intrinsic function `", f, "`"))
        return AccountCall(f, ops, none)
    elseif f isa Builtin
        account_single!(w, i, ts, T_BUILTIN)
        account_in(f, ACCOUNT_BUILTINS) || return account_fail!(w, i, "A1", str("`", f, "` can run code that is not in the ledger"))
        (f === getfield || f === setfield!) && account_field!(w, i, f, ops)
        if (f === isa || f === typeassert) && length(ops) == 3
            c = typecheck_const(ops[3].type)
            c !== nothing && c.val isa Type || account_fail!(w, i, "A14", str("a test with `", f, "`, and it is not known with which type"))
        end
        f === Core.getglobal && !(ir.stmts.type[i] isa Const) && account_fail!(w, i, "A5", "a global that is not constant")
        return AccountCall(f, ops, none)
    end
    types = account_types(ops)
    ref = account_named_global(ir, stmt)
    if ref !== nothing
        # what the method does is known, so this is a global like others
        account_single!(w, i, ts, T_FORM)
        ms = account_lookup(w, types)
        (ms !== nothing && length(ms) == 1 && ms[1].method === ACCOUNT_MODULE_FIELD && account_stored(w, ms[1].method)) ||
            account_fail!(w, i, "A1", "another method for the fields of modules", Tuple{types...})
        account_operand!(w, ir, i, ref)
        return AccountCall(f, ops, none)
    end
    if f === Core.:(!==) || f === Core.:(>:)
        # the compiler never calls the method, so it has to be the one that does the same
        account_single!(w, i, ts, T_FORM)
        ms = account_lookup(w, types)
        (length(ops) == 3 && ms !== nothing && length(ms) == 1 && ms[1].method.module === Core && account_stored(w, ms[1].method)) ||
            account_fail!(w, i, "A1", str("a method of `", f, "` that is not in the ledger"), Tuple{types...})
        return AccountCall(f, ops, none)
    elseif account_in(f, ACCOUNT_OWN_IDEA) || is_return_type(f)
        return account_fail!(w, i, "A1", str("the compiler has its own idea of `", f, "`"))
    end
    return account_methods!(w, fn, i, ops, types, ts)
end

# A1: the call of methods. Each case has one ticket, and all methods that can be found for the types as they are have one too
function account_methods!(w::AccountWalk, fn::KFn, i::Int, ops::Vector{AccountOperand}, types::Vector{Any}, ts::Vector{Ticket})
    sig = Tuple{types...}
    cases = account_cases(types)
    cases === nothing && return account_fail!(w, i, "A1", "too many combinations of types", sig)
    length(ts) == length(cases) || account_fail!(w, i, "A2", str(length(ts), " tickets for ", length(cases), " cases"), sig)
    for n = 1:length(ts)
        k = 0
        for t in ts
            t.n == n && (k += 1)
        end
        k == 1 || account_fail!(w, i, "A2", str(k, " tickets with the number ", n), sig)
    end
    claims = Tuple{Ticket,Vector{Any}}[]
    methods = Method[]
    for c in cases
        csig = Tuple{c...}
        known = account_dispatched(c[1])
        for t in c
            known &= account_known(t)
        end
        if !known
            account_fail!(w, i, "A1", "the types of a call are not known", csig)
            continue
        end
        ms = account_lookup(w, c)
        if ms === nothing || length(ms) != 1 || !ms[1].fully_covers
            account_fail!(w, i, "A1", "there is not one method", csig)
            continue
        end
        m, mi = ms[1].method, specialize_method(ms[1])
        push!(methods, m)
        found = nothing
        for t in ts
            t.callee isa FnKey && t.callee.mi === mi && (found = t; break)
        end
        if found === nothing
            account_fail!(w, i, "A1", "this method is not in the ledger", csig)
            continue
        end
        account_claim!(w, fn.key, i, found, m, FnKey(mi, account_consts(m, ops)))
        found.kind === T_ROW && account_conditions!(w, fn.ir, i, found, c, ops, csig)
        push!(claims, (found, c))
    end
    # the same question for all cases at once
    ms = account_lookup(w, types)
    if ms === nothing
        account_fail!(w, i, "A1", "too many methods", sig)
    else
        for match in ms
            # inference takes this one if there are more cases than it looks at
            length(cases) <= InferenceParams().max_union_splitting || account_right(sig, match) || account_fail!(w, i, "A1", "it is not sure what can be called", sig)
            account_in(match.method, methods) || account_fail!(w, i, "A1", "a further method can be called", match.spec_types)
        end
    end
    return AccountCall(nothing, ops, claims)
end

# A3: the conditions of a row
function account_conditions!(w::AccountWalk, ir::IRCode, i::Int, t::Ticket, types::Vector{Any}, ops::Vector{AccountOperand}, @nospecialize(sig))
    row = account_find_row(w.ledger, Int(t.id))
    row === nothing && return nothing       # `account_claim!` says it
    for (what, k) in row.premises
        if what === P_ANY_BITS
            T = k <= length(types) ? types[k] : Any
            T isa Core.TypeEgal && (T = type_parameter(T))
            fine = T isa DataType && (T <: Array) && account_any_bits(T.parameters[1])
        elseif what === P_NO_REFERENCE
            T = k <= length(types) ? types[k] : Any
            fine = T isa DataType && isconcretetype(T) && isbitstype(T)
        elseif what === P_COUNTABLE
            fine = k <= length(ops) && account_countable(ops[k].type)
        else
            info = what === P_IN_HANDLER ? compute_trycatch(ir) : nothing
            fine = info !== nothing && info.handler_at[i][2] != 0     # is the statement in a `catch` block?
        end
        fine || account_fail!(w, i, "A3", "a condition of the row does not hold", sig)
    end
    return nothing
end
# Is the length of this range known to be right, or negative? It is `stop - start + 1`, and only 2^64 elements give 0 where there are some
function account_countable(@nospecialize(t))
    T = widenconst(t)
    T === Base.OneTo{Int} && return true
    T === UnitRange{Int} || return false
    first = t isa Const ? getfield(t.val, :start) : t isa PartialStruct && t.fields[1] isa Const ? t.fields[1].val : nothing
    return first isa Int && first > typemin(Int)
end
# May the memory for an element have any bits? A reference is null at first. Of the types of Julia this lists those for which it is so
function account_any_bits(@nospecialize(T), depth::Int=0)
    T isa Type && T !== Union{} && depth < 10 || return false
    Base.allocatedinline(T) || return true
    if T isa Union
        return account_any_bits(T.a, depth) && account_any_bits(T.b, depth)
    end
    isconcretetype(T) || return false
    account_in(T, ACCOUNT_BITS) && return true
    isprimitivetype(T) && return false
    account_in_base(T.name.module) && !(T <: Tuple || T <: NamedTuple || T.name === unwrap_unionall(Pair).name || T.name === unwrap_unionall(Complex).name) && return false
    for k = 1:fieldcount(T)
        (k > 1 && fieldtype(T, k) === fieldtype(T, k - 1)) || account_any_bits(fieldtype(T, k), depth + 1) || return false
    end
    return true
end
const ACCOUNT_BITS = Any[Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, Float16, Float32, Float64, Char]

# Is it right what a ticket says about this method?
function account_claim!(w::AccountWalk, caller::FnKey, i::Int, t::Ticket, m::Method, key::FnKey)
    sig = key.mi.specTypes
    row = nothing
    has_row = false
    for r in w.ledger.table.rows
        r.method === m && (has_row = true)
        r.id == t.id && (row = r)
    end
    if t.kind === T_ROW
        t.callee === FnKey(key.mi) || account_fail!(w, i, "A2", "a row with constant arguments", sig)
        row isa Row || return account_fail!(w, i, "A3", "there is no such row", sig)
        row.method === m || return account_fail!(w, i, "A3", "the row is for another method", sig)
        sig <: row.types || return account_fail!(w, i, "A3", "the row is for other types", sig)
        push!(w.calls, (caller, key))
        what = get(w.rows, key.mi, nothing)
        if what === nothing
            what = account_row(w, row, key.mi)
            w.rows[key.mi] = what
        end
        n = startswith(what, "A12") ? 3 : 2
        isempty(what) || account_fail!(w, i, what[1:n], what[(n + 2):end], sig)
        return nothing
    end
    has_row && return account_fail!(w, i, "A3", "there is a row for this method", sig)
    t.id == 0 || account_fail!(w, i, "A2", "a number that means nothing", sig)
    if t.kind === T_BODY
        t.callee === key || return account_fail!(w, i, "A1", "the body is for other constant arguments", sig)
        haskey(w.ledger.fns, key) || return account_fail!(w, i, "A1", "the body is not in the ledger", sig)
        push!(w.calls, (caller, key))
        account_visit!(w, key)
    elseif t.kind === T_TRUSTED
        t.callee === FnKey(key.mi) || account_fail!(w, i, "A2", "a trusted method with constant arguments", sig)
        meta = own_meta(m)
        (meta isa OwnMeta && meta.trusted !== nothing) || account_fail!(w, i, "A1", "the method does not say that it is trusted", sig)
        account_in_base(m.module) && account_fail!(w, i, "A3", "a method of Julia that is trusted without a row", sig)
        # what the source says about effects is not covered by that
        promise = account_effect_promise(m)
        isempty(promise) || account_fail!(w, i, "A8", str("a trusted method: ", promise), sig)
        push!(w.calls, (caller, FnKey(key.mi)))
        isempty(promise) || return nothing
        what = get!(() -> account_reach(w, key.mi, true), w.trusted, key.mi)
        isempty(what) || account_fail!(w, i, "A12", str("below a trusted method: ", what), sig)
    else
        account_fail!(w, i, "A2", "a ticket for something else", sig)
    end
    return nothing
end

# A7: `getfield` and `setfield!`
function account_field!(w::AccountWalk, i::Int, @nospecialize(f), ops::Vector{AccountOperand})
    length(ops) >= 3 || return account_fail!(w, i, "A7", "a field without a name")
    name = ops[3].type
    name = name isa Const ? name.val : nothing
    for T in uniontypes(widenconst(ops[2].type))
        (T isa DataType && isconcretetype(T)) || return account_fail!(w, i, "A7", "a field of an object of a type that is not known")
        account_in_base(T.name.module) || continue
        if ismutabletype(T)
            (T.name === unwrap_unionall(RefValue).name && name === :x) || (T === Core.Box && name === :contents) ||
                return account_fail!(w, i, "A7", str("a field of a ", T))
        elseif T.name === unwrap_unionall(GenericMemoryRef).name || T.name === unwrap_unionall(Base.SubArray).name ||
               T.name === unwrap_unionall(Base.SubString).name
            return account_fail!(w, i, "A7", str("a field of a ", T))
        end
        f === setfield! && !ismutabletype(T) && return account_fail!(w, i, "A7", str("a store in a ", T))
    end
    return nothing
end

########
# Rows #
########

# A3: did Base have this method when it was built?
function account_stored(w::AccountWalk, m::Method)
    known = get(w.methods, m, nothing)
    if known === nothing
        known = account_in(m, ACCOUNT_METHODS)
        w.methods[m] = known
    end
    return known::Bool
end

# A3 and A4 for one instance of the method of a row: `""`, or the code and what is wrong. A method below that has a row of its own for these types is
# compared with that row
function account_row(w::AccountWalk, first::Row, mi::MethodInstance)
    what = account_row_methods(w, first)
    isempty(what) || return what
    seen = IdDict{Tuple{Int,FnKey},Nothing}()
    todo = Tuple{Row,FnKey}[(first, FnKey(mi))]
    seen[(first.id, FnKey(mi))] = nothing
    while !isempty(todo)
        row, key = pop!(todo)
        x = key.mi
        m = x.def::Method
        what = account_row_globals(w, row)
        isempty(what) || return what
        # A name that is a constant in the caller, like that of a field, is known in the method. If there is no code for this, the code for all names has to do
        ir = infer_ir(w.interp, key)
        ir === nothing && !isempty(key.consts) && (ir = infer_ir(w.interp, FnKey(x)))
        ir === nothing && return str("A4 no code for ", x)
        what = account_native(w, x)
        isempty(what) || return str("A12 in ", x, ": ", what)
        for i = 1:length(ir.stmts)
            stmt = ir.stmts.stmt[i]
            account_row_names(row, ir, stmt) || return str("A3 in ", x, ": a global that is not in the row")
            stmt isa Expr || continue
            if stmt.head !== :call
                what = account_row_form(row, m, stmt)
            else
                what = account_row_call!(w, row, m, ir, stmt, seen, todo, FnKey(x))
            end
            isempty(what) || return str("A4 in ", x, ": ", what)
        end
        length(seen) <= ACCOUNT_MAX_INSTANCES || return "A4 the row reaches too many methods"
    end
    return ""
end

# A3: the method of a row, and all on which it relies
function account_row_methods(w::AccountWalk, row::Row)
    account_stored(w, row.method) || return "A3 the method of the row is not from Base"
    for m in row.below
        account_stored(w, m) || return str("A3 the row relies on a method that is not from Base: ", m)
    end
    return ""
end

# `(:memmove,)` is called "memmove" in a record. A function of a library, `(:f, "lib")`, has no shorter name
function account_c_name(@nospecialize(x))
    x isa Expr && x.head === :tuple && length(x.args) == 1 || return str(x)
    f = x.args[1]
    return f isa QuoteNode && f.value isa Symbol ? str(f.value) : str(x)
end

# Statements other than calls that can run code
function account_row_form(row::Row, m::Method, stmt::Expr)
    head = stmt.head
    if head === :foreigncall
        name = str(stmt.args[1])
        for (n, runs_julia) in row.foreign
            (n == name || n == account_c_name(stmt.args[1])) && return runs_julia ? str("the C function ", name, " may call Julia") : ""
        end
        return str("the C function ", name, " is not in the record")
    elseif head === :invoke || head === :invoke_modify
        return "`invoke`"
    elseif head === :new_opaque_closure || head === :opaque_closure_method
        return "an opaque closure"
    elseif head === :cfunction
        return "a function for C"
    end
    return ""
end

# The types that a method is found with are an intersection, which is not always right
account_right(@nospecialize(sig), match::MethodMatch) = match.fully_covers && match.spec_types == sig || meets(sig, match.method.sig, match.spec_types)

function account_row_call!(w::AccountWalk, row::Row, m::Method, ir::IRCode, stmt::Expr,
                           seen::IdDict{Tuple{Int,FnKey},Nothing}, todo::Vector{Tuple{Row,FnKey}}, from::FnKey)
    ops = account_operands(ir, stmt, true)
    if ops === nothing
        # `(x...,)` makes a tuple of the elements of an array or a tuple, without a call of `iterate`
        g = length(stmt.args) >= 4 ? singleton_type(argextype(stmt.args[3], ir)) : nothing
        types = g isa Builtin && account_runs_nothing(g) ? account_splat(ir, stmt) : nothing
        types === nothing && return "`f(x...)` where the elements of `x` are not known"
        for t in types
            account_unsure(isvarargtype(t) ? unwrapva(t) : t, true) && return "an operand is a type that is not known"
        end
        return ""
    end
    account_unsure_operand(ops, true) && return "an operand is a type that is not known"
    f = singleton_type(ops[1].type)
    if f isa IntrinsicFunction
        return account_plain_intrinsic(f) ? "" : str("the intrinsic function `", f, "`")
    elseif f isa Builtin
        return account_in(f, ACCOUNT_BUILTINS) || account_in(f, ACCOUNT_ROW_BUILTINS) ? "" : str("a call of `", f, "`")
    end
    types = account_types(ops)
    cases = account_cases(types)
    cases === nothing && (cases = Vector{Any}[types])
    for c in cases
        never = false
        for t in c
            never |= t === Union{}
        end
        never && continue
        account_known(c[1]) && account_dispatched(c[1]) || return str("a call of something that is not known: ", Tuple{c...})
        ms = account_lookup(w, c)
        ms === nothing && return str("too many methods for ", Tuple{c...})
        for match in ms
            account_right(Tuple{c...}, match) || return str("it is not sure what can be called by ", Tuple{c...})
            push!(w.calls, (from, FnKey(specialize_method(match))))
            what = account_row_method!(w, row, match, account_consts(match.method, ops), seen, todo)
            isempty(what) || return what
        end
    end
    return ""
end

function account_row_method!(w::AccountWalk, row::Row, match::MethodMatch, consts::Tuple, seen::IdDict{Tuple{Int,FnKey},Nothing}, todo::Vector{Tuple{Row,FnKey}})
    m = match.method
    (m === row.method || account_in(m, row.below)) || return str("this method is not in the record: ", m, " for ", match.spec_types)
    x = specialize_method(match)
    next = row
    if m !== row.method
        for r in w.ledger.table.rows
            r.method === m && x.specTypes <: r.types || continue
            length(r.premises) == 0 || account_in(m, row.needs) || return str("this method has a condition, and the record says nothing about it: ", m)
            what = account_row_methods(w, r)
            isempty(what) || return what
            next = r
        end
    end
    key = FnKey(x, consts)
    haskey(seen, (next.id, key)) && return ""
    seen[(next.id, key)] = nothing
    push!(todo, (next, key))
    return ""
end

# A3: the globals that the row has are what they were when the table was made. This asks the runtime, in the world of the check
account_binding(ref::GlobalRef) = isdefined(ref.mod, ref.name) && isconst(ref.mod, ref.name) ? Core.svec(getglobal(ref.mod, ref.name)) : nothing
function account_row_globals(w::AccountWalk, row::Row)
    known = get(w.globals, row.id, nothing)
    known === nothing || return known
    what = ""
    for g in row.globals
        now = Core.invoke_in_world(w.world, account_binding, g.ref)
        (now isa SimpleVector ? g.known && now[1] === g.value : !g.known) && continue
        what = str("A3 the row relies on another value of the global ", g.ref.name)
    end
    w.globals[row.id] = what
    return what
end
# and the row has all globals of this statement
function account_row_names(row::Row, ir::IRCode, @nospecialize(stmt))
    if stmt isa Expr
        stmt.head === :foreigncall && return true       # this has its own list
        for x in stmt.args
            account_row_names(row, ir, x) || return false
        end
        ref = account_named_global(ir, stmt)
        return ref === nothing || account_row_names(row, ir, ref)
    end
    stmt isa ReturnNode && return !isdefined(stmt, :val) || account_row_names(row, ir, stmt.val)
    stmt isa GotoIfNot && return account_row_names(row, ir, stmt.cond)
    stmt isa GlobalRef || return true
    for g in row.globals
        g.ref.mod === stmt.mod && g.ref.name === stmt.name && return true
    end
    return false
end

###############
# Native code #
###############

# A12: the compiler may make its code for larger types than those of the call: `x::Type` for `Int`, `x::Function` for `sin`, `x::Integer` with `@nospecialize`.
# That is only right if inference is right for these types, and it is not where it looks for the methods of a call for an operand like in `account_unsure`.
# `""`, or what is wrong. Looks at everything that inference can look at.
account_native(w::AccountWalk, mi::MethodInstance) = get!(() -> account_reach(w, mi, false), w.native, mi)

# The instance for which the compiler makes the code for `x`, `nothing` if it is this one, or what is wrong
function account_larger(x::MethodInstance)
    m = x.def::Method
    sig = Compiler.get_compileable_sig(m, x.specTypes, x.sparam_vals)
    (sig === nothing || sig === x.specTypes) && return nothing
    now = unwrap_unionall(sig).parameters
    for (i, t) in enumerate(unwrap_unionall(x.specTypes).parameters)
        t === typeof(Union{}) && (i > length(now) || now[i] !== t) && return "one code for `Union{}` and other types"
    end
    return specialize_method(m, sig, Base.typeintersect_env(sig, m.sig)[2]::SimpleVector)
end

# With `trusted`, this is about all that a trusted method calls, too. The methods of the program in it may not promise anything, as the compiler would rely on it. This can only be
# known if each call is, so then `strict` is true for the instances that are really called. The code for more types is as before
function account_reach(w::AccountWalk, mi::MethodInstance, trusted::Bool)
    # the last one: is it called below a method of Julia with a promise? That promise is not for code of the program
    seen, todo = IdDict{Tuple{FnKey,Bool,Bool},Nothing}(), Tuple{FnKey,Bool,Bool}[]
    function visit(from, key::FnKey, strict::Bool, promised::Bool)
        for (k, s) in ((key, strict), (account_larger(key.mi), false))
            k isa MethodInstance && (k = FnKey(k))
            k isa String && return k
            k === nothing && continue
            from === nothing || push!(w.calls, (from, k))
            (haskey(seen, (k, s, promised)) || haskey(seen, (k, true, promised))) && continue
            k === key && !strict && from === nothing && continue    # somebody else looks at this one
            seen[(k, s, promised)] = nothing
            push!(todo, (k, s, promised))
        end
        return ""
    end
    what = visit(nothing, FnKey(mi), trusted, false)
    while isempty(what) && !isempty(todo)
        key, strict, promised = pop!(todo)
        x = key.mi
        m = x.def::Method
        length(seen) <= ACCOUNT_MAX_INSTANCES || return "the code for all types reaches too much"
        if trusted && !account_stored(w, m)
            isdefined(m, :generator) && return str(m, " is generated")
            isdefined(m, :source) && m.source !== nothing || return str(m, " has no source")
            what = account_effect_promise(m)
            isempty(what) || return str(m, ": ", what)
            promised && return str("a method of Julia with a promise about its effects reaches ", m)
        end
        promised |= trusted && (!isdefined(m, :source) || m.source === nothing || !isempty(account_effect_promise(m)))
        ir = infer_ir(w.interp, key)
        ir === nothing && return str("no code for ", x)
        for i = 1:length(ir.stmts)
            stmt = ir.stmts.stmt[i]
            trusted && stmt isa EnterNode && return str("a handler that the compiler may leave out in ", x)
            stmt isa Expr || continue
            next = FnKey[]
            if stmt.head === :call
                what = account_reach_call!(w, next, m, ir, i, stmt, strict)
            elseif strict && stmt.head === :foreigncall
                what = account_reach_c(stmt)
            elseif strict && !account_in(stmt.head, ACCOUNT_HEADS) && !account_in(stmt.head, ACCOUNT_REACH_HEADS)
                what = str("`", stmt.head, "`")
            end
            for y in next
                isempty(what) && (what = visit(key, y, strict, promised))
            end
            isempty(what) || return str(what, " in ", x)
        end
    end
    return what
end
const ACCOUNT_REACH_HEADS = Symbol[:new, :splatnew, :isdefined, :gc_preserve_begin, :gc_preserve_end, :foreignglobal, :copyast, :inbounds, :aliasscope, :popaliasscope,
    :inline, :noinline]

# A function that a call or somebody else can run with these types. False if it is not known what this is
function account_reach_types!(w::AccountWalk, next::Vector{FnKey}, types::Vector{Any}, limit::Int=ACCOUNT_MAX_MATCHES, ops::Vector{AccountOperand}=AccountOperand[])
    for t in types
        t === Union{} && return true
    end
    account_dispatched(types[1]) || return false
    r = findall(Tuple{types...}, method_table(w.interp); limit)
    r isa MethodLookupResult || return false
    for match in r.matches
        account_right(Tuple{types...}, match::MethodMatch) || return false
        push!(next, FnKey(specialize_method(match), account_consts(match.method, ops)))
    end
    return true
end
function account_reach_object!(w::AccountWalk, next::Vector{FnKey}, @nospecialize(t))
    f = singleton_type(t)
    f isa IntrinsicFunction && return account_plain_intrinsic(f)
    f isa Builtin && return account_runs_nothing(f)
    for u in uniontypes(widenconst(t))
        account_reach_types!(w, next, Any[u, Vararg{Any}]) || return false
    end
    return true
end

function account_reach_c(stmt::Expr)
    f = stmt.args[1]
    isexpr(f, :tuple) && length(f.args) == 1 && f.args[1] isa QuoteNode && account_in(f.args[1].value, ACCOUNT_C_FUNCTIONS) && return ""
    return str("the C function ", f, " may run Julia code")
end

# At least as many methods as inference looks at. With more than these it knows nothing about the call. For a call with keyword arguments it is asked for the function itself
function account_limit(w::AccountWalk, m::Method, types::Vector{Any})
    f = types[1]
    f === typeof(Core.kwcall) && length(types) > 2 && (f = types[3])
    n = Compiler.get_max_methods_for_module(m.module)
    return max(16, n === nothing ? 0 : n, Compiler.get_max_methods(w.interp, singleton_type(f)))
end

const ACCOUNT_UNKNOWN = "it is not known what is called"

# The types of the operands of `f(x...)` if each `x` is a tuple or an array, with `Vararg` at the end if their number is not known
function account_splat(ir::IRCode, stmt::Expr)
    singleton_type(argextype(stmt.args[2], ir)) === iterate || return nothing
    types = Any[widenconst(argextype(stmt.args[3], ir))]
    rest = nothing
    for k = 4:length(stmt.args)
        T = widenconst(argextype(stmt.args[k], ir))
        T isa DataType || return nothing
        if T.name === Tuple.name
            es = T.parameters
        elseif T <: Array || T <: GenericMemory
            es = Core.svec(Vararg{Base.eltype(T)})
        else
            return nothing
        end
        for e in es
            if rest === nothing && !isvarargtype(e)
                push!(types, e)
            else
                rest = Union{rest === nothing ? Union{} : rest, isvarargtype(e) ? unwrapva(e) : e}
            end
        end
    end
    rest === nothing || push!(types, Vararg{rest})
    return types
end

function account_reach_call!(w::AccountWalk, next::Vector{FnKey}, m::Method, ir::IRCode, i::Int, stmt::Expr, strict::Bool)
    unsure = "an operand is a type that is not known,"
    ops = account_operands(ir, stmt, true)
    if ops === nothing
        length(stmt.args) >= 4 || return "`f(x...)`"
        f = singleton_type(argextype(stmt.args[3], ir))
        fine = f isa Builtin && account_runs_nothing(f)
        types = f isa Builtin && !fine ? nothing : account_splat(ir, stmt)
        if types isa Vector{Any}
            for t in types
                account_unsure(isvarargtype(t) ? unwrapva(t) : t, true) && return unsure
            end
            fine || account_reach_types!(w, next, types, strict ? ACCOUNT_MAX_MATCHES : account_limit(w, m, types)) || !strict || return ACCOUNT_UNKNOWN
            return account_own_idea(w, f, next)
        end
        strict || return "`f(x...)`"
        account_reach_object!(w, next, argextype(stmt.args[3], ir)) || return ACCOUNT_UNKNOWN
        it = widenconst(argextype(stmt.args[2], ir))
        for k = 4:length(stmt.args)
            t = widenconst(argextype(stmt.args[k], ir))
            account_unsure(t, true) && return unsure
            account_reach_types!(w, next, Any[it, t]) && account_reach_types!(w, next, Any[it, t, Any]) || return ACCOUNT_UNKNOWN
        end
        return ""
    end
    f = singleton_type(ops[1].type)
    for o in ops
        account_unsure(o.type, true) || continue
        # `Vector{T}` for a parameter `T` is again such a type, and a comparison only matters if inference has its result
        f === Core.apply_type && account_parameter_type(o.type) && continue
        f === (===) && !(ir.stmts.type[i] isa Const) && continue
        return unsure
    end
    f isa IntrinsicFunction && return account_plain_intrinsic(f) ? "" : str("a call of `", f, "`")
    if f isa Builtin
        account_runs_nothing(f) && return ""
        strict && account_in(f, ACCOUNT_CALLERS) || return str("a call of `", f, "`")
        for k = 2:length(ops)
            account_reach_object!(w, next, ops[k].type) || return ACCOUNT_UNKNOWN
        end
        return ""
    end
    types = account_types(ops)
    cases = account_cases(types)
    for c in (cases === nothing ? Vector{Any}[types] : cases)
        account_reach_types!(w, next, c, strict ? ACCOUNT_MAX_MATCHES : account_limit(w, m, c), strict ? ops : AccountOperand[]) || !strict || return ACCOUNT_UNKNOWN
    end
    return account_own_idea(w, f, next)
end
# If the compiler does not ask for the method, only one of Julia does the same as what it does. For `!==` and `>:` these are the ones in Core
function account_own_idea(w::AccountWalk, @nospecialize(f), next::Vector{FnKey})
    account_in(f, ACCOUNT_OWN_IDEA) || is_return_type(f) || return ""
    for key in next
        m = key.mi.def::Method
        account_stored(w, m) && (!(f === Core.:(!==) || f === Core.:(>:)) || m.module === Core) || return str("the compiler has its own idea of `", f, "`, and does not run ", m)
    end
    return ""
end

# `Type{T} where T<:B`, for a `B` that says nothing about types of types
function account_parameter_type(@nospecialize(t))
    t isa UnionAll && Base.isTypeEq(t.body) && type_parameter(t.body) === t.var && t.var.lb === Union{} || return false
    todo = Any[t.var.ub]
    n = 0
    while !isempty(todo)
        x = pop!(todo)
        (n += 1) <= 1000 || return false
        if x isa TypeVar
            push!(todo, x.lb, x.ub)
        elseif x isa UnionAll
            push!(todo, x.var, x.body)
        elseif x isa Union
            push!(todo, x.a, x.b)
        elseif isvarargtype(x)
            push!(todo, unwrapva(x))
        elseif x isa Type && x !== Union{}
            x <: Type && return false
            x isa DataType && append!(todo, x.parameters)
        end
    end
    return true
end

# A12: no method reaches itself with types that inference would replace by simpler ones, which are larger. If there is another method on the way, they are compared
# with the signature instead of the call before
function account_recursion!(w::AccountWalk)
    next = IdDict{MethodInstance,IdSet{MethodInstance}}()
    many = IdDict{Method,IdSet{MethodInstance}}()
    for (a, b) in w.calls
        push!(get!(() -> IdSet{MethodInstance}(), next, a.mi), b.mi)
        for x in (a.mi, b.mi)
            push!(get!(() -> IdSet{MethodInstance}(), many, x.def::Method), x)
        end
    end
    depth = InferenceParams().tuple_complexity_limit_depth
    for (from, _) in next
        m = from.def::Method
        length(many[m]) > 1 || continue
        n = 1 + length(unwrap_unionall(m.sig).parameters)
        below, todo = IdSet{MethodInstance}(), MethodInstance[from]
        while !isempty(todo)
            at = pop!(todo)
            haskey(next, at) || continue
            for to in next[at]
                if to.def === m && to !== from
                    t = to.specTypes
                    same = t === Compiler.limit_type_size(t, from.specTypes, Union{}, depth, n)
                    at.def === m || (same &= t === Compiler.limit_type_size(t, m.sig, m.sig, depth, n))
                    same || return account_fail!(w, 0, "A12", str("a method calls itself with types that grow: ", m), t)
                end
                to in below || (push!(below, to); push!(todo, to))
            end
        end
    end
    return nothing
end

##################
# Stores (A16)   #
##################

# The compiler can move the message to the collector that `y` is now in `x` out of a loop if `x` and `y` are the same in each round. So: when a store runs, and it can have run before, then `x` or `y`
# did not exist then. This asks if there is a way in the code from the store back to it that does not go through the statement which makes the object. stores.jl asks the same with loops.
struct AccountStore
    number::Int         # the body
    idx::Int
    x::Any              # a value of the body, or `nothing` if it is not known
    y::Any
end

function account_stores!(w::AccountWalk)
    L = w.ledger
    n = length(L.order)
    calls = Vector{Tuple{Int,Int}}[Tuple{Int,Int}[] for _ = 1:n]
    for fn in L.order, t in fn.tickets
        t.kind === T_BODY && push!(calls[L.fns[t.callee].number], (fn.number, Int(t.idx)))
    end
    again = account_again(L, calls)
    todo, seen = AccountStore[], IdDict{Any,Nothing}()
    for fn in L.order
        w.name = cfn_name(fn.key, fn.number)
        account_find_stores!(w, fn, todo)
    end
    w.name = ""
    while !isempty(todo)
        s = pop!(todo)
        haskey(seen, s) && continue
        seen[s] = nothing
        fn = L.order[s.number]
        here = account_returns(fn.ir, s.idx, 0)
        here || again[s.number] || continue
        account_made_anew(w, fn, s.idx, s.x) || account_made_anew(w, fn, s.idx, s.y) || account_ask_callers!(w, s, here, calls[s.number], todo)
    end
    return nothing
end
# Neither object was made since the last time. If both are arguments, or one is and nothing is known of the other, then the callers say if they are the same each time
function account_ask_callers!(w::AccountWalk, s::AccountStore, here::Bool, callers::Vector{Tuple{Int,Int}}, todo::Vector{AccountStore})
    fn = w.ledger.order[s.number]
    a, b = account_from_outside(fn, s.x), account_from_outside(fn, s.y)
    (here || a == 0 && b == 0 || account_calls_itself(w, s.number)) && return account_fail!(w, s.idx, "A16", str("a reference is stored in a loop, in ", cfn_name(fn.key, fn.number)))
    for (j, idx) in callers
        above = w.ledger.order[j]
        ops = account_operands(above.ir, above.ir.stmts.stmt[idx])
        push!(todo, AccountStore(j, idx, a == 0 ? nothing : account_origin(w, above, ops, a), b == 0 ? nothing : account_origin(w, above, ops, b)))
    end
    return nothing
end
function account_calls_itself(w::AccountWalk, number::Int)
    todo, seen = Int[number], BitSet()
    while !isempty(todo)
        for t in w.ledger.order[pop!(todo)].tickets
            t.kind === T_BODY || continue
            to = w.ledger.fns[t.callee].number
            to == number && return true
            to in seen || (push!(seen, to); push!(todo, to))
        end
    end
    return false
end
# Which bodies can run more than once? Take away those that nothing calls any more, until all that is left calls itself or is called by something that does. Then add what is called in a loop
function account_again(L::Ledger, calls::Vector{Vector{Tuple{Int,Int}}})
    n = length(calls)
    below = Vector{Int}[Int[] for _ = 1:n]
    left = Int[length(c) for c in calls]
    todo, again = Int[], fill!(Vector{Bool}(undef, n), true)
    for i = 1:n
        for (j, _) in calls[i]
            push!(below[j], i)
        end
        left[i] == 0 && push!(todo, i)
    end
    while !isempty(todo)
        i = pop!(todo)
        again[i] = false
        for k in below[i]
            (left[k] -= 1) == 0 && push!(todo, k)
        end
    end
    for i = 1:n, (j, idx) in calls[i]
        account_returns(L.order[j].ir, idx, 0) && push!(todo, i)
    end
    while !isempty(todo)
        i = pop!(todo)
        fresh = !again[i]
        again[i] = true
        fresh && append!(todo, below[i])
    end
    return again
end

# Can the statement `idx` run again after it has run, without that the statement `not` runs in between?
function account_returns(ir::IRCode, idx::Int, not::Int)
    blocks = ir.cfg.blocks
    home = findfirst(b -> idx in b.stmts, blocks)::Int
    skip = not == 0 ? 0 : findfirst(b -> not in b.stmts, blocks)::Int
    # in the same block, the way from its start to `idx` goes through `not`, unless it is behind it
    skip == home && not >= idx && return true
    todo, seen = copy(blocks[home].succs), BitSet()
    while !isempty(todo)
        b = pop!(todo)
        (b == skip || b in seen) && continue
        b == home && return true
        push!(seen, b)
        append!(todo, blocks[b].succs)
    end
    return false
end

# The value before statements that only pass it on
function account_origin(w::AccountWalk, fn::KFn, ops::Vector{AccountOperand}, k::Int)
    ops[k].element && return nothing
    x = ops[k].x
    while x isa SSAValue
        stmt = fn.ir.stmts.stmt[x.id]
        if stmt isa PiNode
            x = stmt.val
        elseif isexpr(stmt, :call)
            i = 0
            for t in fn.tickets
                t.idx == x.id || continue
                j = t.kind === T_BODY ? account_gives_back(w.ledger.fns[t.callee]) : 0
                i = j == 0 || i != 0 && i != j ? -1 : j
                i == -1 && break
            end
            i > 0 || return x
            args = account_operands(fn.ir, stmt)
            args[i].element && return x
            x = args[i].x
        else
            return x
        end
    end
    return x
end
# The argument that is the result of this body, whatever happens in it, or 0
function account_gives_back(fn::KFn)
    all = Int[]
    for i = 1:length(fn.ir.stmts)
        r = fn.ir.stmts.stmt[i]
        r isa ReturnNode && isdefined(r, :val) || continue
        x = r.val
        while x isa SSAValue && fn.ir.stmts.stmt[x.id] isa PiNode
            x = fn.ir.stmts.stmt[x.id].val
        end
        push!(all, account_from_outside(fn, x))
    end
    return isempty(all) || any(!=(all[1]), all) ? 0 : all[1]
end
# The number of an argument that is passed on its own
function account_from_outside(fn::KFn, @nospecialize(x))
    x isa Argument || return 0
    m = fn.key.mi.def::Method
    return m.isva && x.n == length(fn.ir.argtypes) ? 0 : x.n
end

# Between two runs of the statement `idx`, is `x` always created again?
function account_made_anew(w::AccountWalk, fn::KFn, idx::Int, @nospecialize(x), depth::Int=0)
    x isa SSAValue && depth < 6 || return false
    account_returns(fn.ir, idx, x.id) && return false
    stmt = fn.ir.stmts.stmt[x.id]
    stmt isa PhiNode || return account_creates(w, fn, x, depth, _ -> false)
    # each value has to be created again before it gets here again
    home = findfirst(b -> x.id in b.stmts, fn.ir.cfg.blocks)::Int
    for k = 1:length(stmt.values)
        isassigned(stmt.values, k) || return false
        account_made_between(w, fn, home, Int(stmt.edges[k]), stmt.values[k], depth + 1) || return false
    end
    return true
end
# Is `y` created on each way from the start of the block `from` to the end of the block `to`?
function account_made_between(w::AccountWalk, fn::KFn, from::Int, to::Int, @nospecialize(y), depth::Int)
    while y isa SSAValue && fn.ir.stmts.stmt[y.id] isa PiNode
        y = fn.ir.stmts.stmt[y.id].val
    end
    y isa SSAValue && !(fn.ir.stmts.stmt[y.id] isa PhiNode) && account_creates(w, fn, y, depth, _ -> false) || return false
    id = y.id
    made = 0
    for b = 1:length(fn.ir.cfg.blocks)
        id in fn.ir.cfg.blocks[b].stmts && (made = b)
    end
    return !account_way_between(fn.ir, from, to, made)
end
# Is there a way from the start of the block `from` to the end of the block `to` that does not go through the block `not`?
function account_way_between(ir::IRCode, from::Int, to::Int, not::Int)
    todo, seen = Int[from], BitSet()
    while !isempty(todo)
        b = pop!(todo)
        (b == not || b in seen) && continue
        b == to && return true
        push!(seen, b)
        append!(todo, ir.cfg.blocks[b].succs)
    end
    return false
end
# Is `x` always an object that this statement makes, or that a call makes which does the same? `phi` says it for the values of a phi node
function account_creates(w::AccountWalk, fn::KFn, @nospecialize(x), depth::Int, phi)
    x isa SSAValue && depth < 6 || return false
    stmt = fn.ir.stmts.stmt[x.id]
    stmt isa PiNode && return account_creates(w, fn, stmt.val, depth, phi)
    if stmt isa PhiNode
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && phi(stmt.values[k]) || return false
        end
        return true
    end
    all(u -> u isa DataType && isconcretetype(u) && ismutabletype(u), uniontypes(widenconst(fn.ir.stmts.type[x.id]))) || return false
    isexpr(stmt, :new) && return true
    isexpr(stmt, :call) || return false
    n = 0
    for t in fn.tickets
        t.idx == x.id || continue
        n += 1
        if t.kind === T_BODY
            callee = w.ledger.fns[t.callee]
            for i = 1:length(callee.ir.stmts)
                r = callee.ir.stmts.stmt[i]
                r isa ReturnNode && isdefined(r, :val) || continue
                account_result_is_new(w, callee, r.val, depth + 1) || return false
            end
        elseif t.kind === T_ROW
            # a result that is no new object comes from an argument, and then its type can be found there
            row = account_find_row(w.ledger, Int(t.id))
            row === nothing && return false
            row.ret == RET_NEW || row.ret > 0 && account_no_way(account_operands(fn.ir, stmt), widenconst(fn.ir.stmts.type[x.id])) || return false
        else
            return false
        end
    end
    return n > 0
end
# Is no object of the type `T` an operand, or in one?
function account_no_way(ops::Union{Nothing,Vector{AccountOperand}}, @nospecialize(T))
    ops === nothing && return false
    all, k = Any[], 0
    for o in ops
        append!(all, uniontypes(widenconst(o.type)))
    end
    while k < length(all)
        k += 1
        u = all[k]
        (account_silent(u) || u === String || isbitstype(u) || u <: Type) && continue
        u isa DataType && isconcretetype(u) && disjoint(u, T) && k < 40 || return false
        for F in (u <: Union{GenericMemory,GenericMemoryRef} ? (eltype(u),) : fieldtypes(u)), v in uniontypes(F)
            any(==(v), all) || push!(all, v)
        end
    end
    return true
end
account_result_is_new(w::AccountWalk, fn::KFn, @nospecialize(x), depth::Int) = account_creates(w, fn, x, depth, y -> account_result_is_new(w, fn, y, depth + 1))
function account_find_row(L::Ledger, id::Int)
    k = findfirst(r -> r.id == id, L.table.rows)
    return k === nothing ? nothing : L.table.rows[k]
end

# All statements of a body that can put a reference to one operand in another one
function account_find_stores!(w::AccountWalk, fn::KFn, found::Vector{AccountStore})
    for t in fn.tickets
        i = Int(t.idx)
        (t.kind === T_BUILTIN || t.kind === T_ROW || t.kind === T_TRUSTED) || continue
        ops = account_operands(fn.ir, fn.ir.stmts.stmt[i])
        if t.kind === T_BUILTIN
            f = singleton_type(ops[1].type)
            f !== setfield! && account_in(f, ACCOUNT_BUILTINS) && continue
            if f === setfield! && length(ops) == 4
                T, name = widenconst(ops[2].type), ops[3].type
                F = T isa DataType && isconcretetype(T) && name isa Const ? fieldtype(T, name.val) : Any
                account_silent(ops[4].type) || account_flat(F) || push!(found, AccountStore(fn.number, i, account_origin(w, fn, ops, 2), account_origin(w, fn, ops, 4)))
            else
                account_fail!(w, i, "A16", "it is not known what this builtin function stores")
            end
            continue
        end
        row = t.kind === T_ROW ? account_find_row(w.ledger, Int(t.id)) : nothing
        for a = 1:length(ops)
            changes = row === nothing ? account_tracked(widenconst(ops[a].type)) : row.modes[min(a, end)] in (MODE_M, MODE_V)
            changes && !account_flat(widenconst(ops[a].type)) || continue
            for b = 1:length(ops)
                (a == b || account_silent(ops[b].type)) && continue
                together = row !== nothing && row.groups[min(a, end)] == row.groups[min(b, end)] != 0 && !account_flat(widenconst(ops[b].type))
                together || account_holds(widenconst(ops[a].type), widenconst(ops[b].type)) || continue
                push!(found, AccountStore(fn.number, i, account_origin(w, fn, ops, a), account_origin(w, fn, ops, b)))
            end
        end
    end
    return nothing
end
# Values that are never freed, for which the compiler sends no message
function account_silent(@nospecialize(t))
    T = widenconst(t)
    return T === Union{} || T === Bool || T === Symbol || T isa DataType && Base.issingletontype(T)
end
# Is a place of this type one without a reference?
account_flat(@nospecialize(T)) = all(u -> u isa DataType && isconcretetype(u) && isbitstype(u), uniontypes(T)) && Base.allocatedinline(T)
# Is there a place in a `T`, or in what it refers to, that can get a reference because of a `V`? For a number that is a place where it is put in a box
function account_holds(@nospecialize(T), @nospecialize(V))
    places, seen = Any[T], Any[]
    number = V isa DataType && isconcretetype(V) && isbitstype(V)
    while !isempty(places)
        P = pop!(places)
        for u in uniontypes(P)
            u in seen && continue
            push!(seen, u)
            u isa DataType && isconcretetype(u) && length(seen) < 50 || return true
            (u === String || u === Symbol || isbitstype(u)) && continue
            inner = u <: Union{GenericMemory,GenericMemoryRef} ? Any[eltype(u)] : Any[fieldtypes(u)...]
            for F in inner
                account_flat(F) && continue
                buffer = F isa DataType && F <: Union{GenericMemory,GenericMemoryRef}
                buffer || number && (disjoint(F, V) || Base.allocatedinline(F)) || return true
                push!(places, F)
            end
        end
    end
    return false
end

##############
# Operations #
##############

# A9: does the statement have the operations that the table in interface.md has for it? A tuple, closure or other immutable value can be
# represented by its parts, in a way that only lower.jl knows. Where this is possible, nothing is expected.
function account_ops!(w::AccountWalk, c::CFn, ir::IRCode, i::Int, @nospecialize(stmt), call::Union{Nothing,AccountCall}, ops::Vector{Op},
                      used::Bool)
    T = widenconst(ir.stmts.type[i])
    result = used && account_tracked(T)         # the statement has a variable, or parts. Inference has no type for what nobody uses
    whole = result && account_whole(T)          # it has a variable
    if stmt isa ReturnNode
        account_return!(w, c, ir, i, stmt)
    elseif stmt isa PhiNode
        whole && account_expect!(w, i, ops, OP_COPY, OP_ALLOC, length(stmt.edges))
    elseif stmt isa PiNode || stmt isa SSAValue || stmt isa Argument || stmt isa PhiCNode || stmt isa UpsilonNode
        whole && account_expect!(w, i, ops, OP_COPY, OP_ALLOC, 1)
    elseif isexpr(stmt, :the_exception)
        result && account_expect!(w, i, ops, OP_ALLOC, OP_ALLOC, 1)
    elseif isexpr(stmt, :new) || isexpr(stmt, :splatnew)
        whole && account_expect!(w, i, ops, OP_ALLOC, OP_ALLOC, 1)
    elseif call isa AccountCall
        if call.target === nothing
            account_call_ops!(w, i, call, result, ops)
        else
            account_builtin_ops!(w, c, i, call, result, whole, ops)
        end
    end
    return nothing
end

function account_count(ops::Vector{Op}, kind::UInt8)
    n = 0
    for op in ops
        op.kind === kind && (n += 1)
    end
    return n
end

function account_expect!(w::AccountWalk, i::Int, ops::Vector{Op}, kind::UInt8, other::UInt8, n::Int)
    k = account_count(ops, kind)
    other === kind || (k += account_count(ops, other))
    k >= n || account_fail!(w, i, "A9", str(k, " operations of the kind ", Int(kind), ", not ", n))
    return nothing
end

# The statements whose value another one uses
function account_used(ir::IRCode)
    used = BitSet()
    for i = 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        if stmt isa SSAValue
            push!(used, stmt.id)
        elseif stmt isa Expr
            account_use!(used, stmt.args)
        elseif stmt isa PhiCNode
            # With the type `Union{}` it has no value: no statement that can throw comes after the variable was set
            widenconst(ir.stmts.type[i]) === Union{} || account_use!(used, stmt.values)
        elseif stmt isa PhiNode
            account_use!(used, stmt.values)
        elseif stmt isa PiNode
            account_use!(used, Any[stmt.val])
        elseif stmt isa GotoIfNot
            account_use!(used, Any[stmt.cond])
        elseif (stmt isa ReturnNode || stmt isa UpsilonNode) && isdefined(stmt, :val)
            account_use!(used, Any[stmt.val])
        end
    end
    return used
end
function account_use!(used::BitSet, values::Vector{Any})
    for k = 1:length(values)
        isassigned(values, k) || continue
        x = values[k]
        x isa SSAValue && push!(used, x.id)
    end
    return nothing
end

# The end of a block, with the result
function account_return!(w::AccountWalk, c::CFn, ir::IRCode, i::Int, stmt::ReturnNode)
    n = 0
    for b in c.blocks
        b.retidx == i || continue
        n += 1
        if !isdefined(stmt, :val)
            b.term === TERM_THROW || account_fail!(w, i, "A9", "the end of a block that cannot be reached")
        elseif b.term !== TERM_RET || (b.retv != 0) != account_tracked(widenconst(argextype(stmt.val, ir)))
            account_fail!(w, i, "A9", "another result")
        end
    end
    n == 1 || account_fail!(w, i, "A9", str(n, " blocks end with this statement, not one"))
    return nothing
end

# Does this operand have a variable for sure?
function account_variable(c::CFn, o::AccountOperand, @nospecialize(t))
    account_tracked(t) || return false
    o.element && return false       # it may be a part
    x = o.x
    x isa Argument && x.n <= length(c.params) && return c.params[x.n] != 0
    return account_whole(t)
end

function account_builtin_ops!(w::AccountWalk, c::CFn, i::Int, call::AccountCall, result::Bool, whole::Bool, ops::Vector{Op})
    f, args = call.target, call.operands
    if account_in(f, ACCOUNT_READS) || f === Core.:(!==) || f === Core.:(>:)
        n = 0
        for k = 2:length(args)
            account_variable(c, args[k], widenconst(args[k].type)) && (n += 1)
        end
        account_expect!(w, i, ops, OP_READ, OP_READ, n)
    elseif account_in(f, ACCOUNT_COPIES)
        whole && account_expect!(w, i, ops, OP_COPY, OP_ALLOC, 1)
    elseif f === getfield && length(args) >= 3
        account_variable(c, args[2], widenconst(args[2].type)) || return nothing
        # without a result this is a read, but a load is right as well
        account_expect!(w, i, ops, OP_LOAD, result ? OP_LOAD : OP_READ, 1)
    elseif f === setfield! && length(args) >= 4
        kind = account_tracked(widenconst(args[4].type)) ? OP_STORE : OP_WRITE
        account_tracked(widenconst(args[2].type)) && account_expect!(w, i, ops, kind, kind, 1)
        whole && account_expect!(w, i, ops, OP_COPY, OP_ALLOC, 1)
    end
    return nothing
end

# Each case of the call of a method
function account_call_ops!(w::AccountWalk, i::Int, call::AccountCall, result::Bool, ops::Vector{Op})
    calls = 0
    for (t, types) in call.claims
        mine = Op[]
        for op in ops
            op.n == t.n && push!(mine, op)
        end
        row = nothing
        if t.kind === T_ROW
            for r in w.ledger.table.rows
                r.id == t.id && (row = r)
            end
            row === nothing && continue     # a failure already
        end
        if row isa Row && (row.lowering === L_READ || row.lowering === L_RELEASE)
            n = 0
            for k = 1:length(types)
                account_tracked(types[k]) || continue
                (row.lowering === L_READ || row_mode(row, k) === MODE_V) && (n += 1)
            end
            if row.lowering === L_READ
                account_expect!(w, i, mine, OP_READ, OP_READ, n)
            else
                n == 0 || account_expect!(w, i, mine, OP_RELEASE, OP_RELEASE, 1)
            end
        else
            calls += 1
            account_expect!(w, i, mine, OP_CALL, OP_CALL, 1)
        end
        if result
            n = 0
            for op in mine
                op.dst != 0 && (n += 1)
            end
            n >= 1 || account_fail!(w, i, "A9", "no operation has the result")
        end
    end
    k = account_count(ops, OP_CALL)
    k == calls || isempty(call.claims) || account_fail!(w, i, "A9", str(k, " calls, not ", calls))
    return nothing
end

##########
# Values #
##########

# A11. A variable belongs to the statement or argument whose value it holds. lower.jl also knows this, but it is asked nothing: the operations themselves
# say it, as the statement that defines a variable is the `idx` of the operation. A variable that is only a step between two operations of one
# statement stands for what it was made of. So for each operation this finds out which values it is about, and compares them with the operands
# at this place of the statement. A value is named by its statement, or by minus the number of the argument. If a value
# is represented by its parts, this does not see which part is meant.

account_name(@nospecialize(x)) = x isa SSAValue ? x.id : x isa Argument ? -x.n : 0

# Those of `ops` that happen together with `op`: the same case of a call, or the same way to a phi node, or what comes before all cases
function account_together(ops::Vector{Op}, n::Int)
    out = Op[]
    for op in ops
        (op.n == n || op.n == 0) && push!(out, op)
    end
    return out
end

# Is the result of `op` only a step to another operation of the same statement?
function account_step(op::Op, together::Vector{Op})
    for other in together
        other === op && continue
        op.dst != 0 && account_in(op.dst, other.args) && return true
    end
    return false
end

# For each variable: the values that it can hold
function account_origins(c::CFn, ops::Vector{Vector{Op}})
    out = Vector{Int}[]
    for _ = 1:length(c.vars)
        push!(out, Int[])
    end
    for p = 1:length(c.params)
        v = c.params[p]
        1 <= v <= length(out) && p <= length(c.origin) && push!(out[v], -c.origin[p])
    end
    for i = 1:length(ops), op in ops[i]
        1 <= op.dst <= length(out) || continue
        account_step(op, account_together(ops[i], op.n)) || account_in(i, out[op.dst]) || push!(out[op.dst], i)
    end
    return out
end

# The values that the variable `v` stands for, as an operand in the statement `i`. 0 if it stands for nothing. Only the operations before the number `before` have been done
function account_source!(out::Vector{Int}, origins::Vector{Vector{Int}}, together::Vector{Op}, v::Int, before::Int)
    made = false
    for k = 1:before-1
        op = together[k]
        op.dst == v || continue
        made = true
        for a in op.args
            a == 0 || account_source!(out, origins, together, a, k)
        end
    end
    made && return out
    1 <= v <= length(origins) && !isempty(origins[v]) || return push!(out, 0)
    return append!(out, origins[v])
end

# Is the variable `v` about the values `names`, and about nothing else? All that is found is added to `seen`
function account_about!(w::AccountWalk, i::Int, origins::Vector{Vector{Int}}, together::Vector{Op}, v::Int, names::Vector{Int}, seen::Vector{Int},
                        before::Int=length(together)+1)
    found = account_source!(Int[], origins, together, v, before)
    for x in found
        x != 0 && account_in(x, names) && continue
        account_fail!(w, i, "A11", str("variable ", v, " holds ", x > 0 ? str("the value of statement ", x) : x < 0 ? str("argument ", -x) : "nothing that is known",
            ", which is not the operand at this place"))
        return nothing
    end
    append!(seen, found)
    return nothing
end

# What the statement `i` has as operands: `all` are the names of those that its operations can be about, and `must` of those that they have to be about
function account_values!(w::AccountWalk, c::CFn, ir::IRCode, i::Int, @nospecialize(stmt), call::Union{Nothing,AccountCall}, ops::Vector{Op}, used::Bool,
                         origins::Vector{Vector{Int}})
    call isa AccountCall && call.target === nothing && return account_call_values!(w, i, call, ops, used && account_tracked(widenconst(ir.stmts.type[i])), origins)
    if stmt isa PhiNode
        for op in ops
            all, must = Int[], Int[]
            for k = 1:length(stmt.edges)
                Int(stmt.edges[k]) == op.n && isassigned(stmt.values, k) && account_operand_name!(all, must, ir, stmt.values[k])
            end
            account_only!(w, i, origins, account_together(ops, op.n), all, must)
        end
        return nothing
    end
    all, must = Int[], Int[]
    if stmt isa PhiCNode
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && account_operand_name!(all, must, ir, stmt.values[k])
        end
    elseif stmt isa PiNode || (stmt isa UpsilonNode || stmt isa ReturnNode) && isdefined(stmt, :val)
        account_operand_name!(all, must, ir, stmt.val)
    elseif stmt isa SSAValue || stmt isa Argument
        account_operand_name!(all, must, ir, stmt)
    elseif isexpr(stmt, :new) || isexpr(stmt, :splatnew)
        for k = 2:length(stmt.args)
            account_operand_name!(all, must, ir, stmt.args[k])
        end
        # a field that cannot refer to anything gets nothing
        T = account_new_type(ir, stmt)
        if T !== nothing && stmt.head === :new
            must = Int[]
            for k = 2:length(stmt.args)
                (k - 1 > fieldcount(T) || account_tracked(fieldtype(T, k - 1))) && account_operand_name!(Int[], must, ir, stmt.args[k])
            end
        end
    elseif call isa AccountCall
        return account_builtin_values!(w, c, i, call, ops, origins)
    end
    if stmt isa ReturnNode
        for b in c.blocks
            b.retidx == i && b.retv != 0 && account_about!(w, i, origins, ops, b.retv, all, Int[])
        end
        must = Int[]        # A9 has looked at the result
    elseif !(isempty(ops) || used)
        # nobody uses the value, and there may be nothing but reads
    elseif isempty(ops)
        must = Int[]        # there is no variable for it, which is what A9 is about
    end
    return account_only!(w, i, origins, ops, all, must)
end

function account_operand_name!(all::Vector{Int}, must::Vector{Int}, ir::IRCode, @nospecialize(x))
    n = account_name(x)
    n == 0 && return nothing
    push!(all, n)
    account_tracked(widenconst(argextype(x, ir))) && push!(must, n)
    return nothing
end

# All operands of all `ops` are about `all`, and each of `must` is there
function account_only!(w::AccountWalk, i::Int, origins::Vector{Vector{Int}}, ops::Vector{Op}, all::Vector{Int}, must::Vector{Int})
    seen = Int[]
    for k = 1:length(ops), v in ops[k].args
        v == 0 || account_about!(w, i, origins, ops, v, all, seen, k)
    end
    account_covers!(w, i, seen, must)
    return nothing
end
function account_covers!(w::AccountWalk, i::Int, seen::Vector{Int}, must::Vector{Int})
    for x in must
        account_in(x, seen) && continue
        account_fail!(w, i, "A11", str("no operation is about the operand ", x > 0 ? str("%", x) : str("argument ", -x)))
        return nothing
    end
    return nothing
end

# The names of the operands from `a` to `b`
function account_names(args::Vector{AccountOperand}, a::Int, b::Int)
    out = Int[]
    for k = a:min(b, length(args))
        push!(out, account_name(args[k].x))
    end
    return out
end

function account_builtin_values!(w::AccountWalk, c::CFn, i::Int, call::AccountCall, ops::Vector{Op}, origins::Vector{Vector{Int}})
    f, args = call.target, call.operands
    n = length(args)
    from, to = 1, 0         # the operands that the operations are about
    if account_in(f, ACCOUNT_READS) || f === Core.:(!==) || f === Core.:(>:) || f === tuple
        from, to = 2, n
    elseif f === typeassert || f === getfield
        from, to = 2, 2
    elseif f === Core.compilerbarrier
        from, to = 3, 3
    elseif f === Core.ifelse
        from, to = 3, 4
    elseif f === setfield! && n >= 4
        x, y = account_names(args, 2, 2), account_names(args, 4, 4)
        for op in ops
            if op.kind === OP_STORE && length(op.args) == 2
                account_about!(w, i, origins, ops, op.args[1], x, Int[])
                account_about!(w, i, origins, ops, op.args[2], y, Int[])
            elseif op.kind === OP_WRITE && length(op.args) == 1
                account_about!(w, i, origins, ops, op.args[1], x, Int[])
            elseif op.dst != 0 && !account_step(op, ops)        # the result
                isempty(op.args) && account_tracked(widenconst(args[4].type)) && account_fail!(w, i, "A11", "the result has nothing to do with the new value")
                for v in op.args
                    account_about!(w, i, origins, ops, v, y, Int[])
                end
            end
        end
        return account_only!(w, i, origins, ops, append!(x, y), Int[])
    end
    must = Int[]
    for k = from:min(to, n)
        account_variable(c, args[k], widenconst(args[k].type)) && push!(must, account_name(args[k].x))
    end
    return account_only!(w, i, origins, ops, account_names(args, from, to), isempty(ops) ? Int[] : must)
end

# Each case of the call of a method. What a parameter is, says the function of the callee, which has its origin
function account_call_values!(w::AccountWalk, i::Int, call::AccountCall, ops::Vector{Op}, result::Bool, origins::Vector{Vector{Int}})
    args = call.operands
    n = length(args)
    for (t, types) in call.claims
        together = account_together(ops, Int(t.n))
        released = Int[]
        reads, gone = Int[], Int[]
        row = nothing
        for r in w.ledger.table.rows
            t.kind === T_ROW && r.id == t.id && (row = r)
        end
        for k = 1:n
            account_tracked(types[k]) || continue
            row isa Row && row.lowering === L_RELEASE && row_mode(row, k) === MODE_V && push!(gone, account_name(args[k].x))
            row isa Row && row.lowering === L_READ && push!(reads, account_name(args[k].x))
        end
        seen = Int[]
        returned = Int[]
        for op in together
            if op.kind === OP_RELEASE || op.kind === OP_READ
                for v in op.args
                    account_about!(w, i, origins, together, v, op.kind === OP_READ ? reads : gone, seen)
                end
            elseif op.kind === OP_CALL
                op.dst == 0 || push!(returned, op.dst)
                account_arguments!(w, i, t, args, types, op, result, together, origins)
            end
        end
        account_covers!(w, i, seen, row isa Row && row.lowering === L_READ ? reads : gone)
        # what else has a result is a step to one of these, or takes the result of the call apart
        for op in together
            (op.kind === OP_CALL || op.dst == 0 || account_step(op, together)) && continue
            for v in op.args
                account_in(v, returned) || account_fail!(w, i, "A11", "the result is not that of the call")
            end
        end
    end
    return nothing
end

function account_arguments!(w::AccountWalk, i::Int, t::Ticket, args::Vector{AccountOperand}, types::Vector{Any}, op::Op, result::Bool,
                            together::Vector{Op}, origins::Vector{Vector{Int}})
    1 <= op.fn <= length(w.ledger.cfns) || return account_fail!(w, i, "A11", "a call of nothing")
    f = w.ledger.cfns[op.fn]
    f.key === t.callee || return account_fail!(w, i, "A11", "a call of another function")
    result && f.ret != RET_NONE && op.dst == 0 && account_fail!(w, i, "A11", "the result of the call got lost")
    n, na = length(args), length(f.argtypes)
    length(op.args) == length(f.params) == length(f.origin) || return account_fail!(w, i, "A11", "another number of arguments")
    rest = t.kind === T_BODY && (f.key.mi.def::Method).isva
    (rest ? n >= na - 1 : n == na) || return account_fail!(w, i, "A11", "another number of operands")
    for p = 1:length(op.args)
        op.args[p] == 0 && continue     # `verify` tests that this is right
        o = f.origin[p]
        last = rest && o == na          # all further operands are one argument
        names, must = account_names(args, o, last ? n : o), Int[]
        last && for k = o:n
            account_tracked(types[k]) && push!(must, account_name(args[k].x))
        end
        seen = Int[]
        account_about!(w, i, origins, together, op.args[p], names, seen)
        account_covers!(w, i, seen, must)
    end
    return nothing
end

################
# Control flow #
################

# A10. The solver has blocks of its own, which nobody else compares with the code. An edge, a handler, or an order that got lost there would hide a use.
# An *event* is a statement that has operations, or a `return`. The phi nodes of a basic block happen on the ways to it, all at once, so there is one event
# for each way from another block. For each place where an event stands in the blocks: every event that can be the next one in the code has to be a
# next one there. A statement in a `try` can always be followed by its handler.

mutable struct AccountFlow
    const ir::IRCode
    const c::CFn
    const events::BitSet            # numbers of statements, or of ways
    const phis::Vector{Int}         # for each statement that is a phi node: its basic block, else 0
    const ways::Vector{Int}         # for each basic block: the number of the way from its first predecessor. The others follow
    const active::BitSet            # the basic blocks with phi nodes that have operations
    const block::Vector{Int}        # for each statement: its basic block
    const handlers::Vector{Int}     # for each statement: the basic block of its handler, or 0
end

function account_flow!(w::AccountWalk, c::CFn, ir::IRCode)
    n, nb = length(ir.stmts), length(ir.cfg.blocks)
    f = AccountFlow(ir, c, BitSet(), zeros(Int, n), zeros(Int, nb), BitSet(), zeros(Int, n), zeros(Int, n))
    tries = compute_trycatch(ir)
    way = n + 1
    for k = 1:nb
        bb = ir.cfg.blocks[k]
        f.ways[k] = way
        way += length(bb.preds)
        for i in bb.stmts
            f.block[i] = k
            ir.stmts.stmt[i] isa PhiNode && (f.phis[i] = k)
            h = tries === nothing ? nothing : gethandler(tries, i)
            h === nothing || (f.handlers[i] = (ir.stmts.stmt[h.enter_idx]::EnterNode).catch_dest)
        end
    end
    isempty(c.blocks) && return account_fail!(w, 0, "A10", "no blocks")
    for b in c.blocks
        for op in b.ops
            1 <= op.idx <= n || return account_fail!(w, op.idx, "A10", "an operation without a statement")
            e = account_event(f, op)
            e == 0 && return account_fail!(w, op.idx, "A10", "an operation of a phi node for a way that does not exist")
            push!(f.events, e)
            f.phis[op.idx] == 0 || push!(f.active, f.phis[op.idx])
        end
        1 <= b.retidx <= n && ir.stmts.stmt[b.retidx] isa ReturnNode && push!(f.events, b.retidx)
    end
    account_after!(w, f, 0, account_next_in_code(f, 0, 0), 1, 0)
    cache = IdDict{Int,BitSet}()
    for k = 1:length(c.blocks)
        b = c.blocks[k]
        for j = 1:length(b.ops)
            op = b.ops[j]
            e = account_event(f, op)
            j < length(b.ops) && account_event(f, b.ops[j+1]) == e && continue
            next = get(cache, e, nothing)
            next === nothing && (next = cache[e] = account_next_in_code(f, e, f.phis[op.idx]))
            account_after!(w, f, e, next, k, j)
            # phi nodes stand in another block than their own, and cannot throw
            f.phis[op.idx] == 0 && (f.handlers[e] != 0) != (b.handler != 0) && account_fail!(w, e, "A10", "another handler")
        end
        1 <= b.retidx <= n && (f.handlers[b.retidx] != 0) != (b.handler != 0) && account_fail!(w, b.retidx, "A10", "another handler")
    end
    return nothing
end

# The number of the way from one basic block to another one, or 0
function account_way(f::AccountFlow, from::Int, to::Int)
    preds = f.ir.cfg.blocks[to].preds
    for k = 1:length(preds)
        preds[k] == from && return f.ways[to] + k - 1
    end
    return 0
end
account_event(f::AccountFlow, op::Op) = f.phis[op.idx] == 0 ? op.idx : account_way(f, op.n, f.phis[op.idx])

# The events that can come next in the code after the event `e`, or after the start if `e` is 0. `phis`: the basic block, if `e` is a way
function account_next_in_code(f::AccountFlow, e::Int, phis::Int)
    n = length(f.ir.stmts)
    next, seen, todo = BitSet(), BitSet(), Int[]
    if e == 0
        push!(todo, 1)
    elseif phis != 0
        push!(todo, first(f.ir.cfg.blocks[phis].stmts))
    else
        account_steps!(f, e, next, todo)
    end
    while !isempty(todo)
        i = pop!(todo)
        (i in seen || i > n) && continue
        push!(seen, i)
        if i in f.events
            push!(next, i)
        else
            account_steps!(f, i, next, todo)
        end
    end
    return next
end

# Where control can go from the statement `i`
function account_steps!(f::AccountFlow, i::Int, next::BitSet, todo::Vector{Int})
    stmt = f.ir.stmts.stmt[i]
    from = f.block[i]
    if stmt isa GotoNode
        account_enter!(f, from, stmt.label, next, todo)
    elseif stmt isa GotoIfNot
        account_enter!(f, from, stmt.dest, next, todo)
        account_enter!(f, from, from + 1, next, todo)
    elseif stmt isa ReturnNode
    elseif i < last(f.ir.cfg.blocks[from].stmts)
        push!(todo, i + 1)
    else
        account_enter!(f, from, from + 1, next, todo)
    end
    f.handlers[i] == 0 || account_enter!(f, 0, f.handlers[i], next, todo)
    return nothing
end
function account_enter!(f::AccountFlow, from::Int, to::Int, next::BitSet, todo::Vector{Int})
    to <= length(f.ir.cfg.blocks) || return nothing
    if to in f.active
        push!(next, account_way(f, from, to))       # 0 is never found
    else
        push!(todo, first(f.ir.cfg.blocks[to].stmts))
    end
    return nothing
end

# Is each of `next` an event that can follow the operation `j` of the block `k`?
function account_after!(w::AccountWalk, f::AccountFlow, e::Int, next::BitSet, k::Int, j::Int)
    found, seen, todo = BitSet(), BitSet(), Int[]
    account_rest!(f, k, j, found, todo)
    while !isempty(todo)
        k = pop!(todo)
        (k in seen || !(1 <= k <= length(f.c.blocks))) && continue
        push!(seen, k)
        account_rest!(f, k, 0, found, todo)
    end
    n = length(f.ir.stmts)
    for i in next
        i in found || account_fail!(w, i <= n ? i : 0, "A10", str("in the code, ", i <= n ? str("statement ", i) : "a phi node", " can come after ",
            e == 0 ? "the start" : e <= n ? str("statement ", e) : "a phi node", ", but not in the blocks"))
    end
    return nothing
end

# What comes after the operation `j` of a block: an event of its own, or the blocks where it leads to
function account_rest!(f::AccountFlow, k::Int, j::Int, found::BitSet, todo::Vector{Int})
    b = f.c.blocks[k]
    b.handler == 0 || push!(todo, b.handler)
    if j < length(b.ops)
        push!(found, account_event(f, b.ops[j+1]))
    elseif b.term === TERM_GOTO
        append!(todo, b.succs)
    elseif b.retidx >= 1
        push!(found, b.retidx)
    end
    return nothing
end

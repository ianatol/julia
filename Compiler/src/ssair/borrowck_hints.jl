# This file is a part of Julia. License is MIT: https://julialang.org/license

# Hints to the collector, a part of the borrow checker (borrowck.jl). See "Hints to the collector" in doc/src/devdocs/borrowck.md.
#
#   bck_caught!           what may be reached through an exception that something could have saved
#   BckReach              which variables may reach the same objects, at one position
#   bck_place_hints!      where objects die, in the inferred code
#   bck_insert_hints!     the calls for them
#   bck_validate_hints    the check of the optimized code

#############################
# Caught exceptions         #
#############################

# While a handler runs, `current_exceptions()` finds the exception, and with it everything that it refers to. That is not only so for
# the code of the handler: each function that it calls can ask for it, and at each allocation a collection can run a finalizer, which
# is code of anybody. If one of them saves the exception, then the objects are reachable after the handler. So if a method can go on after
# a handler, then everything that the exception may refer to counts as reachable from outside, from the start of the handler. What
# the handler does is not looked at.
#
# For a caller this matters if the handler is in a method that it calls: `BckCaught` says for each method which parameters may have
# been saved that way. Exceptions may refer to anything in the regions of what the `try` block uses. If a handler always throws, then
# the handler that gets the next exception decides, and it has the same operands in its `try` block.

# The start of the reasons for a hint that is refused, see `BCK_REASONS`
const BCK_WHY_CAUGHT    = "caught exception that others may have saved"
const BCK_WHY_CALLEE    = "exception caught in a callee that others may have saved"
const BCK_WHY_HANDLER   = "a handler in this function may have an exception that refers to its arguments"
const BCK_WHY_OUTSIDE   = "reachable from outside of the method"
const BCK_WHY_FINALIZER = "a finalizer may use it later"
const BCK_WHY_USED      = "used after the hint"
const BCK_WHY_TWICE     = "may be cleared twice"
const BCK_WHY_STATEMENT = "unknown kind of statement"
const BCK_WHY_FORM      = "unknown form of a hint"
const BCK_WHY_SIZE      = "the method is too large"

bck_refused(fn::BckFn, why::String) = (BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(fn.sig, why)); nothing)

mutable struct BckCaught
    kept::BitSet    # the groups of parameters that an exception which others may have saved can refer to, after the method returned
    result::Bool    # the same for the result
    # The handlers in the method: the basic block, the one of the handler around it or 0, and whether the method can return after it
    const handlers::Vector{Tuple{Int,Int,Bool}}
end

# May this statement throw? Only a few kinds never do.
function bck_may_throw(ir::IRCode, i::Int)
    stmt = ir.stmts[i][:stmt]
    isa(stmt, Union{Nothing,GotoNode,ReturnNode,PhiNode,PhiCNode,UpsilonNode,PiNode,SSAValue,Argument,QuoteNode}) && return false
    isa(stmt, GotoIfNot) && return widenconst(argextype(stmt.cond, ir)) !== Bool # the `TypeError` refers to the value
    isa(stmt, Expr) && (contains_is(BCK_NO_EFFECT, stmt.head) && stmt.head !== :throw_undef_if_not && stmt.head !== :static_parameter || stmt.head === :gc_preserve_begin) && return false
    return !has_flag(ir.stmts[i], IR_FLAG_NOTHROW)
end

# The handlers in the code of a method
function bck_own_handlers(ir::IRCode)
    out = Tuple{Int,Int,Bool}[]
    info = compute_trycatch(ir)
    info === nothing && return out
    nb = length(ir.cfg.blocks)
    (; handlers, handler_at) = info
    dest(h::Int) = h == 0 ? 0 : (ir.stmts[get_enter_idx(handlers[h])][:stmt]::EnterNode).catch_dest
    # The blocks from which the method can return, also through a handler
    canret = falses(nb)
    changed = true
    while changed
        changed = false
        for b = nb:-1:1
            canret[b] && continue
            stmts = ir.cfg.blocks[b].stmts
            s = ir.stmts[last(stmts)][:stmt]
            ok = isa(s, ReturnNode) && isdefined(s, :val)
            for q in ir.cfg.blocks[b].succs; ok |= canret[q]; end
            for i in stmts
                d = dest(handler_at[i][1])
                d == 0 || (ok |= canret[d])
            end
            ok && (canret[b] = changed = true)
        end
    end
    for h = 1:length(handlers)
        d = dest(h)
        d == 0 || push!(out, (d, dest(handler_at[get_enter_idx(handlers[h])][1]), canret[d]))
    end
    return out
end

bck_no_caught() = BckCaught(BitSet(), false, Tuple{Int,Int,Bool}[])

# What `bck_caught!` found out about `fn`. For trusted functions, their code is searched.
function bck_caught(prog::BckProgram, fn::BckFn)
    c = get(prog.bykey, fn, nothing)
    c === nothing || return c::BckCaught
    c = prog.bykey[fn] = bck_no_caught()
    if fn.status === :trusted
        fn.ret == RET_NEW || Base.any(g -> g != 0, fn.group) || return c # nothing that a hint could be for
        mi = fn.mi
        mi === nothing || !bck_is_base(mi.def::Method) || return c # one of the few for `Owned`, which have no handlers
        if bck_catches(prog, fn.sig, mi === nothing ? GIVEN_REFUSED : GIVEN_FOLLOWED)
            for g in fn.group; g == 0 || push!(c.kept, g); end
            c.result = true
        end
    elseif fn.ir !== nothing
        append!(c.handlers, bck_own_handlers(fn.ir::IRCode))
    end
    return c
end

# The regions that something may have saved, because an exception refers to them, when `fn` returns
function bck_caught_regions(prog::BckProgram, fn::BckFn)
    c = bck_caught(prog, fn)
    regions = BitSet()
    for b in fn.blocks, op in b.ops
        op.kind === OP_CALL || continue
        callee = op.fn::BckFn
        d = bck_caught(prog, callee)
        for i = 1:length(op.args)
            op.args[i] > 0 && (op.a != 0 || callee.group[i] in d.kept) && push!(regions, bck_region(fn, op.args[i]))
        end
        op.dst > 0 && (op.a != 0 || d.result) && push!(regions, bck_region(fn, op.dst))
    end
    for (h, _, returns) in c.handlers
        returns || continue
        # the blocks whose exceptions get here
        inside = BitSet((h,))
        changed = true
        while changed
            changed = false
            for (k, outer, _) in c.handlers
                outer in inside && !(k in inside) && (push!(inside, k); changed = true)
            end
        end
        for b in fn.blocks
            b.handler != 0 && fn.blocks[b.handler].bb in inside || continue
            for op in b.ops
                op.kind === OP_GLOBAL && continue
                op.dst > 0 && push!(regions, bck_region(fn, op.dst))
                for a in op.args; a > 0 && push!(regions, bck_region(fn, a)); end
            end
        end
    end
    delete!(regions, 0)
    return regions
end

# Update the `BckCaught` of a function. Returns whether it changed.
function bck_caught!(prog::BckProgram, fn::BckFn)
    regions = bck_caught_regions(prog, fn)
    c = bck_caught(prog, fn)
    changed = false
    for i = 1:length(fn.params)
        g = fn.group[i]
        (g == 0 || g in c.kept || !(bck_region(fn, fn.params[i]) in regions)) && continue
        push!(c.kept, g)
        changed = true
    end
    if !c.result
        for b in fn.blocks
            b.term == 0x01 && b.retv > 0 && bck_region(fn, b.retv) in regions && (c.result = changed = true)
        end
    end
    return changed
end

### handlers in Base, and in trusted functions
#
# Their code is searched, from one `CodeInstance` to the next. A function that cannot be found counts as one with a handler.
#
# In Base, an exception can only refer to an array if something that the function gets may refer to it, and mostly the types show that this
# is not so: many functions print into a buffer to make the message of an error, and `print` has a handler. That is no argument if the
# array can get there on another way, see `bck_uses_context`. In a trusted function of a user, each handler counts.

const GIVEN_REFUSED  = 0x00 # methods of others may do anything
const GIVEN_CHECKED  = 0x01 # functions in the arguments were checked, and what they do is part of the caller
const GIVEN_KNOWN    = 0x02 # they were checked, and `bck_caught` knows them
const GIVEN_FOLLOWED = 0x03 # for trusted functions of users: their code is searched as well, and each handler counts

# May a handler in one of the functions with the signature `tt`, or in what they call, keep an exception that refers to an argument
# or the result?
#
# The search is long, and all methods of a program ask for the same functions of Base. So the answer is kept for the next method, with a record of
# the edges that it relies on. But not if a method of others was looked up in `prog`: this answer is only for this program.
function bck_catches(prog::BckProgram, @nospecialize(tt), given::UInt8)
    key = Tuple{Val{given},tt}
    r = get(prog.bykey, key, nothing)
    r === nothing || return r::Bool
    known = prog.shared.catches
    kept = get(known, key, nothing)
    if kept === nothing
        caller, record = prog.record[], BckRecord()
        prog.record[] = record
        asked = RefValue{Bool}(false)
        r = _bck_catches(prog, tt, given, asked)
        prog.record[] = caller
        asked[] || (known[key] = Core.svec(r, record))
    else
        r, record = kept::SimpleVector
    end
    bck_use!(prog, record::BckRecord)
    return prog.bykey[key] = r::Bool
end
# Sets `asked` if the answer depends on what `prog` knows about its methods
function _bck_catches(prog::BckProgram, @nospecialize(tt), given::UInt8, asked::RefValue{Bool})
    interp = prog.interp
    # This is a reason for refusals in all callers, which name only the function that they call
    function why_all(why::String, @nospecialize where_)
        BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(tt, where_ === nothing ? bck_str(BCK_WHY_HANDLER, ": ", why) :
            bck_str(BCK_WHY_HANDLER, ": ", why, ", in ", (where_::MethodInstance).specTypes)))
        return true
    end
    r = bck_findall(prog, tt, 16)
    (r === nothing || length(r) == 0) && return why_all("its methods are not known", nothing)
    strict = given === GIVEN_FOLLOWED # code of a user
    all_ = strict # look at all functions, also at those whose types say that no such object gets there
    held = Any[] # the types of all objects that may be concerned
    ps = (unwrap_unionall(tt)::DataType).parameters
    for p in ps
        bck_held_types!(held, isvarargtype(p) ? unwrapva(p) : p) || (push!(held, Any); break)
    end
    todo = MethodInstance[]
    if !strict && length(r) == 1 && length(ps) > 3 && all(p -> isa(p, Type) && !isvarargtype(p), ps)
        m0 = r[1].method
        if bck_is_base(m0) && m0.module === Base && (m0.name === :print || m0.name === :println) && m0.isva && m0.nargs == 3
            io = ps[2]
            subs = Any[Tuple{typeof(Base.lock), io}, Tuple{typeof(Base.unlock), io}]
            seen_t = Any[]
            for k = 3:length(ps)
                contains_is(seen_t, ps[k]) || (push!(seen_t, ps[k]); push!(subs, Tuple{typeof(Base.print), io, ps[k]}))
            end
            m0.name === :println && !contains_is(seen_t, String) && push!(subs, Tuple{typeof(Base.print), io, String})
            ok = true
            sub_mis = MethodInstance[]
            for stt in subs
                sr = bck_findall(prog, stt, 16)
                (sr === nothing || length(sr) == 0) && (ok = false; break)
                bck_lookup!(prog, stt)
                for match in sr; push!(sub_mis, specialize_method(match)); end
            end
            ok && append!(todo, sub_mis)
        end
    end
    if isempty(todo)
        for match in r
            push!(todo, specialize_method(match))
        end
    end
    return bck_find_handlers(prog, tt, todo, held, given, all_, asked)
end

# What an answer for a method of Base says about handlers, see `BckAnswer`, and how many methods were looked at. `full` gets all
# edges that this relies on.
function bck_handlers_of(prog::BckProgram, mi::MethodInstance, full::BckRecord)
    flags = RefValue{UInt8}(0x00)
    seen = IdSet{Any}()
    for (bit, all_) in ((ANSWER_QUIET, false), (ANSWER_ALL, true))
        new = RefValue{UInt8}(0x00)
        bck_find_handlers(prog, mi.specTypes, MethodInstance[mi], Any[BckAnswer], GIVEN_REFUSED, all_, RefValue{Bool}(false), new, full, empty!(seen)) && continue
        flags[] |= new[] | bit
    end
    return flags[], length(seen)
end

# The search of `bck_catches`, from these methods on. With `flags`, it is for an answer: these flags are set, and `full` gets all edges.
function bck_find_handlers(prog::BckProgram, @nospecialize(tt), first_::Vector{MethodInstance}, held::Vector{Any}, given::UInt8, all_::Bool,
                           asked::RefValue{Bool}, flags::Union{Nothing,RefValue{UInt8}}=nothing, full::Union{Nothing,BckRecord}=nothing, seen::IdSet{Any}=IdSet{Any}())
    interp = prog.interp
    strict = given === GIVEN_FOLLOWED # code of a user
    # This is a reason for refusals in all callers, which name only the function that they call
    function why_all(why::String, @nospecialize where_)
        BCK_REASONS[] === nothing || push!(BCK_REASONS[]::Vector{Any}, Pair{Any,Any}(tt, where_ === nothing ? bck_str(BCK_WHY_HANDLER, ": ", why) :
            bck_str(BCK_WHY_HANDLER, ": ", why, ", in ", (where_::MethodInstance).specTypes)))
        return true
    end
    todo = Any[first_...]
    roots = length(todo)
    skipped = nothing # a method in which a call was not looked at, since the method throws an error after it
    handler = false   # was there any handler?
    while !isempty(todo)
        x = popfirst!(todo)
        mi = isa(x, CodeInstance) ? get_ci_mi(x) : x::MethodInstance
        mi in seen && continue
        push!(seen, mi)
        length(seen) > 2000 && return why_all("it leads to too many functions", mi)
        m = mi.def
        isa(m, Method) || return why_all("not a method", mi)
        m.name === :_bc_eltype && m.module === Base.Broadcast && continue # only for `Base._return_type`, nothing calls it
        root = roots > 0
        roots -= 1
        if !root && !all_
            mi.specTypes === Tuple{typeof(Base.getproperty),Module,Symbol} && continue # see `bck_uses_context`
            # Is there anything that an exception could refer to?
            types = (unwrap_unionall(mi.specTypes)::DataType).parameters
            Base.any(p -> bck_may_hold(isvarargtype(p) ? unwrapva(p) : p, held), types) || bck_may_hold(bck_result_type(prog, x), held) || continue
        end
        if !bck_is_base(m) && given !== GIVEN_FOLLOWED
            given === GIVEN_CHECKED && continue
            given === GIVEN_KNOWN || return why_all("a method of others", mi)
            asked[] = true
            byrole = bck_byrole(prog, mi)
            byrole === nothing && return why_all("a method of others", mi)
            for fn in values(byrole::IdDict{Any,Any})
                fn = fn::BckFn
                (fn.tainted || !fn.done) && return why_all("a method that was rejected", mi)
                c = bck_caught(prog, fn)
                isempty(c.kept) && !c.result || return true
            end
            continue
        end
        answer = strict ? nothing : bck_known_answer(prog, mi)
        if answer !== nothing
            known = bck_answer(answer)
            if known.handlers & (all_ ? ANSWER_ALL : ANSWER_QUIET) != 0x00
                root && (bck_held_types!(held, known.rt) || push!(held, Any))
                handler |= known.handlers & ANSWER_HANDLER != 0x00
                known.handlers & ANSWER_SKIPPED == 0x00 || (skipped = mi)
                bck_use_answer!(prog, mi, false)
                continue
            end
        end
        if !strict && m.module === Base && m.name === :setproperty! && (m.nargs == 4 || m.nargs == 5) && !m.isva &&
                (ps_sp = (unwrap_unionall(mi.specTypes)::DataType).parameters; length(ps_sp) == m.nargs) &&
                isa(ps_sp[2], DataType) && isconcretetype(ps_sp[2]) && ps_sp[3] === Symbol &&
                isa(ps_sp[4], Type) && !isvarargtype(ps_sp[4]) &&
                (m.nargs == 4 || ps_sp[5] === Symbol) &&
                !bck_has_handler(prog, m, mi) &&
                m.sig === (m.nargs == 4 ? Tuple{typeof(Base.setproperty!),Any,Symbol,Any} : Tuple{typeof(Base.setproperty!),Any,Symbol,Any,Symbol})
            T_sp = ps_sp[2]::DataType
            V_sp = ps_sp[4]
            seen_ft = Any[]
            ok_sp = true
            sub_mis = Any[]
            for k = 1:fieldcount(T_sp)
                ft = fieldtype(T_sp, k)
                (V_sp <: ft || contains_is(seen_ft, ft)) && continue
                push!(seen_ft, ft)
                csig = Tuple{typeof(Base.convert),Type{ft},V_sp}
                sr = bck_findall(prog, csig, 16, true)
                sr === nothing && (ok_sp = false; break)
                bck_lookup!(prog, csig)
                if isa(ft, Union) && Nothing <: ft && length(sr) == 1 && bck_is_base(sr[1].method) && sr[1].method.module === Base &&
                        sr[1].method.sig == (Tuple{typeof(Base.convert),Type{T},Any} where {T>:Nothing}) &&
                        !bck_has_handler(prog, sr[1].method, specialize_method(sr[1]))
                    ft_nn = typesubtract(ft, Nothing, 16)
                    if ft_nn !== ft
                        csig2 = Tuple{typeof(Base.convert),Type{ft_nn},V_sp}
                        sr2 = bck_findall(prog, csig2, 16, true)
                        sr2 === nothing && (ok_sp = false; break)
                        bck_lookup!(prog, csig2)
                        for match in sr2; push!(sub_mis, specialize_method(match)); end
                        continue
                    end
                end
                for match in sr; push!(sub_mis, specialize_method(match)); end
            end
            if ok_sp
                root && (bck_held_types!(held, V_sp) || push!(held, Any))
                append!(todo, sub_mis)
                continue
            end
        end
        why = bck_method_handlers(prog, m, mi, strict)
        why === nothing || return why_all(why, mi)
        handler |= bck_has_handler(prog, m, mi)
        ci = isa(x, CodeInstance) ? x : get(code_cache(interp), mi, nothing)
        frame = nothing
        # A call that inference did not resolve has no edge. It taints the effect `nonoverlayed`, here and in all callers.
        if !(isa(ci, CodeInstance) && isdefined(ci, :edges) && isdefined(ci, :rettype) && decode_effects(ci.ipo_purity_bits).nonoverlayed === ALWAYS_TRUE)
            frame = bck_frame(prog, mi)
            frame === nothing && return why_all("inference failed", mi)
            u = bck_unresolved_may_hold(frame, all_ ? nothing : held, !strict)
            u === false || (skipped = mi)
            u === true && return why_all("a call is not resolved", mi)
            edges = materialize_inference_edges(frame.edges)
            rt = widenconst(ignorelimited(frame.result.result))
        else
            edges = bck_call_edges(prog, m, mi, ci)
            rt = ci.rettype
        end
        root && (bck_held_types!(held, rt) || push!(held, Any))
        if full !== nothing && !(mi in full.followed) && (frame !== nothing || get(interp.codes, mi, nothing) === ci)
            # There is no native code, which would have edges itself
            kept = get(prog.shared.answers, Core.svec(mi, true), nothing)
            if kept === nothing
                bck_follow!(prog, mi, edges, full)
            else
                push!(full.followed, mi)
                push!(full.uses, kept::BckRecord)
            end
        end
        if !all_ && bck_uses_context(prog, m, mi, edges, held)
            flags === nothing || return true
            # Others may find the object there, so once more, with all functions
            all_ = true
            empty!(seen); empty!(todo); append!(todo, first_)
            roots = length(todo)
            skipped = nothing
            continue
        end
        i = 1
        while i <= length(edges)
            e = edges[i]
            i += 1
            if isa(e, CodeInstance) || isa(e, MethodInstance)
                push!(todo, e)
            elseif isa(e, Int)
                sig = edges[i]
                n = Base.abs(e)
                methods = false
                for k = i+1:i+n
                    q = edges[k]
                    isa(q, Method) ? (methods = true) : push!(todo, q)
                end
                i += n + 1
                methods || continue
                ms = bck_findall(prog, sig, n, true)
                ms === nothing && return why_all("a call is not resolved", mi)
                for match in ms
                    push!(todo, specialize_method(match))
                end
            elseif isa(e, Method)
                return why_all("a call is not resolved", mi)
            end
        end
    end
    # Without a handler, the error leaves the function `tt` as well, and what its caller does with an error is looked at there
    skipped === nothing || !handler || return why_all("a call is not resolved, before an error that may be caught", skipped)
    flags === nothing || (flags[] = (handler ? ANSWER_HANDLER : 0x00) | (skipped !== nothing ? ANSWER_SKIPPED : 0x00))
    return false
end
function bck_has_handler(prog::BckProgram, m::Method, mi::MethodInstance)
    src = isdefined(m, :generator) ? retrieve_code_info(mi, get_inference_world(prog.interp)) : bck_source(prog, m)
    return Base.any(s -> isa(s, EnterNode) && s.catch_dest != 0, (src::CodeInfo).code)
end

# Functions of the C library and the runtime that have no handler of their own, call no Julia function, and keep none of their arguments.
# (Some allocate. Then a finalizer may run, which finds the exceptions of handlers in Julia code only.)
# (`jl_datatype_compute_super`, which `supertype` calls, gets nothing but a type. Its handlers throw the exception on or drop it. Conversions of
# numbers call `supertype`.)
const BCK_FOREIGN_NO_HANDLER = Symbol[:memmove, :memcpy, :memset, :memcmp, :memchr, :strlen, :malloc, :calloc, :realloc, :free,
                                      :jl_datatype_compute_super]

# Why the code of one method, as it was lowered, may keep an exception, or `nothing`. With `strict`, any handler and each C function that
# is not known are a reason, and otherwise only a handler after which the method can return.
function bck_method_handlers(prog::BckProgram, m::Method, mi::MethodInstance, strict::Bool)
    src = isdefined(m, :generator) ? retrieve_code_info(mi, get_inference_world(prog.interp)) :
        !isdefined(m, :source) ? nothing : bck_source(prog, m)
    isa(src, CodeInfo) || return "it has no Julia code"
    code = src.code
    for s in code
        strict && bck_calls_foreign(s) && return "a C function that is not known"
        isa(s, EnterNode) && s.catch_dest != 0 || continue
        strict && return "it has a handler"
        # Can the method return after the handler, or does it always throw the exception on?
        reached = BitSet()
        todo = Int[s.catch_dest]
        while !isempty(todo)
            i = pop!(todo)
            (i in reached || i > length(code)) && continue
            push!(reached, i)
            t = code[i]
            if isa(t, ReturnNode)
                return "the handler may return"
            elseif isa(t, GotoNode)
                push!(todo, t.label)
            elseif isa(t, GotoIfNot)
                push!(todo, t.dest, i + 1)
            elseif isexpr(t, :call) && bck_is_rethrow(code, t.args[1]) &&
                    bck_is_own_call(prog, Any[i == 1 ? typeof(rethrow) : Any for i = 1:length(t.args)], NoCallInfo())
                # nothing comes after this
            else
                isa(t, EnterNode) && t.catch_dest != 0 && push!(todo, t.catch_dest)
                push!(todo, i + 1)
            end
        end
    end
    return nothing # a handler around this one, which could return, was looked at as well
end
# Does a statement call a C function that is not in the list? This looks only at names, so more counts than has to.
function bck_calls_foreign(@nospecialize x)
    isa(x, GlobalRef) && return x.name === :llvmcall
    isa(x, QuoteNode) && return x.value === :llvmcall || x.value === Intrinsics.llvmcall
    isa(x, IntrinsicFunction) && return x === Intrinsics.llvmcall
    isa(x, Expr) || return false
    x.head === :foreigncall && !contains_is(BCK_FOREIGN_NO_HANDLER, bck_foreign_name(x)) && return true
    x.head === :cfunction && return true
    return Base.any(bck_calls_foreign, x.args)
end
# Can the code of a method get to something that others find without an argument, or put something there? That is a global that may
# refer to an object of one of these types, constant or not, the current task, and the scope for scoped values.
function bck_uses_context(prog::BckProgram, m::Method, mi::MethodInstance, @nospecialize(edges), held::Vector{Any})
    world = get_inference_world(prog.interp)
    src = isdefined(m, :generator) ? retrieve_code_info(mi, world) : bck_source(prog, m)
    isa(src, CodeInfo) || return true
    unknown = false
    for x in src.code
        isa(x, EnterNode) && isdefined(x, :scope) && return true
        x = isa(x, ReturnNode) ? (isdefined(x, :val) ? x.val : nothing) : isa(x, GotoIfNot) ? x.cond : x
        bck_uses_context(x, src.code, world, held) && return true
        # `Module.name` for a module that is not known
        if isexpr(x, :call, 3) && isa(x.args[1], GlobalRef) && (x.args[1]::GlobalRef).name === :getproperty
            t = bck_lowered_type(x.args[2], src.code, world)
            isa(t, Const) || bck_is_no_module(x.args[2], mi, src) || (unknown = true)
        end
    end
    unknown || return false
    for e in edges
        isa(e, CodeInstance) && (e = get_ci_mi(e))
        isa(e, MethodInstance) && e.specTypes === Tuple{typeof(Base.getproperty),Module,Symbol} && return true
    end
    return false
end
# Is this an argument of another type? It keeps this type if the method assigns nothing to it
function bck_is_no_module(@nospecialize(x), mi::MethodInstance, src::CodeInfo)
    ps = (unwrap_unionall(mi.specTypes)::DataType).parameters
    m = mi.def::Method
    isa(x, SlotNumber) && x.id <= Int(m.nargs) - (m.isva ? 1 : 0) && x.id <= length(ps) || return false
    T = ps[x.id]
    isa(T, DataType) && isconcretetype(T) && T !== Module || return false
    return !Base.any(s -> isexpr(s, :(=)) && s.args[1] === x, src.code)
end
function bck_uses_context(@nospecialize(x), code::Vector{Any}, world::UInt, held::Vector{Any})
    if isa(x, Expr)
        x.head === :meta && return false
        x.head === :foreigncall && contains_is(BCK_CONTEXT, bck_foreign_name(x)) && return true
        for a in x.args
            bck_uses_context(a, code, world, held) && return true
        end
    end
    t = bck_lowered_type(x, code, world)
    t === nothing && return false
    isa(t, Const) || return bck_may_hold(t, held)
    v = t.val
    isa(v, Union{Module,String,SimpleVector,typeof(Vararg)}) && return false # nothing can be stored there
    v === Core.current_scope || v === getglobal || bck_writes_global(v) ||
        isa(v, Function) && !isa(v, Builtin) && contains_is(BCK_CONTEXT, Base.nameof(v)) || bck_may_hold(Core.Typeof(v), held)
end
# Functions, also of the runtime, that lead to the current task
const BCK_CONTEXT = Symbol[:jl_get_current_task, :current_task, :task_local_storage, :get_task_tls]
# The type of a literal, or of a global that is given as such or as `Module.name`, in lowered code. `nothing` for others.
function bck_lowered_type(@nospecialize(x), code::Vector{Any}, world::UInt)
    isa(x, SSAValue) && (x = code[x.id])
    isa(x, QuoteNode) && return Const(x.value)
    if isexpr(x, :call, 3) && isa(x.args[1], GlobalRef) && (x.args[1]::GlobalRef).name === :getproperty
        b = x.args[3]
        t = bck_lowered_type(x.args[2], code, world)
        isa(t, Const) && isa(t.val, Module) && isa(b, QuoteNode) && isa(b.value, Symbol) || return nothing
        x = GlobalRef(t.val, b.value)
    end
    if isa(x, GlobalRef)
        binding = convert(Core.Binding, x)
        return partition_rt(walk_to_leaf_partition(binding, lookup_binding_partition(world, binding), world)[2])
    end
    return isa(x, Union{Nothing,Expr,SSAValue,SlotNumber,Argument,GotoNode,EnterNode,NewvarNode}) ? nothing : Const(x)
end
bck_is_rethrow(code::Vector{Any}, @nospecialize f) = (isa(f, SSAValue) && (f = code[f.id]); isa(f, GlobalRef) && f.name === :rethrow && bck_is_base(f.mod))

# Collect the types of tracked objects that a value of type `t` may refer to. Returns `false` if that could be any.
function bck_held_types!(held::Vector{Any}, @nospecialize(t), depth::Int=0)
    t = widenconst(t)
    isa(t, TypeVar) && (t = t.ub)
    t !== Bottom && t <: Ptr && return false
    bck_kind(t) === BCK_TRACKED || return true
    isa(t, Union) && return bck_held_types!(held, t.a, depth) && bck_held_types!(held, t.b, depth)
    (isa(t, DataType) && isconcretetype(t) && depth < 12) || return false
    contains_is(held, t) && return true
    (t === Task || t === SimpleVector || t.name === Core.TypeName) && return false
    push!(held, t)
    # Their pointers are into their own data
    bck_is_memory(t) && return bck_held_types!(held, t.parameters[2], depth + 1)
    bck_is_memoryref(t) && return bck_held_types!(held, fieldtype(t, :mem), depth + 1)
    for i = 1:fieldcount(t)
        bck_held_types!(held, fieldtype(t, i), depth + 1) || return false
    end
    return true
end

# May a value of type `t` refer to an object of one of these types?
function bck_may_hold(@nospecialize(t), held::Vector{Any}, seen::Vector{Any}=Any[], depth::Int=0)
    isempty(held) && return false
    t = widenconst(t)
    isa(t, TypeVar) && (t = t.ub)
    t === Bottom && return false
    contains_is(held, BckAnswer) && return bck_may_hold_some(t)
    contains_is(held, Any) && return bck_kind(t) === BCK_TRACKED || bck_leads_to_buffer(t)
    isa(t, Union) && return bck_may_hold(t.a, held, seen, depth) || bck_may_hold(t.b, held, seen, depth)
    (t <: Type || t <: Builtin || t <: Union{Symbol,Module}) && return false
    t <: Ptr && return true # it may point to anything
    isa(t, DataType) && !ismutabletype(t) && issingletontype(t) && return false # there is only one such value, and nothing is in it
    # A `String` can have its data in the block of a `Memory{UInt8}`
    t === String && return contains_is(held, Memory{UInt8})
    (isa(t, DataType) && isconcretetype(t) && depth < 12) || return true
    contains_is(held, t) && return true
    (isprimitivetype(t) || contains_is(seen, t)) && return false
    (t === Task || t === SimpleVector) && return true
    push!(seen, t)
    bck_is_memory(t) && return bck_may_hold(t.parameters[2], held, seen, depth + 1)
    bck_is_memoryref(t) && return bck_may_hold(fieldtype(t, :mem), held, seen, depth + 1)
    for i = 1:fieldcount(t)
        bck_may_hold(fieldtype(t, i), held, seen, depth + 1) && return true
    end
    return false
end

# The same for an answer, which has to be good for all objects: `true` if it is for any list of types. A list with `BckAnswer` stands for this.
function bck_may_hold_some(@nospecialize(t), depth::Int=0)
    isa(t, TypeVar) && (t = t.ub)
    t === Bottom && return false
    isa(t, Union) && return bck_may_hold_some(t.a, depth) || bck_may_hold_some(t.b, depth)
    (bck_kind(t) === BCK_TRACKED || bck_leads_to_buffer(t)) && return true
    (t <: Type || t <: Builtin || t <: Union{Symbol,Module}) && return false
    (isa(t, DataType) && isconcretetype(t) && depth < 12) || return true
    (t <: Ptr || ismutabletype(t)) && return true
    for i = 1:fieldcount(t)
        bck_may_hold_some(fieldtype(t, i), depth + 1) && return true
    end
    return false
end

# Is there a call in this method that inference did not resolve, and that gets something which may refer to one of these types? With
# `nothing`, that does not matter. The result is `nothing` if the method always throws an error after these calls, for which `errors` has to be set.
function bck_unresolved_may_hold(frame::InferenceState, held::Union{Nothing,Vector{Any}}, errors::Bool)
    src = frame.src
    r = false
    for i = 1:length(src.code)
        stmt = src.code[i]
        isexpr(stmt, :(=)) && (stmt = stmt.args[2])
        isa(stmt, Expr) && was_reached(frame, i) || continue
        head = stmt.head
        (head === :new_opaque_closure || head === :cfunction) && return true
        head === :call || continue
        f = singleton_type(argextype(stmt.args[1], src, frame.sptypes))
        isa(f, IntrinsicFunction) && f !== Intrinsics.atomic_pointermodify && continue
        isa(f, Builtin) && contains_is(BCK_CALLS_NONE, f) && continue
        info = frame.stmt_info[i]
        if isa(info, UnionSplitApplyCallInfo) && length(info.infos) == 1
            info = info.infos[1]
        end
        if isa(info, ApplyCallInfo) && length(info.arginfo) == length(stmt.args) - 3
            ok = bck_all_edges(info.call)
            for k = 1:length(info.arginfo)
                a = info.arginfo[k]
                if a === nothing # not iterated
                    ok &= widenconst(argextype(stmt.args[k+3], src, frame.sptypes)) <: Union{Tuple,SimpleVector}
                else
                    for c in a.each; ok &= bck_all_edges(c.info); end
                end
            end
            ok && continue
        end
        bck_all_edges(info) && continue
        if held !== nothing
            Base.any(a -> !bck_is_fieldtype(src, a, frame.sptypes) && bck_may_hold(argextype(a, src, frame.sptypes), held), stmt.args) || continue
        end
        errors && !bck_may_return(frame, i) || return true
        r = nothing
    end
    return r
end
# `Core.fieldtype` only ever returns a `Type` or `Core.TypeofVararg` (never a tracked heap object),
# even though inference widens its return type to `Any` when the field name is not constant (e.g. `setproperty!`).
function bck_is_fieldtype(src::CodeInfo, @nospecialize(a), sptypes::Vector{VarState})
    if isa(a, SSAValue)
        s = src.code[a.id]
        isexpr(s, :(=)) && (s = s.args[2])
        return isexpr(s, :call) && singleton_type(argextype(s.args[1], src, sptypes)) === Core.fieldtype
    elseif isa(a, SlotNumber)
        a.id > Int(src.nargs) || return false
        found = false
        for s in src.code
            isexpr(s, :(=)) && s.args[1] === a || continue
            rhs = s.args[2]
            isexpr(rhs, :call) && singleton_type(argextype(rhs.args[1], src, sptypes)) === Core.fieldtype || return false
            found = true
        end
        return found
    end
    return false
end
# Can the method return after the statement `i`? As far as inference knows which calls always throw an error. (A handler in the method does not count here.)
function bck_may_return(frame::InferenceState, i::Int)
    code = frame.src.code
    reached = BitSet()
    todo = Int[i]
    while !isempty(todo)
        i = pop!(todo)
        (i in reached || i > length(code) || !was_reached(frame, i)) && continue
        push!(reached, i)
        s = code[i]
        if isa(s, ReturnNode)
            isdefined(s, :val) && return true
        elseif isa(s, GotoNode)
            push!(todo, s.label)
        elseif isa(s, GotoIfNot)
            push!(todo, s.dest, i + 1)
        elseif frame.ssavaluetypes[i] !== Bottom
            push!(todo, i + 1)
        end
    end
    return false
end
# Builtin functions that call no other function
const BCK_CALLS_NONE = Any[(===), isa, typeof, isdefined, nfields, Core.sizeof, Core.getfield, Core.setfield!, Core.swapfield!, Core.replacefield!,
    Core.setfieldonce!, Core.tuple, typeassert, compilerbarrier, Core.ifelse, donotdelete, throw, fieldtype, apply_type, (<:), Core.throw_methoderror,
    Core._typevar, Core.isdefinedglobal, getglobal, setglobal!, Core.memorynew, memoryrefnew, memoryrefget, memoryrefset!, memoryrefoffset,
    memoryref_isassigned, memoryrefunset!, unsafe_memoryrefload, unsafe_memoryrefstore!, const_memoryrefget, Core.memoryrefswap!,
    Core.memoryrefreplace!, Core.memoryrefsetonce!, Core.svec, Core._svec_len, Core._svec_ref, Core.current_scope, Core.applicable,
    Core.get_binding_type, Core.has_free_typevars]
# Is there an edge for everything that this call may reach?
bck_all_edges(@nospecialize info::CallInfo) = isa(info, Union{MethodMatchInfo,UnionSplitInfo,InvokeCallInfo,InvokeCICallInfo,MethodResultPure})

# A symmetric relation between variables: `a` and `b` are related if there may be a tracked object that can be reached from
# both. The last variable stands for everything that code outside of the method can reach: the caller, other tasks,
# globals. All rules are for one position in the code, so a variable that gets a new value in a loop forgets the old one.
struct BckReach
    n::Int
    w::Int
    bits::Vector{UInt64}
    row::Vector{UInt64} # scratch space
    col::Vector{UInt64}
end
function BckReach(n::Int)
    w = (n + 63) >> 6
    R = BckReach(n, w, fill!(Vector{UInt64}(undef, n * w), UInt64(0)), fill!(Vector{UInt64}(undef, w), UInt64(0)), fill!(Vector{UInt64}(undef, w), UInt64(0)))
    bck_relate!(R, n, n)
    return R
end
bck_copy(R::BckReach) = BckReach(R.n, R.w, copy(R.bits), R.row, R.col)
bck_related(R::BckReach, a::Int, b::Int) = (R.bits[(a-1)*R.w+((b-1)>>6)+1] >> ((b - 1) & 63)) & 1 != 0
function bck_relate!(R::BckReach, a::Int, b::Int)
    R.bits[(a-1)*R.w+((b-1)>>6)+1] |= UInt64(1) << ((b - 1) & 63)
    R.bits[(b-1)*R.w+((a-1)>>6)+1] |= UInt64(1) << ((a - 1) & 63)
    return
end
function bck_eachbit(f, x::Vector{UInt64}, from::Int, w::Int)
    for i = 1:w
        c = x[from+i]
        while c != 0
            f((i - 1) * 64 + trailing_zeros(c) + 1)
            c &= c - 1
        end
    end
    return
end
# Returns whether `R` changed
function bck_merge!(R::BckReach, S::BckReach)
    changed = false
    for i = 1:length(R.bits)
        c = R.bits[i] | S.bits[i]
        c == R.bits[i] || (R.bits[i] = c; changed = true)
    end
    return changed
end
function bck_forget!(R::BckReach, a::Int)
    bck_eachbit(b -> (R.bits[(b-1)*R.w+((a-1)>>6)+1] &= ~(UInt64(1) << ((a - 1) & 63)); nothing), R.bits, (a - 1) * R.w, R.w)
    for i = 1:R.w
        R.bits[(a-1)*R.w+i] = 0
    end
    return
end

# `d` gets a new value. All that can be reached from it is new, or can be reached from one of `srcs`
function bck_define!(R::BckReach, d::Int, srcs::Vector{Int})
    row = fill!(R.row, UInt64(0))
    for s in srcs, i = 1:R.w
        row[i] |= R.bits[(s-1)*R.w+i]
    end
    row[((d-1)>>6)+1] &= ~(UInt64(1) << ((d - 1) & 63))
    bck_forget!(R, d)
    bck_eachbit(b -> bck_relate!(R, d, b), row, 0, R.w)
    bck_relate!(R, d, d)
    return
end

# Everything that can be reached from one of `as` may now also reach one of `bs`: a value of `bs` is stored somewhere in `as`
function bck_join!(R::BckReach, as::Vector{Int}, bs::Vector{Int})
    (isempty(as) || isempty(bs)) && return
    row = fill!(R.row, UInt64(0)); col = fill!(R.col, UInt64(0))
    for i = 1:R.w
        for a in as; row[i] |= R.bits[(a-1)*R.w+i]; end
        for b in bs; col[i] |= R.bits[(b-1)*R.w+i]; end
    end
    bck_eachbit(row, 0, R.w) do a
        for i = 1:R.w
            R.bits[(a-1)*R.w+i] |= col[i]
        end
    end
    bck_eachbit(col, 0, R.w) do b
        for i = 1:R.w
            R.bits[(b-1)*R.w+i] |= row[i]
        end
    end
    return
end

# A method with so many variables that this would take too much memory gets no hints
const BCK_MAX_REACH = 1 << 23
const BCK_MAX_PAIRS = 1 << 26 # the same for the check of the optimized code
bck_reach_size(nvars::Int, nblocks::Int) = nvars * ((nvars + 63) >> 6) * nblocks

#############################
# Types                     #
#############################

# Is `t` an array or memory whose buffer can be released?
function bck_has_buffer(@nospecialize t)
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) || return false
    bck_is_array(t) || (bck_is_memory(t) && t.parameters[1] === :not_atomic) || return false
    T = bck_is_array(t) ? t.parameters[1] : t.parameters[2]
    bck_kind(T, 1) !== BCK_TRACKED || return false
    mt = bck_is_array(t) ? bck_memory_type(t) : t
    return Base.datatype_layoutsize(mt) > 0 || Base.isbitsunion(T)
end
bck_buffer_memtype(@nospecialize t) = (t = widenconst(t); bck_is_array(t) ? bck_memory_type(t) : t)

# Can an object of this type get a reference to a tracked object that it did not have? Not if it is an array of plain data.
function bck_can_refer(@nospecialize t)
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) || return true
    bck_is_array(t) && return bck_kind(t.parameters[1], 1) === BCK_TRACKED || bck_holds_ptr(t.parameters[1])
    (bck_is_memory(t) || bck_is_memoryref(t)) && return bck_kind(t.parameters[2], 1) === BCK_TRACKED || bck_holds_ptr(t.parameters[2])
    (t === Task || t.name.module === Core && t.name !== Tuple.name) && return true
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        (bck_kind(ft, 1) === BCK_TRACKED || bck_holds_ptr(ft)) && (ismutabletype(t) || bck_can_refer(ft)) && return true
    end
    return false
end

# Functions of the table give no array the buffer of another one of their arguments. Others can, also below a method that was checked, and their signature says so
bck_never_links(callee::BckFn) = callee.status === :trusted && callee.mi === nothing

# May a finalizer for (or callable of) type `t` reach something that a hint could free?
# It may run long after its object died, and in the newest world, where the function may have another method than the one that
# was checked. So only the type counts here, and not what the finalizer does.
function bck_finalizer_reaches(@nospecialize(t), seen::Vector{Any}=Any[])
    t = widenconst(t)
    t === Bottom && return false
    t isa TypeVar && return bck_finalizer_reaches(t.ub, seen)
    t isa Union && return bck_finalizer_reaches(t.a, seen) || bck_finalizer_reaches(t.b, seen)
    t = unwrap_unionall(t)
    t isa Union && return bck_finalizer_reaches(t.a, seen) || bck_finalizer_reaches(t.b, seen)
    t isa Type || return true
    t <: Type && return false
    t isa DataType || return true
    (t === Symbol || t === Module || t <: Builtin) && return false
    bck_holds_ptr(t) && return true
    (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t) || t === Task) && return true
    isprimitivetype(t) && return false
    isconcretetype(t) || return true
    (t.name.module === Core && t.name !== Tuple.name) && return true
    contains_is(seen, t) && return false
    length(seen) < 200 || return true
    push!(seen, t)
    for i = 1:fieldcount(t)
        bck_finalizer_reaches(fieldtype(t, i), seen) && return true
    end
    return false
end

# The fields of a new object of type `t`, and of the objects in them, that hold a buffer which can be released
function bck_buffer_fields(@nospecialize(t), paths::Vector{Vector{Int}}=Vector{Int}[], path::Vector{Int}=Int[])
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) && length(path) < 3 || return paths
    (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t) || t === Task || bck_kind(t) !== BCK_TRACKED) && return paths
    # Types of Base may share their memory in ways that are not known here. These do not.
    n = t.name
    !bck_is_base(n.module) || n === Tuple.name || n === Core.NamedTuple.body.body.name ||
        n === Base.Pair.body.body.name || n === Base.RefValue.body.name || n === Base.Some.body.name ||
        n === Base.Dict.body.body.name || n === Base.Set.body.name || n === Base.BitArray.body.name || return paths
    bck_has_pointer(t) && return paths # its memory is used by trusted code
    for i = 1:min(fieldcount(t), datatype_min_ninitialized(t))
        length(paths) < 8 || break
        isfieldatomic(t, i) && continue
        ft = fieldtype(t, i)
        if bck_has_buffer(ft)
            push!(paths, Int[path..., i])
        else
            bck_buffer_fields(ft, paths, Int[path..., i])
        end
    end
    return paths
end

bck_isssa(fn::BckFn, v::Int) = (s = fn.ssa[v]; 0 < s <= length(fn.vars) && fn.vars[s] == v)
function bck_vartype(fn::BckFn, v::Int)
    s = fn.ssa[v]
    bck_isssa(fn, v) && return widenconst((fn.ir::IRCode).stmts[s][:type])
    if s < 0 && -s <= length(fn.params) && fn.params[-s] == v
        n = length(fn.argtypes)
        return widenconst(-s <= n ? fn.argtypes[-s] : fn.parttypes[-s-n])
    end
    return Any
end

#############################
# Placement                 #
#############################

const HINT_FINALIZE   = 0x01 # run the finalizers of `var`
const HINT_BUFFER     = 0x02 # free the buffer of `var`
const HINT_FIELD      = 0x03 # free the buffer in the field `path` of `var`
const HINT_GROWN      = 0x04 # free the buffer that `var` had before the call `after`, if it has another one now
const HINT_DICT_GROWN = 0x05 # free the old `slots`, `keys`, `vals` of a `Dict` or `Set` after a call that rehashed it

# The transfer function for one operation
function bck_reach_op!(prog::BckProgram, R::BckReach, fn::BckFn, op::BckOp)
    k = op.kind
    ext = R.n
    args = Int[a for a in op.args if a > 0 && !fn.shared[a]]
    dst = op.dst > 0 && !fn.shared[op.dst] ? op.dst : 0
    if k === OP_ALLOC && op.idx > 0 && isa((fn.ir::IRCode).stmts[op.idx][:stmt], EnterNode)
        # the slots of a handler only have to exist, and may have a value already
        dst > 0 && bck_relate!(R, dst, dst)
    elseif k === OP_ALLOC || k === OP_COPY || k === OP_LOAD || k === OP_PRES || k === OP_PTR
        dst > 0 && bck_define!(R, dst, args)
    elseif k === OP_JOIN || k === OP_RECV
        dst > 0 && bck_define!(R, dst, Int[ext])
    elseif k === OP_STORE
        length(args) == 2 && bck_join!(R, args[1:1], args[2:2])
    elseif k === OP_SEND
        bck_join!(R, Int[ext], args)
    elseif k === OP_SPAWN || k === OP_TAINT
        push!(args, ext)
        bck_join!(R, args, args)
        dst > 0 && bck_define!(R, dst, args)
    elseif k === OP_CALL
        callee = op.fn::BckFn
        result = Int[]
        if callee.tainted || callee.keeps
            push!(args, ext)
            bck_join!(R, args, args)
            result = args
        else
            callee.ret == RET_NEW && callee.created || push!(result, ext)
            for g = 1:length(callee.group)
                callee.group[g] == g || continue
                S = Int[op.args[i] for i = 1:length(op.args) if callee.group[i] == g && op.args[i] > 0 && !fn.shared[op.args[i]]]
                isempty(S) && continue
                m = callee.mode[g]
                m === M_MOVE && bck_join!(R, Int[ext], S)
                m === M_BORROW || bck_never_links(callee) && !any(a -> bck_can_refer(bck_vartype(fn, a)), S) || bck_join!(R, S, S)
                callee.ret == g && (result = S)
            end
            caught = bck_caught(prog, callee)
            if op.a != 0 # see `bck_catches`
                bck_join!(R, Int[ext], args)
                push!(result, ext)
            else
                saved = Int[op.args[i] for i = 1:length(op.args) if callee.group[i] in caught.kept && op.args[i] > 0 && !fn.shared[op.args[i]]]
                bck_join!(R, Int[ext], saved)
                caught.result && push!(result, ext)
            end
        end
        dst > 0 && bck_define!(R, dst, result)
    elseif k === OP_FIN
        bck_finalizer_reaches(bck_vartype(fn, op.args[1])) && bck_join!(R, Int[ext], args)
    end
    return
end

function bck_reach_flow(prog::BckProgram, fn::BckFn)
    nb = length(fn.blocks)
    n = length(fn.parent) + 1
    ins = Vector{BckReach}(undef, nb)
    R = BckReach(n)
    for v in fn.params
        (v == 0 || fn.shared[v]) && continue
        bck_relate!(R, v, v)
        bck_relate!(R, v, n)
        for u in fn.params
            u == 0 || fn.shared[u] || bck_relate!(R, u, v)
        end
    end
    ins[1] = R
    work = BitSet((1,))
    into!(j::Int, S::BckReach) = begin
        if !isassigned(ins, j)
            ins[j] = bck_copy(S)
            push!(work, j)
        elseif bck_merge!(ins[j], S)
            push!(work, j)
        end
        nothing
    end
    function thrown(R::BckReach, op::BckOp)
        S = bck_copy(R)
        bck_join!(S, Int[n], Int[a for a in op.args if a > 0 && !fn.shared[a]])
        return S
    end
    while !isempty(work)
        i = popfirst!(work)
        b = fn.blocks[i]
        R = bck_copy(ins[i])
        b.handler == 0 || into!(b.handler, R)
        for op in b.ops
            # The exception may refer to all operands, and others can reach them from the start of the handler
            b.handler == 0 || into!(b.handler, thrown(R, op))
            bck_reach_op!(prog, R, fn, op)
            b.handler == 0 || into!(b.handler, thrown(R, op))
        end
        for s in b.succs
            into!(s, R)
        end
    end
    return ins
end

# Could it be that something in the region `r` of `fn` shares the buffer of a `Vector` in the region? Follows what is passed
# to other methods. Arrays that refer to the same `Array` do not matter, they all see its new buffer.
const BCK_SAME_ARRAY = Symbol[:push!, :pushfirst!, :append!, :prepend!, :resize!, :sizehint!, :insert!, :deleteat!, :splice!, :empty!, :setindex!, :fill!,
    :copyto!, :getindex, :iterate, :first, :last, :view, :pop!, :popfirst!, :reverse!, :sort!, :partialsort!, :unique!, :filter!, :replace!,
    :delete!, :get!, :in!, :print, :println, :write]
const BCK_GROWS = Symbol[:push!, :pushfirst!, :append!, :prepend!, :resize!, :sizehint!, :insert!, :splice!]
const BCK_DICT_GROWS = Symbol[:setindex!, :get!, :sizehint!, :push!, :in!]
bck_table_name(fn::BckFn) = (f = singleton_type(fn.argtypes[1]); isa(f, Function) ? Base.nameof(f)::Symbol : Symbol(""))

function bck_may_share(fn::BckFn, r::Int, seen::Vector{Tuple{BckFn,Int}}=Tuple{BckFn,Int}[])
    for (f, q) in seen
        f === fn && q == r && return false # it is being looked at
    end
    push!(seen, (fn, r))
    (fn.tainted || r == 0) && return true
    inr(v::Int) = v > 0 && bck_region(fn, v) == r
    for b in fn.blocks, op in b.ops
        k = op.kind
        if k === OP_LOAD && inr(op.dst)
            t = bck_vartype(fn, op.dst)
            isa(t, DataType) && isconcretetype(t) && !bck_is_memory(t) && !bck_is_memoryref(t) || return true
        elseif k === OP_SPAWN || k === OP_SEND || k === OP_JOIN || k === OP_RECV || k === OP_TAINT
            (inr(op.dst) || any(inr, op.args)) && return true
        elseif k === OP_CALL
            callee = op.fn::BckFn
            if op.dst > 0 && inr(op.dst) && callee.ret == RET_NEW && !bck_has_buffer(bck_vartype(fn, op.dst))
                if callee.status !== :trusted
                    for c in callee.blocks
                        c.term == 0x01 && c.retv > 0 && !callee.shared[c.retv] && bck_may_share(callee, bck_region(callee, c.retv), seen) && return true
                    end
                elseif callee.mi !== nothing
                    return true
                end
            end
            for g = 1:length(callee.group)
                callee.group[g] == g || continue
                S = Int[op.args[i] for i = 1:length(op.args) if callee.group[i] == g && inr(op.args[i])]
                isempty(S) && continue
                callee.mode[g] === M_MOVE && return true
                # An array that is alone cannot be put anywhere. But code of others that changes it can take the buffer out of it
                length(S) == 1 && callee.ret != g && bck_has_buffer(bck_vartype(fn, S[1])) &&
                    (callee.mode[g] === M_BORROW || bck_never_links(callee)) && continue
                if callee.status !== :trusted
                    bck_may_share(callee, bck_region(callee, callee.params[g]), seen) && return true
                elseif callee.mi !== nothing
                    return true
                else
                    callee.ret != g && callee.mode[g] === M_BORROW && continue
                    contains_is(BCK_SAME_ARRAY, bck_table_name(callee)) || return true
                end
            end
        end
    end
    return false
end

# May the callee give the array or container in its parameter `g` another buffer?
function bck_may_grow(fn::BckFn, g::Int, grows::Vector{Symbol}=BCK_GROWS, seen::Vector{Tuple{BckFn,Int}}=Tuple{BckFn,Int}[])
    fn.mode[g] === M_MUT || return false
    # Functions of others may have given the old buffer to their result: `ret=:fresh` only says that the caller has no other name for it
    fn.status === :trusted && return fn.mi === nothing && contains_is(grows, bck_table_name(fn))
    for (f, q) in seen
        f === fn && q == g && return false
    end
    push!(seen, (fn, g))
    r = bck_region(fn, fn.params[g])
    for b in fn.blocks, op in b.ops
        op.kind === OP_CALL || continue
        callee = op.fn::BckFn
        for i = 1:length(op.args)
            h = callee.group[i]
            (h == 0 || op.args[i] == 0 || bck_region(fn, op.args[i]) != r) && continue
            bck_may_grow(callee, h, grows, seen) && return true
        end
    end
    return false
end

# Is a result of `callee` free of objects that trusted code outside of Base made? These may rely on their fields in ways
# that are not known, for example in a finalizer.
function bck_known_result(callee::BckFn, seen::Vector{BckFn}=BckFn[])
    callee.status === :trusted && return callee.mi === nothing
    contains_is(seen, callee) && return true
    push!(seen, callee)
    for b in callee.blocks, op in b.ops
        op.kind === OP_CALL && op.dst > 0 && !callee.shared[op.dst] && (op.fn::BckFn).ret == RET_NEW || continue
        bck_known_result(op.fn::BckFn, seen) || return false
    end
    return true
end

struct BckCandidate
    var::Int
    class::Int
    paths::Vector{Vector{Int}} # empty if it is an array
end

# The variables that hints are for, once each
# The values that are undefined if the code came from some of the blocks before: a hint would read an array that is not there.
# Phi nodes only have that on ways where the variable is not used.
function bck_maybe_undefined(ir::IRCode)
    U = BitSet()
    changed = true
    while changed
        changed = false
        for i = 1:length(ir.stmts)
            i in U && continue
            stmt = ir.stmts[i][:stmt]
            u = isa(stmt, PhiNode) || isa(stmt, PhiCNode) ? bck_any_undefined(U, stmt.values) :
                isa(stmt, UpsilonNode) ? !isdefined(stmt, :val) || bck_is_undefined(U, stmt.val) :
                isa(stmt, PiNode) ? bck_is_undefined(U, stmt.val) : bck_is_undefined(U, stmt)
            u && (push!(U, i); changed = true)
        end
    end
    return U
end
bck_is_undefined(U::BitSet, @nospecialize v) = isa(v, SSAValue) && v.id in U
function bck_any_undefined(U::BitSet, vals::Vector{Any})
    for k = 1:length(vals)
        (!isassigned(vals, k) || bck_is_undefined(U, vals[k])) && return true
    end
    return false
end

function bck_candidates(fn::BckFn, undefined::BitSet)
    ir = fn.ir::IRCode
    # Variables of one class may be the same object. Others are not, unless one was loaded from somewhere.
    n = length(fn.parent)
    class = Int[i for i = 1:n]
    find(i::Int) = (while class[i] != i; class[i] = class[class[i]]; i = class[i]; end; i)
    made = falses(n); madecall = falses(n); other = falses(n)
    for b in fn.blocks, op in b.ops
        d = op.dst
        (d > 0 && !fn.shared[d]) || continue
        k = op.kind
        if k === OP_ALLOC
            made[d] = true
        elseif k === OP_COPY || (k === OP_CALL && (op.fn::BckFn).ret > 0)
            linked = false
            for (i, a) in enumerate(op.args)
                (a == 0 || fn.shared[a]) && continue
                k === OP_CALL && (op.fn::BckFn).group[i] != (op.fn::BckFn).ret && continue
                t, u = bck_vartype(fn, d), bck_vartype(fn, a)
                (k === OP_COPY && length(op.args) == 1 || t === u || bck_has_buffer(t) && bck_has_buffer(u) && bck_buffer_memtype(t) === bck_buffer_memtype(u)) || continue
                class[find(d)] = find(a)
                linked = true
            end
            linked || (other[d] = true)
        elseif k === OP_CALL
            made[d] = true
            bck_known_result(op.fn::BckFn) ? (madecall[d] = true) : (other[d] |= !bck_has_buffer(bck_vartype(fn, d)))
        else
            other[d] = true
        end
    end
    for v = 1:n
        r = find(v)
        made[v] && (made[r] = true); madecall[v] && (madecall[r] = true); other[v] && (other[r] = true)
    end
    cands = BckCandidate[]
    for v = 1:n
        bck_isssa(fn, v) && !fn.shared[v] && !fn.token[v] && fn.ptrk[v] == -1 || continue
        # A variable for these has its value earlier than the statement
        isa(ir.stmts[fn.ssa[v]][:stmt], Union{PhiCNode,UpsilonNode}) && continue
        fn.ssa[v] in undefined && continue
        r = find(v)
        made[r] && !other[r] || continue
        t = bck_vartype(fn, v)
        if bck_has_buffer(t)
            push!(cands, BckCandidate(v, r, Vector{Int}[]))
        elseif madecall[r]
            paths = bck_buffer_fields(t)
            isempty(paths) || push!(cands, BckCandidate(v, r, paths))
        end
    end
    return cands
end

# Which objects in a value have a finalizer: each is a path of fields, and 0 if it was registered in the method or a callee, or
# else the number of the argument that is at this place. Those that cannot be found are left out. They are finalized later.
const BckFinPath = Tuple{Vector{Int},Int}
struct BckFinalizers
    results::IdDict{BckFn,Vector{BckFinPath}} # for the result of each callee
end

# Follow `v` to the variables that it is a copy of, and call `f` for the ones that are not a copy
function bck_sources!(f, fn::BckFn, defs::IdDict{Int,Vector{BckOp}}, v::Int, seen::BitSet=BitSet())
    v in seen && return
    push!(seen, v)
    ops = get(defs, v, nothing)
    if ops !== nothing && all(op -> op.kind === OP_COPY && length(op.args) == 1 && bck_vartype(fn, op.args[1]) == bck_vartype(fn, v), ops)
        for op in ops
            bck_sources!(f, fn, defs, op.args[1], seen)
        end
        return
    end
    f(v)
    return
end

function bck_definitions(fn::BckFn)
    defs = IdDict{Int,Vector{BckOp}}()
    for b in fn.blocks, op in b.ops
        op.dst > 0 && push!(get!(Vector{BckOp}, defs, op.dst), op)
    end
    return defs
end

function bck_finalizers!(F::BckFinalizers, fn::BckFn)
    known = get(F.results, fn, nothing)
    known === nothing || return known
    out = F.results[fn] = BckFinPath[] # also what a recursive call sees
    if fn.ir === nothing || fn.status === :trusted
        fn.fins && push!(out, (Int[], 0))
        return out
    end
    defs = bck_definitions(fn)
    registered = BitSet()
    for b in fn.blocks, op in b.ops
        op.kind === OP_FIN && bck_sources!(v -> push!(registered, v), fn, defs, op.args[1])
    end
    for b in fn.blocks
        b.term == 0x01 && b.retv > 0 && !fn.shared[b.retv] && bck_finalizers!(out, F, fn, defs, registered, b.retv, Int[])
    end
    return out
end

function bck_finalizers!(out::Vector{BckFinPath}, F::BckFinalizers, fn::BckFn, defs::IdDict{Int,Vector{BckOp}}, registered::BitSet, v::Int, path::Vector{Int})
    ir = fn.ir::IRCode
    add!(p::Vector{Int}, k::Int) = begin
        length(p) <= 3 && length(out) < 8 && !any(x -> x[1] == p && x[2] == k, out) && push!(out, (p, k))
        nothing
    end
    bck_sources!(fn, defs, v) do u
        u in registered && add!(path, 0)
        for i = 1:length(fn.argtypes)
            fn.params[i] == u && add!(path, i)
        end
        # An immutable value that was taken apart is made again where it is needed, so this does not have to be the only variable for it.
        fn.ssa[u] > 0 || return
        stmt = ir.stmts[fn.ssa[u]][:stmt]
        if isexpr(stmt, :new) || isexpr(stmt, :call) && singleton_type(argextype(stmt.args[1], ir)) === Core.tuple
            t = widenconst(ir.stmts[fn.ssa[u]][:type])
            (isa(t, DataType) && isconcretetype(t) && length(path) < 3) || return
            for i = 2:length(stmt.args)
                (!ismutabletype(t) || isconst(t, i - 1)) || continue
                x = stmt.args[i]
                a = isa(x, SSAValue) ? fn.vars[x.id] : isa(x, Argument) && x.n <= length(fn.params) ? fn.params[x.n] : 0
                a > 0 && !fn.shared[a] && bck_finalizers!(out, F, fn, defs, registered, a, Int[path..., i - 1])
            end
            return
        end
        for op in get(defs, u, ())
            op.kind === OP_CALL || continue
            callee = op.fn::BckFn
            for (p, k) in bck_finalizers!(F, callee)
                q = Int[path..., p...]
                if k == 0
                    add!(q, 0)
                elseif length(q) <= 3 && k <= length(op.args) && op.args[k] > 0 && !fn.shared[op.args[k]]
                    bck_finalizers!(out, F, fn, defs, registered, op.args[k], q)
                end
            end
        end
        return
    end
    return
end

# Is there surely a mutable object at this place in a value of type `t`? If so, then it can be loaded.
function bck_has_object(@nospecialize(t), path::Vector{Int})
    t = widenconst(t)
    for i in path
        isa(t, DataType) && isconcretetype(t) && i <= datatype_min_ninitialized(t) && !isfieldatomic(t, i) || return false
        t = fieldtype(t, i)
    end
    return ismutabletype(unwrap_unionall(t))
end

# Variables that are used later. `bck_liveness!` sets `live` of each block
function bck_op_uses!(live::BitSet, op::BckOp)
    op.dst > 0 && delete!(live, op.dst)
    for a in op.args
        a > 0 && push!(live, a)
    end
    return live
end

function bck_liveness!(fn::BckFn)
    for b in fn.blocks
        empty!(b.live)
    end
    changed = true
    while changed
        changed = false
        for i = length(fn.blocks):-1:1
            b = fn.blocks[i]
            L = bck_live_out(fn, b)
            for j = length(b.ops):-1:1
                bck_op_uses!(L, b.ops[j])
                b.handler == 0 || union!(L, fn.blocks[b.handler].live)
            end
            if length(L) != length(b.live)
                b.live = L
                changed = true
            end
        end
    end
    return
end

function bck_live_out(fn::BckFn, b::BckBlock)
    L = BitSet()
    for s in b.succs
        union!(L, fn.blocks[s].live)
    end
    b.term == 0x01 && b.retv > 0 && push!(L, b.retv)
    b.handler == 0 || union!(L, fn.blocks[b.handler].live)
    return L
end

# Is there anything in this method that a hint could be for? Then it is analyzed again, as it runs.
function bck_may_have_hints(fn::BckFn)
    bad = BitSet(); fins = BitSet()
    bck_signature!(fn, bad, fins)
    return !isempty(fins) || !isempty(bck_candidates(fn, bck_maybe_undefined(fn.ir::IRCode)))
end

"""
    bck_place_hints!(prog, fn)

Find where objects die that were created in `fn`, and put hints there. Only paths that return are considered. Where a whole
region dies, there is also a `release` in the abstract program.
"""
function bck_place_hints!(prog::BckProgram, fn::BckFn)
    (fn.annotated && fn.status === :checked && fn.role === :call && isempty(fn.violations)) || return
    ir = fn.ir::IRCode
    undefined = bck_maybe_undefined(ir)
    bad = BitSet(); fins = BitSet()
    bck_signature!(fn, bad, fins)
    caught = bck_caught_regions(prog, fn)
    if !isempty(caught)
        union!(bad, caught)
        why = Base.any(h -> h[3], bck_caught(prog, fn).handlers) ? BCK_WHY_CAUGHT : BCK_WHY_CALLEE
        for q in caught
            fn.pgroup[q] == 0 && bck_refused(fn, bck_str(why, ": nothing in the region of variable ", q, " is a `release` of the abstract program, or finalized early"))
        end
    end
    # objects with finalizers in each region: a variable, and where the object is in its value
    objects = IdDict{Int,Vector{Tuple{Int,Vector{Int}}}}()
    if !isempty(fins)
        F = BckFinalizers(IdDict{BckFn,Vector{BckFinPath}}())
        for b in fn.blocks, op in b.ops
            v = op.kind === OP_FIN ? op.args[1] : op.dst
            (v > 0 && bck_isssa(fn, v)) || continue
            isa(ir.stmts[fn.ssa[v]][:stmt], Union{PhiCNode,UpsilonNode}) && continue
            fn.ssa[v] in undefined && continue
            r = bck_region(fn, v)
            (r == 0 || fn.pgroup[r] != 0 || r in bad) && continue
            paths = op.kind === OP_FIN ? BckFinPath[(Int[], 0)] :
                op.kind === OP_CALL && (op.fn::BckFn).fins && (op.fn::BckFn).ret == RET_NEW ? bck_finalizers!(F, op.fn::BckFn) : continue
            for (p, k) in paths
                k == 0 && bck_has_object(bck_vartype(fn, v), p) || continue
                l = get!(Vector{Tuple{Int,Vector{Int}}}, objects, r)
                any(x -> x[1] == v && x[2] == p, l) || push!(l, (v, p))
            end
        end
    end
    cands = bck_candidates(fn, undefined)
    bck_reach_size(length(fn.parent) + 1, length(fn.blocks)) > BCK_MAX_REACH && empty!(cands)
    isempty(cands) && isempty(objects) && return
    bck_liveness!(fn)
    nb = length(fn.blocks)
    # blocks from which the function can return
    canret = BitSet()
    ishandler = BitSet()
    preds = Vector{Int}[Int[] for _ = 1:nb]
    for (i, b) in enumerate(fn.blocks)
        b.term == 0x01 && push!(canret, i)
        b.handler == 0 || push!(ishandler, b.handler)
        for s in b.succs
            push!(preds[s], i)
        end
    end
    changed = true
    while changed
        changed = false
        for (i, b) in enumerate(fn.blocks)
            i in canret && continue
            for s in b.succs
                s in canret && (push!(canret, i); changed = true; break)
            end
        end
    end
    islive(L::BitSet, r::Int) = begin
        for v in L
            bck_region(fn, v) == r && return true
        end
        return false
    end
    # The basic blocks that end in each block of the abstract program, to find the predecessors of a block
    endof = zeros_int(length(ir.cfg.blocks))
    for i = 2:nb
        bb = fn.blocks[i].bb
        bb == 0 || (endof[bb] = i)
    end
    domtree = construct_domtree(ir)
    # Is the SSA value `s` defined after statement `after`, or after the phi nodes of `bb`?
    function defined(s::Int, after::Int, bb::Int)
        d = block_for_inst(ir, s)
        b = after == 0 ? bb : block_for_inst(ir, after)
        d == b && return after == 0 ? isa(ir.stmts[s][:stmt], PhiNode) : s <= after
        return dominates(domtree, d, b)
    end
    # The operations to insert: block => position => region => variables
    inserts = Base.Dict{Tuple{Int,Int,Int},Vector{Int}}()
    placed = Tuple{Tuple{Int,Int,Int},BckHint}[]
    function put!(key::Tuple{Int,Int,Int}, v::Int, isop::Bool, after::Int, before::Int, bb::Int, kind::UInt8, path::Vector{Int})
        if isop
            l = get!(Vector{Int}, inserts, key)
            contains_is(l, v) || push!(l, v)
        end
        push!(placed, (isop ? key : (0, 0, 0), BckHint(0, v, after, before, bb, kind === HINT_FINALIZE, kind, path)))
        return
    end
    # objects with finalizers: where the region dies
    function putobjects!(i::Int, j::Int, r::Int, U::BitSet, after::Int, bb::Int)
        # the object that was created last goes first
        for (v, path) in Base.sort(objects[r]; by = x -> fn.ssa[x[1]], rev = true)
            v in U && defined(fn.ssa[v], after, bb) && put!((i, j, r), v, true, after, 0, bb, HINT_FINALIZE, path)
        end
    end
    ext = length(fn.parent) + 1
    reach = isempty(cands) ? BckReach[] : bck_reach_flow(prog, fn)
    # Can `v` be released, if `L` is live?
    dead(R::BckReach, U::BitSet, L::BitSet, v::Int) = begin
        v in U && !bck_related(R, v, ext) || return false
        for x in L
            fn.shared[x] || !bck_related(R, v, x) || return false
        end
        return true
    end
    # Of those that may be the same object, the one that was needed until here is released, or else the one that got its value
    # last: a phi node, and not one of the values that go into it.
    function putbuffers!(i::Int, j::Int, vs::Vector{BckCandidate}, R::BckReach, L::BitSet, near::BitSet, after::Int, before::Int, bb::Int, asop::Bool)
        done = BckCandidate[]
        for first_ in (true, false), c in Base.sort(vs; by = c -> fn.ssa[c.var], rev = true)
            v = c.var
            (v in near) == first_ || continue
            any(d -> d.class == c.class && bck_related(R, d.var, v), done) && continue
            push!(done, c)
            r = bck_region(fn, v)
            ok = asop && fn.pgroup[r] == 0 && !(r in bad) && !islive(L, r)
            if isempty(c.paths)
                put!((i, j, r), v, ok, after, before, bb, HINT_BUFFER, Int[])
            elseif length(c.paths) == 1
                put!((i, j, r), v, ok, after, before, bb, HINT_BUFFER, c.paths[1])
            else
                for p in c.paths
                    put!((i, j, r), v, ok, after, before, bb, HINT_FIELD, p)
                end
            end
        end
    end
    # At the end of each block, before the assignments of phi nodes: the candidates that are dead, and what is live
    enddead = Vector{BitSet}(undef, nb)
    endreach = Vector{BckReach}(undef, nb)
    endusable = Vector{BitSet}(undef, nb)
    for (i, b) in enumerate(fn.blocks)
        isassigned(reach, i) || continue
        c = length(b.ops)
        while c > 0 && b.ops[c].idx > 0 && isa(ir.stmts[b.ops[c].idx][:stmt], PhiNode)
            c -= 1
        end
        R = bck_copy(reach[i])
        U = copy(b.usable)
        for j = 1:c
            bck_reach_op!(prog, R, fn, b.ops[j])
            bck_kill!(fn, b.ops[j], U)
            b.ops[j].dst > 0 && push!(U, b.ops[j].dst)
        end
        L = bck_live_out(fn, b)
        for j = length(b.ops):-1:c+1
            bck_op_uses!(L, b.ops[j])
        end
        endreach[i] = R
        endusable[i] = U
        D = enddead[i] = BitSet()
        for q = 1:length(cands)
            dead(R, U, L, cands[q].var) && push!(D, q)
        end
    end
    for (i, b) in enumerate(fn.blocks)
        i in canret || continue
        hasreach = isassigned(reach, i)
        n = length(b.ops)
        # liveness after each operation
        L = bck_live_out(fn, b)
        after = Vector{BitSet}(undef, n)
        for j = n:-1:1
            # what the handler uses could be needed at any time
            b.handler == 0 || union!(L, fn.blocks[b.handler].live)
            after[j] = copy(L)
            bck_op_uses!(L, b.ops[j])
        end
        # at the start of a block, if it was still needed for another way out of all predecessors
        if b.bb != 0 && !(i in ishandler)
            bbpreds = ir.cfg.blocks[b.bb].preds
            for r in keys(objects)
                islive(b.live, r) && continue
                ok = !isempty(bbpreds)
                for p in bbpreds
                    ok = ok && p != 0 && bck_live_at_end(fn, endof, p, r, islive)
                end
                ok && putobjects!(i, 0, r, b.usable, 0, b.bb)
            end
            if hasreach && !isempty(preds[i]) && !(1 in preds[i])
                deaths = BckCandidate[]
                for (q, c) in enumerate(cands)
                    (dead(reach[i], b.usable, b.live, c.var) && defined(fn.ssa[c.var], 0, b.bb)) || continue
                    # Where does the edge come from, and is it dead there?
                    before = 0; needed = 0
                    for e in preds[i]
                        p = bck_is_way(fn, e) && length(preds[e]) == 1 ? preds[e][1] : e
                        isassigned(enddead, p) && (q in enddead[p] ? (before += 1) : (needed += 1))
                    end
                    needed == 0 && continue
                    if before == 0
                        push!(deaths, c)
                        continue
                    end
                    # On some ways it is dead already. Release it on those that go nowhere else.
                    for e in preds[i]
                        (bck_is_way(fn, e) || !isassigned(enddead, e) || q in enddead[e] || e in ishandler) && continue
                        length(fn.blocks[e].succs) == 1 || continue
                        bb = 0
                        for p in bbpreds
                            p > 0 && bck_last_block(fn, endof[p]) == e && (bb = p)
                        end
                        bb == 0 && continue
                        at = last(ir.cfg.blocks[bb].stmts)
                        defined(fn.ssa[c.var], at, bb) || continue
                        c.var in b.usable || continue
                        if isa(ir.stmts[at][:stmt], GotoNode)
                            putbuffers!(e, 0, BckCandidate[c], reach[i], b.live, BitSet(), 0, at, 0, false)
                        elseif !isa(ir.stmts[at][:stmt], Union{GotoIfNot,EnterNode,ReturnNode,PhiNode,PhiCNode})
                            putbuffers!(e, 0, BckCandidate[c], reach[i], b.live, BitSet(), at, 0, 0, false)
                        end
                    end
                end
                near = BitSet()
                for e in preds[i]
                    union!(near, bck_live_out(fn, fn.blocks[bck_is_way(fn, e) && length(preds[e]) == 1 ? preds[e][1] : e]))
                end
                isempty(deaths) || putbuffers!(i, 0, deaths, reach[i], b.live, near, 0, 0, b.bb, true)
                # Variables that die on a conditional edge `frombb -> b.bb` (such as a loop exit where
                # the loop-carried value stays live on the backedge and does not dominate `b.bb`)
                placed_at_bb = BitSet(c.var for c in deaths)
                for e in preds[i]
                    p = bck_is_way(fn, e) && length(preds[e]) == 1 ? preds[e][1] : e
                    (isassigned(enddead, p) && fn.blocks[p].bb != 0 && fn.blocks[p].handler == 0 && !(p in ishandler)) || continue
                    frombb = fn.blocks[p].bb
                    frombb == b.bb && continue
                    term_idx = last(ir.cfg.blocks[frombb].stmts)
                    term = ir.stmts[term_idx][:stmt]
                    isa(term, GotoIfNot) && term.dest == b.bb && b.bb != frombb + 1 || continue
                    L_edge = copy(e == p ? b.live : fn.blocks[e].live)
                    for idx in ir.cfg.blocks[b.bb].stmts
                        s = ir.stmts[idx][:stmt]
                        isa(s, PhiNode) || (s === nothing && continue; break)
                        for k = 1:length(s.edges)
                            s.edges[k] == frombb && isassigned(s.values, k) || continue
                            val = s.values[k]
                            if isa(val, SSAValue)
                                for v_i = 1:length(fn.ssa)
                                    fn.ssa[v_i] == val.id && push!(L_edge, v_i)
                                end
                            end
                        end
                    end
                    edge_deaths = BckCandidate[]
                    for (q, c) in enumerate(cands)
                        (c.var in placed_at_bb || q in enddead[p]) && continue
                        defined(fn.ssa[c.var], term_idx, frombb) || continue
                        dead(endreach[p], endusable[p], L_edge, c.var) || continue
                        push!(edge_deaths, c)
                    end
                    isempty(edge_deaths) && continue
                    done_e = BckCandidate[]
                    for c in Base.sort(edge_deaths; by = c -> fn.ssa[c.var], rev = true)
                        any(d -> d.class == c.class && bck_related(endreach[p], d.var, c.var), done_e) && continue
                        push!(done_e, c)
                        if isempty(c.paths)
                            push!(placed, ((0, 0, 0), BckHint(0, c.var, 0, 0, b.bb, false, HINT_BUFFER, Int[], frombb)))
                        elseif length(c.paths) == 1
                            push!(placed, ((0, 0, 0), BckHint(0, c.var, 0, 0, b.bb, false, HINT_BUFFER, c.paths[1], frombb)))
                        else
                            for path in c.paths
                                push!(placed, ((0, 0, 0), BckHint(0, c.var, 0, 0, b.bb, false, HINT_FIELD, path, frombb)))
                            end
                        end
                    end
                end
            end
        end
        # In a handler, what was there before may be in the exception. It is released when the exception is gone, if the handler
        # is so simple that this is in the same block.
        pop = 0
        old = BitSet()
        if hasreach && i in ishandler && b.bb != 0
            for q in ir.cfg.blocks[b.bb].stmts
                isexpr(ir.stmts[q][:stmt], :pop_exception) && (pop = q)
            end
            for e in fn.blocks
                e.handler == i || continue
                union!(old, e.live)
                for op in e.ops, a in op.args; a > 0 && push!(old, a); end
            end
            popat = pop
            deaths = BckCandidate[c for c in cands if popat != 0 && c.var in old && dead(reach[i], b.usable, b.live, c.var) && defined(fn.ssa[c.var], popat, 0)]
            isempty(deaths) || putbuffers!(i, 0, deaths, reach[i], b.live, old, pop, 0, 0, false)
        end
        U = copy(b.usable)
        R = hasreach ? bck_copy(reach[i]) : BckReach(1)
        isdead = hasreach ? Bool[dead(R, U, b.live, c.var) for c in cands] : Bool[]
        near = copy(b.live)
        for (j, op) in enumerate(b.ops)
            hasreach && bck_reach_op!(prog, R, fn, op)
            bck_kill!(fn, op, U)
            if op.dst > 0
                push!(U, op.dst)
                push!(near, op.dst)
            end
            for a in op.args; a > 0 && push!(near, a); end
            for (q, c) in enumerate(cands)
                c.var == op.dst && hasreach && (isdead[q] = false)
            end
            op.idx == 0 && continue
            j < n && b.ops[j+1].idx == op.idx && continue
            stmt = ir.stmts[op.idx][:stmt]
            isa(stmt, Union{PhiNode,PhiCNode,UpsilonNode,EnterNode,GotoIfNot,ReturnNode,GotoNode}) && continue
            isexpr(stmt, :leave) && continue
            for r in keys(objects)
                islive(after[j], r) && continue
                mentions = false
                for q = j:-1:1
                    o = b.ops[q]
                    o.idx == op.idx || break
                    o.dst > 0 && bck_region(fn, o.dst) == r && (mentions = true)
                    for a in o.args
                        a > 0 && bck_region(fn, a) == r && (mentions = true)
                    end
                end
                mentions && putobjects!(i, j, r, U, op.idx, 0)
            end
            if hasreach
                deaths = BckCandidate[]
                for (q, c) in enumerate(cands)
                    d = dead(R, U, after[j], c.var) && defined(fn.ssa[c.var], op.idx, 0)
                    d && !isdead[q] && push!(deaths, c)
                    isdead[q] = d
                end
                if op.idx < pop
                    late = BckCandidate[c for c in deaths if c.var in old]
                    isempty(late) || putbuffers!(i, j, late, R, after[j], near, pop, 0, 0, false)
                    filter!(c -> !(c.var in old), deaths)
                end
                isempty(deaths) || putbuffers!(i, j, deaths, R, after[j], near, op.idx, 0, 0, true)
                near = copy(after[j])
            end
        end
    end
    # old buffers of arrays, dicts, sets, and IOBuffers that grow
    shares = IdDict{Int,Bool}()
    for (i, b) in enumerate(fn.blocks)
        i in canret || continue
        for (j, op) in enumerate(b.ops)
            op.kind === OP_CALL && op.idx > 0 || continue
            j > 1 && b.ops[j-1].idx == op.idx && b.ops[j-1].kind === OP_CALL && continue
            (length(b.succs) > 0 && any(s -> !isempty(fn.blocks[s].ops) && fn.blocks[s].bb == 0 && fn.blocks[s].ops[1].idx == op.idx, b.succs)) && continue
            callee = op.fn::BckFn
            callee.tainted && continue
            for g = 1:length(op.args)
                v = op.args[g]
                callee.group[g] == g && v > 0 && bck_isssa(fn, v) || continue
                t = bck_vartype(fn, v)
                isvec = bck_has_buffer(t) && t <: Vector && !bck_holds_buffer(t)
                isdict = !isvec && isa(t, DataType) && isconcretetype(t) && (t <: Base.Dict || t <: Base.Set) && bck_is_safe_grown_container(t)
                (isvec || isdict) || continue
                isvec && Base.count(x -> x == g, callee.group) != 1 && continue
                r = bck_region(fn, v)
                (fn.pgroup[r] != 0 || r in bad) && continue
                bck_may_grow(callee, g, isvec ? BCK_GROWS : BCK_DICT_GROWS) || continue
                isvec && callee.ret == g && op.dst > 0 && !(callee.mi === nothing) && continue
                get!(() -> bck_may_share(fn, r), shares, r) && continue
                hkind = isdict ? HINT_DICT_GROWN : HINT_GROWN
                push!(placed, ((0, 0, 0), BckHint(0, v, op.idx, 0, 0, false, hkind, Int[])))
            end
        end
    end
    isempty(placed) && return
    ids = Base.Dict{Tuple{Int,Int,Int},Int}()
    ks = Base.sort!(Tuple{Int,Int,Int}[k for k in keys(inserts)]; rev = true)
    for (id, key) in enumerate(ks)
        ids[key] = id
        (i, j, _) = key
        idx = j == 0 ? 0 : fn.blocks[i].ops[j].idx
        insert!(fn.blocks[i].ops, j + 1, BckOp(OP_RELEASE, idx, 0, inserts[key], nothing, id, 0, false))
    end
    id = length(ids)
    for (key, h) in placed
        push!(fn.hints, BckHint(haskey(ids, key) ? ids[key] : (id += 1), h.var, h.after, h.before, h.bb, h.fin, h.kind, h.path, h.frombb))
    end
    # The ordinary rules decide whether the program with these operations is right. If not, then it gets none for buffers: another value of
    # a loop may have been released already. Those hints are only checked in the optimized code, like all others that are not in
    # the abstract program. If it is still wrong, then finalizers are not run early either.
    for buffers in (false, true)
        bck_check!(prog, fn)
        isempty(fn.violations) && return
        if BCK_DEBUG[]
            why = bck_str("borrowck: hints in ", bck_fn_name(fn), " are wrong: ", fn.violations[1].msg)
            buffers ? error(why) : Core.println(why)
        end
        empty!(fn.violations)
        finids = Int[h.id for h in fn.hints if h.fin]
        for b in fn.blocks
            filter!(op -> !(op.kind === OP_RELEASE && op.a != 0 && (buffers || !contains_is(finids, op.a))), b.ops)
        end
        buffers && filter!(h -> !h.fin, fn.hints)
        bck_flow!(fn)
    end
    return
end
const BCK_DEBUG = RefValue{Bool}(false)
const BCK_HINTS = RefValue{Bool}(true) # to measure what hints do: without them, methods are only checked

function bck_live_at_end(fn::BckFn, endof::Vector{Int}, bb::Int, r::Int, islive)
    i = endof[bb]
    i == 0 && return false
    return islive(bck_live_out_normal(fn, fn.blocks[bck_last_block(fn, i)]), r)
end
# The last block of a basic block is the one whose successors lead out of it
function bck_last_block(fn::BckFn, i::Int)
    seen = BitSet((i,))
    while true
        b = fn.blocks[i]
        nxt = 0
        # inside of the basic block, all ways join again
        for s in b.succs
            fn.blocks[s].bb == 0 && !bck_is_way(fn, s) && (nxt = s)
        end
        (nxt == 0 || nxt in seen) && return i
        push!(seen, nxt)
        i = nxt
    end
end
# A block that only holds the assignments of phi nodes, on the way to another basic block
bck_is_way(fn::BckFn, i::Int) = (b = fn.blocks[i]; b.bb == 0 && length(b.succs) == 1 && fn.blocks[b.succs[1]].bb != 0 &&
    all(op -> op.kind === OP_COPY || op.kind === OP_ALLOC, b.ops))
function bck_live_out_normal(fn::BckFn, b::BckBlock)
    L = BitSet()
    for s in b.succs
        union!(L, fn.blocks[s].live)
    end
    return L
end

#############################
# The calls                 #
#############################

function bck_insert!(ir::IRCode, h::BckHint, @nospecialize(stmt), @nospecialize(t), before::Bool=false)
    at = h.after
    attach_after = !before
    if h.before != 0
        at = h.before
        attach_after = false
    elseif at == 0
        range = ir.cfg.blocks[h.bb].stmts
        at = first(range)
        while at < last(range) && (isa(ir.stmts[at][:stmt], Union{PhiNode,PhiCNode}) || ir.stmts[at][:stmt] === nothing)
            at += 1
        end
        # a block may consist of phi nodes only
        attach_after = isa(ir.stmts[at][:stmt], Union{PhiNode,PhiCNode})
    end
    return insert_node!(ir, SSAValue(at), NewInstruction(stmt, t, NoCallInfo(), ir.stmts[at][:line], IR_FLAG_NOTHROW | IR_FLAG_EFFECT_FREE), attach_after)
end

# Split CFG edge `frombb -> tobb` by appending a trampoline block with `GotoNode(tobb)` and return its statement index.
function bck_split_edge!(ir::IRCode, frombb::Int, tobb::Int)
    term_idx = last(ir.cfg.blocks[frombb].stmts)
    term = ir.stmts[term_idx][:stmt]
    if isa(term, GotoIfNot)
        term.dest == tobb && tobb != frombb + 1 || return 0
    elseif isa(term, GotoNode)
        term.label == tobb || return 0
    else
        return 0
    end
    isa(ir.stmts[last(ir.cfg.blocks[end].stmts)][:stmt], Union{ReturnNode, GotoNode}) || return 0
    newbb = length(ir.cfg.blocks) + 1
    inst = Instruction(ir.stmts)
    pos = inst.idx
    inst[:stmt] = GotoNode(tobb)
    inst[:type] = Any
    inst[:line] = ir.stmts[term_idx][:line]
    inst[:flag] = IR_FLAG_NULL
    length(ir.cfg.index) < length(ir.cfg.blocks) && push!(ir.cfg.index, pos)
    push!(ir.cfg.blocks, BasicBlock(StmtRange(pos, pos), Int[frombb], Int[tobb]))
    if isa(term, GotoIfNot)
        ir.stmts[term_idx][:stmt] = GotoIfNot(term.cond, newbb)
    else
        ir.stmts[term_idx][:stmt] = GotoNode(newbb)
    end
    succs = ir.cfg.blocks[frombb].succs
    for k = 1:length(succs)
        succs[k] == tobb && (succs[k] = newbb)
    end
    preds = ir.cfg.blocks[tobb].preds
    for k = 1:length(preds)
        preds[k] == frombb && (preds[k] = newbb)
    end
    for idx in ir.cfg.blocks[tobb].stmts
        s = ir.stmts[idx][:stmt]
        isa(s, PhiNode) || (s === nothing && continue; break)
        for k = 1:length(s.edges)
            s.edges[k] == frombb && (s.edges[k] = Int32(newbb))
        end
    end
    return pos
end

# Was the region of `v` passed to a shrinking operation (`empty!`, `pop!`, `resize!`, etc.)?
# If so, `length(a) * elsz` may understate the backing `Memory` capacity, so check `sizeof(m)` instead.
function bck_region_shrunk(fn::BckFn, v::Int)
    r = bck_region(fn, v)
    r == 0 && return false
    for b in fn.blocks, op in b.ops
        op.kind === OP_CALL || continue
        f = singleton_type((op.fn::BckFn).argtypes[1])
        contains_is(BCK_SHRINK, f) || continue
        for a in op.args
            a > 0 && bck_region(fn, a) == r && return true
        end
    end
    return false
end

# The buffer of the array `x`
function bck_insert_memory!(ir::IRCode, h::BckHint, @nospecialize(x), @nospecialize(t), before::Bool)
    bck_is_memory(t) && return x, t
    RT = fieldtype(t, :ref)
    MT = fieldtype(RT, :mem)
    ref = bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), x, QuoteNode(:ref)), RT, before)
    return bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), ref, QuoteNode(:mem)), MT, before), MT
end

# Put the hints into the code. They are calls that no pass sees through; those for buffers are inlined here.
function bck_insert_hints!(prog::BckProgram, fn::BckFn, ir::IRCode, sv::OptimizationState)
    interp = prog.interp
    # Split any conditional edges that carry edge-placed hints (e.g. loop-exit deaths)
    edge_pos = Base.Dict{Tuple{Int,Int},Int}()
    for h in fn.hints
        h.frombb == 0 && continue
        ekey = (h.frombb, h.bb)
        haskey(edge_pos, ekey) || (edge_pos[ekey] = bck_split_edge!(ir, h.frombb, h.bb))
    end
    todo_ = Tuple{BckHint,Any,Any}[] # hint, object, its type
    for h in fn.hints
        if h.frombb != 0
            pos = get(edge_pos, (h.frombb, h.bb), 0)
            pos == 0 && continue
            h = BckHint(h.id, h.var, 0, pos, 0, h.fin, h.kind, h.path, 0)
        end
        s = fn.ssa[h.var]
        x = SSAValue(s)
        t = widenconst(ir.stmts[s][:type])
        for i in h.path
            t = fieldtype(t, i)
            x = bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), x, i), t)
        end
        push!(todo_, (h, x, t))
    end
    # after all fields are read
    for (h, x, t) in todo_
        name = h.fin ? :_finalize_hint : h.kind === HINT_GROWN ? :_growth_hint : h.kind === HINT_DICT_GROWN ? :_dict_growth_hint : h.kind === HINT_FIELD ? :_release_large_hint : :_release_hint
        f = getglobal(Base, name)
        args = Any[h.id, x]
        types = Any[Int, t]
        if h.kind === HINT_GROWN
            m, mt = bck_insert_memory!(ir, h, x, t, true)
            args = Any[h.id, m, x]
            types = Any[Int, mt, t]
        elseif h.kind === HINT_DICT_GROWN
            dt = t <: Base.Set ? fieldtype(t, :dict) : t
            dx = t <: Base.Set ? bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), x, QuoteNode(:dict)), dt, true) : x
            ST, KT, VT = fieldtype(dt, :slots), fieldtype(dt, :keys), fieldtype(dt, :vals)
            sl = bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), dx, QuoteNode(:slots)), ST, true)
            ks = bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), dx, QuoteNode(:keys)), KT, true)
            vs = bck_insert!(ir, h, Expr(:call, GlobalRef(Core, :getfield), dx, QuoteNode(:vals)), VT, true)
            args = Any[h.id, sl, ks, vs, dx]
            types = Any[Int, ST, KT, VT, dt]
        elseif !h.fin && bck_is_array(t) && isconcretetype(t) && t.parameters[2] in (1, 2) && !bck_region_shrunk(fn, h.var)
            mt = bck_memory_type(t)
            push!(args, Int(Base.datatype_layoutsize(mt)) + (Base.isbitsunion(t.parameters[1]) ? 1 : 0))
            push!(types, Int)
        end
        r = findall(Tuple{typeof(f),types...}, method_table(interp); limit=1)
        (r === nothing || length(r) != 1 || !bck_is_base(r[1].method) || bck_is_rebound(prog, r[1].method)) && continue
        stmt = Expr(:invoke, specialize_method(r[1]), GlobalRef(Base, name), args...)
        n = bck_insert!(ir, h, stmt, Nothing)
        ir[n][:flag] = IR_FLAG_NOTHROW
    end
    ir = compact!(ir)
    todo = Pair{Int,Any}[]
    helpers = IdDict{Any,Any}()
    for idx = 1:length(ir.stmts)
        stmt = ir.stmts[idx][:stmt]
        if bck_invokes(stmt, :_release_hint) || bck_invokes(stmt, :_release_large_hint) || bck_invokes(stmt, :_growth_hint) || bck_invokes(stmt, :_dict_growth_hint)
            mi = stmt.args[1]::MethodInstance
            hir = get(helpers, mi, nothing)
            if hir === nothing
                # by the interpreter of the compiler: `interp` evaluates nothing, so the code would not be simplified
                hir, _ = typeinf_ircode(NativeInterpreter(get_inference_world(interp)), mi, nothing)
                helpers[mi] = hir
            end
            hir, spec_info, di = retrieve_ir_for_inlining(mi, hir::IRCode, true)
            push!(todo, idx => InliningTodo(mi, hir, spec_info, di, Effects()))
        elseif bck_invokes(stmt, :_finalize_hint)
            mi = stmt.args[1]::MethodInstance
            edge = compileable_specialization(mi, Effects(), InliningEdgeTracker(sv.inlining), NoCallInfo(), sv.inlining)
            edge isa InvokeCase && (stmt.args[1] = edge.invoke)
        end
    end
    isempty(todo) || (ir = batch_inline!(ir, todo, false, sv.inlining.interp))
    return ir
end

#############################
# The check                 #
#############################

function bck_invokes(@nospecialize(stmt), name::Symbol)
    isexpr(stmt, :invoke) || return false
    mi = stmt.args[1]
    isa(mi, CodeInstance) && (mi = get_ci_mi(mi))
    isa(mi, MethodInstance) || return false
    m = mi.def
    return isa(m, Method) && m.name === name && m.module === Base && bck_is_base(m)
end
# The name of a C function, if it is one of the runtime or what is linked with it. A function of a library that is named has no name here.
function bck_foreign_name(@nospecialize stmt)
    isexpr(stmt, :foreigncall) || return Symbol("")
    n = stmt.args[1]
    isexpr(n, :tuple, 1) && (n = n.args[1])
    isa(n, QuoteNode) && (n = n.value)
    isa(n, Tuple{Any}) && (n = n[1])
    return isa(n, Symbol) ? n : Symbol("")
end
bck_is_finhint(@nospecialize stmt) = bck_invokes(stmt, :_finalize_hint) && length((stmt::Expr).args) == 4
# Of a block from `malloc`, or of the cell of an array with its data in it
bck_is_release(@nospecialize stmt) = bck_foreign_name(stmt) === :jl_gc_release_memory || bck_is_cell_free(stmt)
bck_is_cell_free(@nospecialize stmt) = bck_foreign_name(stmt) === :jl_gc_free_inline_memory
# for the old buffer of the array in the last operand
bck_is_growth(@nospecialize stmt) = bck_is_release(stmt) && length((stmt::Expr).args) == 9

# Functions of the C library and the runtime that do not keep a reference to one of their operands in another
const BCK_FOREIGN = Symbol[:memmove, :memcpy, :memset, :memcmp, :memchr, :jl_genericmemory_copy_slice, :jl_alloc_genericmemory,
    :jl_value_ptr, :jl_object_id, :jl_type_hash, :strlen]
# Those whose result is something new, if the elements hold no references
const BCK_FOREIGN_NEW = Symbol[:jl_genericmemory_copy_slice, :jl_alloc_genericmemory, :jl_alloc_string]

# Methods of Base that always allocate the array that they return. The table has signatures for calls as they are written,
# which are not found anymore when a wrapper was inlined, or when the method has a variable number of arguments.
const BCK_FRESH = Symbol[:collect, :_collect, :copy, :similar, :vcat, :hcat, :_typed_vcat, :_typed_hcat, :filter, :findall,
    :sort, :sortperm, :cumsum, :cumprod, :zeros, :ones, :fill, :trues, :falses, :permutedims, :reverse, :unique, :diff, :kron,
    :union, :intersect, :setdiff, :symdiff]
# Methods of Base that return their first array
const BCK_FIRST = Symbol[:_cumsum!, :cumsum!, :cumprod!, :accumulate!, :_accumulate!, :_accumulate1!, :accumulate_pairwise!,
    :fill!, :copyto!, :append!, :prepend!, :resize!, :sizehint!, :deleteat!, :splice!, :sort!, :sortperm!, :partialsort!, :partialsortperm!,
    :reverse!, :push!, :pushfirst!, :empty!, :filter!, :unique!, :replace!, :map!, :permutedims!, :union!, :intersect!, :setdiff!, :symdiff!]

# The values that the result of a method of Base can share something with, or `nothing` if that is not known. The result is
# an array of plain data, and all arrays that go in are ones of Base, so nothing that a user wrote makes the result.
function bck_base_result(mi::MethodInstance, @nospecialize(rt), args::Vector{Any}, ir::IRCode)
    m = mi.def
    isa(m, Method) && bck_is_base(m) && bck_is_array(rt) && !bck_can_refer(rt) || return nothing
    fresh = contains_is(BCK_FRESH, m.name)
    fresh || contains_is(BCK_FIRST, m.name) || return nothing
    singleton_type((unwrap_unionall(mi.specTypes)::DataType).parameters[1]) === (isdefined(Base, m.name) ? getglobal(Base, m.name) : missing) || return nothing
    first = nothing
    for x in args
        t = widenconst(argextype(x, ir))
        hasintersect(t, AbstractArray) || continue
        isconcretetype(t) && (bck_is_array(t) || bck_is_base(t.name.module)) || return nothing
        m.name === :permutedims && t <: AbstractVector && return nothing # reshapes it
        first === nothing && bck_is_array(t) && (first = x)
    end
    return fresh ? Any[] : first === nothing ? nothing : Any[first]
end

# What is known about the function of an `:invoke`: a method that was checked, or an entry of the table
function bck_known_callee(prog, @nospecialize(mi), @nospecialize(rt))
    prog === nothing && return nothing
    prog = prog::BckProgram
    isa(mi, CodeInstance) && (mi = get_ci_mi(mi))
    isa(mi, MethodInstance) && isa(mi.def, Method) || return nothing
    byrole = bck_byrole(prog, mi)
    fn = byrole === nothing ? nothing : get(byrole::IdDict{Any,Any}, :call, nothing)
    if fn !== nothing
        fn = fn::BckFn
        return fn.tainted || fn.isva || !(fn.done) || length(fn.params) != length(fn.argtypes) ? nothing : fn
    end
    t = mi.specTypes
    isa(t, DataType) && !mi.def.isva || return nothing
    types = Any[t.parameters...]
    f = isempty(types) ? nothing : singleton_type(types[1])
    (f === nothing || isa(f, Builtin)) && return nothing
    for x in types
        isa(x, Type) && !isvarargtype(x) || return nothing
    end
    e = bck_table_entry(prog, f, types)
    (!isa(e, BckTrusted) || e.model !== nothing) && return nothing
    # `invoke` can select another method than the one that the entry is about
    r = findall(t, method_table(prog.interp); limit=1)
    r !== nothing && length(r) == 1 && r[1].method === mi.def || return nothing
    return bck_table_fn!(prog, e, types, rt, nothing, 0)
end

# Could a value of this type lead to a buffer, or be an address in one? A `String` can have its data in the block of a `Memory`.
function bck_leads_to_buffer(@nospecialize(t), depth::Int=0)
    depth > 6 && return true
    isa(t, TypeVar) && return true
    t = widenconst(t)
    t === Bottom && return false
    t <: Union{Symbol,Type,Module,Builtin} && return false
    isa(t, Union) && return bck_leads_to_buffer(t.a, depth + 1) || bck_leads_to_buffer(t.b, depth + 1)
    isa(t, DataType) && isconcretetype(t) || return true
    (t <: Ptr || t.name === Core.LLVMPtr.body.body.name) && return true
    (issingletontype(t) || isprimitivetype(t)) && return false
    ismutabletype(t) && return true
    for i = 1:fieldcount(t)
        bck_leads_to_buffer(fieldtype(t, i), depth + 1) && return true
    end
    return false
end

# A constant that nobody can change, or whose changes do not matter: the empty `Memory` is never freed
bck_harmless(@nospecialize val) = isa(val, String) || isa(val, Memory) && Core.sizeof(val) == 0 && length(val) == 0 ||
    isa(val, Ptr) && val === typeof(val)(0) || bck_plain_value(val)
function bck_plain_value(@nospecialize(val), depth::Int=0)
    t = Core.Typeof(val)
    bck_leads_to_buffer(t) || return true
    (isa(val, Ptr) || depth > 8 || ismutabletype(t)) && return isa(val, String)
    for i = 1:fieldcount(t)
        isdefined(val, i) && !bck_plain_value(getfield(val, i), depth + 1) && return false
    end
    return true
end
# An operand that is neither an SSA value nor an argument: may others reach what it leads to?
function bck_outside(@nospecialize(x), ir::IRCode)
    isa(x, QuoteNode) && return !bck_harmless(x.value)
    if isa(x, GlobalRef) || isa(x, Core.BindingPartition)
        t = argextype(x, ir)
        isa(t, Const) && return !bck_harmless(t.val)
        return bck_leads_to_buffer(t)
    end
    isa(x, Expr) && return x.head !== :static_parameter && x.head !== :boundscheck
    return !bck_harmless(x)
end

"""
    bck_validate_hints(ir, prog=nothing, cells=false) -> (hint, why)

Check the hints in optimized code, without any knowledge of how they got there: after a hint, nothing may be used that
could be, or point into, what was cleared. Returns the position of a hint that is not justified and the reason, or
`(0, "")` if all of them are fine.

This follows references forward through the code, with `BckReach`. An address that was computed is followed like a
reference, and what is loaded as plain data is not. Of the callees, it uses the signatures that were checked, if `prog` is given.
Any other function may link all of its operands, except that functions of Base do not make two arrays that exist share a buffer.

With `cells`, it is only about hints that free the cell of a small array. This is stricter, because the next allocation may use the
cell for another object: nothing may read the header of the `Memory` or compare its address after that, or clear it again. Numbers
that were computed from the header are followed too, because LLVM may load them later.
"""
function bck_validate_hints(ir::IRCode, prog=nothing, cells::Bool=false)
    # The text of a statement takes long, and mostly nobody reads it
    because(why::String, @nospecialize(xs...)) = BCK_REASONS[] === nothing && !BCK_DEBUG[] ? why : bck_str(why, xs...)
    n = length(ir.stmts)
    na = length(ir.argtypes)
    isaddr(@nospecialize t) = (t = widenconst(t); t !== Bottom && (bck_kind(t) === BCK_TRACKED || bck_holds_ptr(t)))
    for i = 1:n
        bck_is_known_statement(ir.stmts[i][:stmt]) || return bck_any_hint(ir, cells), because(BCK_WHY_STATEMENT, ": ", ir.stmts[i][:stmt])
    end
    var = falses(n + na)
    for i = 1:na
        var[n+i] = isaddr(ir.argtypes[i])
    end
    for i = 1:n
        stmt = ir.stmts[i][:stmt]
        stmt === nothing && continue
        var[i] = isaddr(ir.stmts[i][:type]) || isexpr(stmt, :gc_preserve_begin)
    end
    isvar(@nospecialize x) = isa(x, SSAValue) ? var[x.id] : isa(x, Argument) ? var[n+x.n] : false
    callee(stmt::Expr) = singleton_type(argextype(stmt.args[1], ir))
    # addresses as integers: only the result of an intrinsic
    changed = true
    while changed
        changed = false
        for i = 1:n
            var[i] && continue
            stmt = ir.stmts[i][:stmt]
            if cells && isexpr(stmt, :call)
                f = callee(stmt)
                if (f === Core.sizeof || f === Core.getfield) && length(stmt.args) >= 2 && bck_is_memory(widenconst(argextype(stmt.args[2], ir))) ||
                        (f === Core.ifelse || f === (===) || isa(f, IntrinsicFunction) && f !== Intrinsics.pointerref && f !== Intrinsics.atomic_pointerref) &&
                        any(isvar, stmt.args)
                    var[i] = changed = true
                    continue
                end
            end
            follows = isa(stmt, Union{PhiNode,PiNode,PhiCNode,UpsilonNode}) ||
                (isexpr(stmt, :call) && (f = callee(stmt); isa(f, IntrinsicFunction) || f === Core.ifelse) &&
                 !(widenconst(ir.stmts[i][:type]) === Bool) && f !== Intrinsics.pointerref && f !== Intrinsics.atomic_pointerref)
            follows || continue
            for u in userefs(stmt)
                isvar(u[]) && (var[i] = true; changed = true; break)
            end
        end
    end
    # numbers for the variables
    num = zeros_int(n + na)
    stmts = Int[] # and back
    for i = 1:n+na
        var[i] && (push!(stmts, i); num[i] = length(stmts))
    end
    # A `PhiCNode` has a second variable, for the slot that its upsilon nodes write to. Its value is what is in the slot when the
    # handler is entered. If the handler is also a loop, an upsilon node may read this value after another has written to the slot.
    slotnum = IdDict{Int,Int}()
    slots = IdDict{Int,Vector{Int}}() # for each upsilon node
    phics = Int[]
    for i = 1:n
        stmt = ir.stmts[i][:stmt]
        isa(stmt, PhiCNode) && num[i] != 0 || continue
        push!(phics, i)
        push!(stmts, n + na + length(phics))
        slotnum[i] = length(stmts)
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && isa(stmt.values[k], SSAValue) && push!(get!(Vector{Int}, slots, (stmt.values[k]::SSAValue).id), length(stmts))
        end
    end
    # The statement of a variable, or `n` and the number of the argument
    where_(v::Int) = (i = stmts[v]; i > n + na ? phics[i-n-na] : i)
    nv = length(stmts)
    # In each block, the relation is only about the variables that occur in it. They have local numbers: `loc` maps a number
    # to the local one and `glob` maps back. After them come what a finalizer may use later, and what is outside of the method.
    loc = zeros_int(nv)
    glob = Int[]
    gid(@nospecialize x) = isa(x, SSAValue) ? num[x.id] : isa(x, Argument) ? num[n+x.n] : 0
    id(@nospecialize x) = (g = gid(x); g == 0 ? 0 : loc[g])
    # Operands that are not variables, but lead to something that others can reach: globals and literals
    outside(@nospecialize x) = !(isa(x, SSAValue) || isa(x, Argument)) && bck_outside(x, ir)
    typeof_(v::Int) = v > length(glob) ? Any : (i = where_(glob[v]); widenconst(i > n ? ir.argtypes[i-n] : ir.stmts[i][:type]))
    nb = length(ir.cfg.blocks)
    # Values that may be the same array, because one is a copy of the other: `names` leads from each to one of them
    names = Int[i for i = 1:n+na]
    samearray(i::Int) = (while i != 0 && names[i] != i; names[i] = names[names[i]]; i = names[i]; end; i)
    index(@nospecialize x) = isa(x, SSAValue) ? x.id : isa(x, Argument) ? n + x.n : 0
    for i = 1:n
        stmt = ir.stmts[i][:stmt]
        if isa(stmt, Union{PhiNode,PiNode,PhiCNode,UpsilonNode})
            for u in userefs(stmt)
                k = index(u[])
                k == 0 || (names[samearray(k)] = samearray(i))
            end
        elseif isexpr(stmt, :call) && callee(stmt) === Core.getfield && length(stmt.args) >= 3 &&
                widenconst(argextype(stmt.args[2], ir)) <: Base.Set &&
                singleton_type(argextype(stmt.args[3], ir)) === :dict
            k = index(stmt.args[2])
            k == 0 || (names[samearray(k)] = samearray(i))
        elseif isexpr(stmt, :new) && length(stmt.args) >= 2 &&
                widenconst(ir.stmts[i][:type]) <: Base.Set
            k = index(stmt.args[2])
            k == 0 || (names[samearray(k)] = samearray(i))
        end
    end
    grown(stmt::Expr) = index(stmt.args[9])
    mt(stmt::Expr) = widenconst(argextype(stmt.args[6], ir))
    firsthint = 0
    for i = n:-1:1
        s = ir.stmts[i][:stmt]
        (cells ? bck_is_cell_free(s) : bck_is_release(s) || bck_is_finhint(s)) && (firsthint = i)
    end
    firsthint == 0 && return 0, ""
    handlers = compute_trycatch(ir)
    catchof(i::Int) = begin
        h = handlers === nothing ? nothing : gethandler(handlers, i)
        h === nothing ? 0 : (ir.stmts[h.enter_idx][:stmt]::EnterNode).catch_dest
    end
    # Is there an exception on the stack, so that something may take it from there?
    incatch(i::Int) = handlers !== nothing && handlers.handler_at[i][2] != 0
    livein = bck_live_variables(ir, gid, catchof, slots, slotnum)
    sum(L -> length(L) * length(L), livein; init=0) > BCK_MAX_PAIRS && return firsthint, BCK_WHY_SIZE
    # access to the header of an array, which is still there
    function header(@nospecialize stmt)
        isa(stmt, Union{PhiNode,PiNode,PhiCNode,UpsilonNode}) && return true
        # The header of an `Array` is an object of its own. Taking a `MemoryRef` apart reads nothing.
        cells && return isexpr(stmt, :call) && callee(stmt) === Core.getfield && length(stmt.args) >= 3 &&
            (t = widenconst(argextype(stmt.args[2], ir)); bck_is_array(t) || bck_is_memoryref(t))
        bck_is_release(stmt) && return true
        bck_is_finhint(stmt) && return true
        isexpr(stmt, :call) || return false
        f = callee(stmt)
        f === Core.sizeof && return bck_is_memory(widenconst(argextype(stmt.args[2], ir)))
        f === (===) && return true # compares the objects, or addresses
        # arithmetic with an address does not read what is there, and the result is still followed
        isa(f, IntrinsicFunction) && contains_is(BCK_ARITHMETIC, f) && return true
        f === Core.getfield && length(stmt.args) >= 3 || return false
        t = widenconst(argextype(stmt.args[2], ir))
        return bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t)
    end
    # Does it load a field? After a buffer was released, objects that refer to it can still be read. What is loaded is followed.
    loads(@nospecialize stmt) = isexpr(stmt, :call) && callee(stmt) === Core.getfield && length(stmt.args) >= 3
    known = IdDict{Int,Any}()
    seen = zeros_int(nv) # for messages: the statement whose exception may refer to the variable, negative if a callee caught it
    # Others can reach what `args` lead to, through an exception that comes from statement `i`, or was caught there
    function save!(R::BckReach, args::Vector{Int}, i::Int)
        for v in args
            v <= length(glob) && !bck_related(R, v, R.n) && (seen[glob[v]] = i)
        end
        bck_join!(R, Int[R.n], args)
        return
    end
    # What is known about the function that is called: a `BckFn` with a signature, or else whether it is a function of Base that calls
    # no methods of others (`true` or `false`), and then whether it may have a handler, see `bck_catches`.
    function called(i::Int, stmt::Expr)
        return get!(known, i) do
            fn = bck_known_callee(prog, stmt.args[1], widenconst(ir.stmts[i][:type]))
            fn === nothing || length(stmt.args) - 1 == length((fn::BckFn).params) && return fn
            mi = stmt.args[1]
            isa(mi, CodeInstance) && (mi = get_ci_mi(mi))
            closed = isa(mi, MethodInstance) && isa(mi.def, Method) && bck_is_base(mi.def) &&
                (prog === nothing || bck_not_closed(prog::BckProgram, mi.specTypes, true) === nothing)
            closed || return nothing
            (prog === nothing || !any(isvar, stmt.args) && !var[i]) && return false
            return bck_catches(prog::BckProgram, mi.specTypes, GIVEN_KNOWN)
        end
    end
    # What a statement does to the relation
    function transfer!(R::BckReach, i::Int, @nospecialize(stmt))
        isa(stmt, Union{PhiNode,Nothing,GotoNode,GotoIfNot,ReturnNode}) && return
        d = id(SSAValue(i))
        ext = R.n
        if isa(stmt, EnterNode)
            # `Core.current_scope` finds the scope
            scope = isdefined(stmt, :scope) ? id(stmt.scope) : 0
            scope == 0 || bck_join!(R, Int[ext], Int[scope])
            return
        end
        kept = R.n - 1
        caught_ = incatch(i)
        args = Int[]
        for u in userefs(stmt)
            x = u[]
            v = id(x)
            v == 0 || push!(args, v)
        end
        if isa(stmt, Expr) # what is called does not count
            for k = (stmt.head === :foreigncall ? 6 : stmt.head === :call || stmt.head === :invoke || stmt.head === :new ? 2 : 1):length(stmt.args)
                k > 3 && stmt.head === :call && callee(stmt) === Core.finalizer && break # the code of the finalizer
                outside(stmt.args[k]) && (push!(args, ext); break)
            end
        elseif isa(stmt, PiNode) ? outside(stmt.val) : !isa(stmt, Union{SSAValue,Argument}) && outside(stmt) # a global or literal
            push!(args, ext)
        end
        result = args
        if isexpr(stmt, :call)
            f = callee(stmt)
            a(k::Int) = k > length(stmt.args) ? Int[] : outside(stmt.args[k]) ? Int[ext] : (v = id(stmt.args[k])) != 0 ? Int[v] : Int[]
            if f === Core.setfield! || f === Core.swapfield! || f === Core.setfieldonce! || f === memoryrefset! || f === Core.memoryrefswap! || f === Core.memoryrefsetonce!
                bck_join!(R, a(2), a(f === Core.setfield! || f === Core.swapfield! || f === Core.setfieldonce! ? 4 : 3))
            elseif f === Core.replacefield!
                bck_join!(R, a(2), a(4))
                bck_join!(R, a(2), a(5))
            elseif f === Core.memoryrefreplace!
                bck_join!(R, a(2), a(3))
                bck_join!(R, a(2), a(4))
            elseif f === Intrinsics.pointerset || f === Intrinsics.atomic_pointerset || f === Intrinsics.atomic_pointerswap
                bck_join!(R, a(2), a(3))
            elseif f === getglobal || f === Core.getglobal_partition
                result = Int[ext]
            elseif bck_writes_global(f)
                bck_join!(R, Int[ext], args)
                result = Int[ext]
            elseif f === Core.finalizer
                length(stmt.args) >= 3 && !bck_finalizer_reaches(argextype(stmt.args[2], ir)) &&
                    !bck_finalizer_reaches(argextype(stmt.args[3], ir)) || bck_join!(R, Int[kept], args)
            elseif isa(f, IntrinsicFunction) ? contains_is(BCK_ARITHMETIC, f) || f === Intrinsics.pointerref :
                    f === Core.getfield || f === memoryrefget || f === memoryrefnew || f === Core.memoryrefunset! || f === typeassert || f === Core.ifelse ||
                    f === Core.tuple || f === compilerbarrier || f === Core.sizeof || f === memoryrefoffset || f === isdefined ||
                    f === memoryref_isassigned || f === (===) || f === isa || f === typeof || f === donotdelete || f === throw ||
                    f === nfields || f === Core.memorynew || f === unsafe_memoryrefload || f === Core.svec || f === Core._svec_len ||
                    f === Core._svec_ref || f === fieldtype || f === apply_type || f === (<:) || f === Core.throw_methoderror
                # an address that comes from nowhere, or was stored where others can change it
                t = widenconst(ir.stmts[i][:type])
                isa(f, IntrinsicFunction) && t !== Bottom && t <: Ptr && isempty(args) && (result = Int[ext])
                f === Intrinsics.pointerref && isaddr(t) && (result = Int[args..., ext])
            else # it may do anything
                push!(args, ext)
                bck_join!(R, args, args)
                result = args
            end
        elseif isexpr(stmt, :invoke) && !bck_is_finhint(stmt)
            # If it does not return, then this only matters for a handler
            ir.stmts[i][:type] === Bottom && catchof(i) == 0 && return
            fn = called(i, stmt)
            if isa(fn, BckFn)
                result = fn.ret == RET_NEW && fn.created ? Int[] : Int[ext]
                for g = 1:length(fn.group)
                    fn.group[g] == g || continue
                    S = Int[]
                    for q = 1:length(fn.group)
                        fn.group[q] == g && (v = id(stmt.args[q+1])) != 0 && push!(S, v)
                    end
                    isempty(S) && continue
                    fn.mode[g] === M_MOVE && bck_join!(R, Int[ext], S)
                    fn.mode[g] === M_BORROW || bck_never_links(fn) && !any(v -> bck_can_refer(typeof_(v)), S) || bck_join!(R, S, S)
                    fn.ret == g && (result = S)
                end
                if fn.keeps
                    bck_join!(R, Int[kept], args)
                    result = Int[result..., kept]
                end
                if caught_ && bck_runs_unknown(fn)
                    # it could take the exception from the stack
                    any(v -> bck_can_refer(typeof_(v)), args) && bck_join!(R, Int[ext], args)
                    result = Int[result..., ext]
                end
                # exceptions that it caught itself
                caught = bck_caught(prog::BckProgram, fn)
                saved = Int[]
                for q = 1:length(fn.group)
                    fn.group[q] in caught.kept && (v = id(stmt.args[q+1])) != 0 && push!(saved, v)
                end
                save!(R, saved, -i)
                caught.result && (result = Int[result..., ext])
            else
                mi = stmt.args[1]
                isa(mi, CodeInstance) && (mi = get_ci_mi(mi))
                closed = fn !== nothing
                plain = closed && (mi::MethodInstance).def.name !== :_take! && !any(v -> bck_can_refer(typeof_(v)), args)
                caught_ && push!(args, ext)
                plain && !caught_ ||
                    bck_join!(R, args, closed ? args : Int[args..., ext])
                isa(mi, MethodInstance) && isa(mi.def, Method) && mi.def.name === :finalizer &&
                    any(v -> v != ext && bck_finalizer_reaches(typeof_(v)), args) && bck_join!(R, Int[kept], args)
                if closed
                    of = bck_base_result(mi, widenconst(ir.stmts[i][:type]), stmt.args[3:end], ir)
                    of === nothing || (result = Int[id(x) for x in of if id(x) != 0])
                    if fn::Bool
                        save!(R, args, -i)
                        result = Int[result..., ext]
                    end
                end
            end
        elseif isexpr(stmt, :foreigncall)
            name = bck_foreign_name(stmt)
            if bck_is_release(stmt)
                result = Int[]
            elseif contains_is(BCK_FOREIGN, name) || name === :jl_alloc_string
                contains_is(BCK_FOREIGN_NEW, name) && !any(v -> bck_can_refer(typeof_(v)), args) && (result = Int[])
            else # not known what it does with its arguments, or where the result comes from
                push!(args, ext)
                bck_join!(R, args, args)
                result = name === :malloc || name === :calloc ? Int[] : args
            end
        elseif isexpr(stmt, :new) || isexpr(stmt, :splatnew) || isexpr(stmt, :gc_preserve_begin) || !isa(stmt, Expr) || bck_is_finhint(stmt)
        elseif isexpr(stmt, :the_exception)
            result = Int[ext]
        elseif !contains_is(BCK_NO_EFFECT, stmt.head) # one of `BCK_ANY_EFFECT`
            push!(args, ext)
            bck_join!(R, args, args)
            result = args
        end
        d == 0 || bck_define!(R, d, result)
        return
    end
    # The relation at the start of the handler. The exception may refer to all operands, and others can reach it from then on.
    function thrown(R::BckReach, i::Int, @nospecialize(stmt))
        bck_may_throw(ir, i) && !bck_is_release(stmt) || return R
        S = bck_copy(R)
        save!(S, Int[id(u[]) for u in userefs(stmt) if id(u[]) != 0], i)
        return S
    end
    ins = Vector{BckReach}(undef, nb) # about the variables in `livein`, in this order
    dead = BitSet[BitSet() for _ = 1:nb] # what was cleared, or may point into it
    work = BitSet((1,))
    killer = zeros_int(nv) # the hint that cleared a value
    # Go to block `s` from block `b`, or from somewhere in it if `b` is 0. Phi nodes get their values, all at the same time.
    function into!(s::Int, R::BckReach, K::BitSet, b::Int)
        L = livein[s]
        m = length(L)
        from = Int[loc[g] for g in L]
        for i in ir.cfg.blocks[s].stmts
            b == 0 && break
            stmt = ir.stmts[i][:stmt]
            isa(stmt, PhiNode) || (stmt === nothing && continue; break)
            q = num[i] == 0 ? nothing : findfirst(==(num[i]), L)
            q === nothing && continue
            from[q] = 0
            for k = 1:length(stmt.edges)
                stmt.edges[k] == b && isassigned(stmt.values, k) && (from[q] = outside(stmt.values[k]) ? R.n : id(stmt.values[k]))
            end
        end
        push!(from, R.n - 1, R.n)
        S = BckReach(m + 2)
        Q = BitSet()
        for k = 1:m+2
            from[k] == 0 && continue
            for l = 1:k
                from[l] != 0 && bck_related(R, from[k], from[l]) && bck_relate!(S, k, l)
            end
            if k <= m && from[k] <= length(glob) && glob[from[k]] in K
                push!(Q, L[k])
                killer[L[k]] = killer[glob[from[k]]]
            end
            k <= m && from[k] <= length(glob) && seen[L[k]] == 0 && (seen[L[k]] = seen[glob[from[k]]])
        end
        if !isassigned(ins, s)
            ins[s] = S
            union!(dead[s], Q)
            push!(work, s)
        elseif bck_merge!(ins[s], S) | !issubset(Q, dead[s])
            union!(dead[s], Q)
            push!(work, s)
        end
        return
    end
    # The caller has all arguments, and they may refer to each other
    ins[1] = S1 = BckReach(length(livein[1]) + 2)
    for (k, g) in enumerate(livein[1])
        n < stmts[g] <= n + na || continue
        bck_relate!(S1, k, S1.n)
        for l = 1:k
            n < stmts[livein[1][l]] <= n + na && bck_relate!(S1, k, l)
        end
    end
    bck_relate!(S1, S1.n - 1, S1.n - 1)
    while !isempty(work)
        b = popfirst!(work)
        K = copy(dead[b])
        L = livein[b]
        for g in glob
            loc[g] = 0
        end
        empty!(glob)
        for g in L
            push!(glob, g)
            loc[g] = length(glob)
        end
        for i in ir.cfg.blocks[b].stmts
            for g in get(slots, i, NO_ARGS)
                loc[g] == 0 && (push!(glob, g); loc[g] = length(glob))
            end
            g = num[i]
            g != 0 && loc[g] == 0 && (push!(glob, g); loc[g] = length(glob))
        end
        R = BckReach(length(glob) + 2)
        S = ins[b]
        for k = 1:S.n, l = 1:k
            bck_related(S, k, l) && bck_relate!(R, k > length(L) ? k - S.n + R.n : k, l > length(L) ? l - S.n + R.n : l)
        end
        for i in ir.cfg.blocks[b].stmts
            stmt = ir.stmts[i][:stmt]
            isa(stmt, PhiNode) && continue # done at the end of the predecessors
            if isa(stmt, PhiCNode)
                g = num[i]
                g == 0 && continue
                v = slotnum[i]
                bck_define!(R, loc[g], Int[loc[v]])
                seen[g] == 0 && (seen[g] = seen[v])
                if v in K
                    push!(K, g)
                    killer[g] = killer[v]
                else
                    delete!(K, g)
                end
                continue
            elseif isa(stmt, UpsilonNode)
                v = isdefined(stmt, :val) ? gid(stmt.val) : 0
                for g in get(slots, i, NO_ARGS)
                    bck_define!(R, loc[g], v != 0 ? Int[loc[v]] : isdefined(stmt, :val) && outside(stmt.val) ? Int[R.n] : NO_ARGS)
                    if v != 0 && v in K
                        push!(K, g)
                        killer[g] = killer[v]
                    else
                        delete!(K, g)
                    end
                end
                continue
            end
            h = catchof(i)
            if h != 0
                # It may throw before or after it did something, and the exception may refer to what it was given
                into!(h, thrown(R, i, stmt), K, 0)
            end
            killed = 0
            for u in userefs(stmt)
                j = gid(u[])
                j != 0 && j in K && (killed = j)
            end
            (bck_invokes(stmt, :_release_hint) || bck_invokes(stmt, :_release_large_hint) || bck_invokes(stmt, :_growth_hint) || bck_invokes(stmt, :_dict_growth_hint)) && return i, because(BCK_WHY_FORM, ": it was not inlined")
            hint = bck_is_release(stmt) ? stmt.args[6] : bck_is_finhint(stmt) ? stmt.args[4] : nothing
            cells && killed != 0 && hint !== nothing && return killer[killed], because(BCK_WHY_TWICE, ": statement ", i, ", ", stmt)
            cells && !bck_is_cell_free(stmt) && (hint = nothing)
            if hint !== nothing
                j = id(hint)
                j == 0 && return i, because(BCK_WHY_FORM, ": it is not known what it clears")
                if bck_related(R, j, R.n)
                    q = seen[glob[j]]
                    for v = 1:length(glob) # or something that refers to it
                        q == 0 && bck_related(R, j, v) && (q = seen[glob[v]])
                    end
                    while q == 0 && isa(hint, SSAValue) # or what it was taken from
                        d = ir[hint][:stmt]
                        (isexpr(d, :call) ? length(d.args) >= 2 : isa(d, PiNode)) || break
                        hint = isa(d, PiNode) ? d.val : d.args[2]
                        isvar(hint) && (q = seen[gid(hint)])
                    end
                    q == 0 && return i, BCK_WHY_OUTSIDE
                    return i, because(q > 0 ? BCK_WHY_CAUGHT : BCK_WHY_CALLEE, ": statement ", Base.abs(q), ", ", ir.stmts[Base.abs(q)][:stmt])
                end
                bck_is_finhint(stmt) || bck_related(R, j, R.n - 1) && return i, BCK_WHY_FINALIZER
                growth = bck_is_growth(stmt)
                for v = 1:length(glob)
                    bck_related(R, j, v) || continue
                    # The array or container has another buffer now. Only what was taken out of it before can still be the old one.
                    # That is also an array which shared the buffer. The one that grew may have several names.
                    growth && (samearray(where_(glob[v])) == samearray(grown(stmt)) && bck_is_safe_grown_container(typeof_(v)) ||
                        !bck_holds_buffer(typeof_(v)) &&
                        !(bck_is_array(typeof_(v)) && samearray(where_(glob[v])) != samearray(grown(stmt)) && bck_memory_type(typeof_(v)) === mt(stmt))) && continue
                    glob[v] in K && bck_is_finhint(ir.stmts[killer[glob[v]]][:stmt]) || (killer[glob[v]] = i)
                    push!(K, glob[v])
                end
                transfer!(R, i, stmt)
            else
                killed != 0 && !header(stmt) && !(loads(stmt) && !(cells && bck_is_memory(widenconst(argextype(stmt.args[2], ir)))) && bck_is_release(ir.stmts[killer[killed]][:stmt])) && return killer[killed], because(BCK_WHY_USED, ": statement ", i, ", ", stmt)
                transfer!(R, i, stmt)
                d = num[i]
                if d != 0
                    if killed != 0
                        push!(K, d)
                        killer[d] = killer[killed]
                    else
                        delete!(K, d)
                    end
                end
            end
            h == 0 || into!(h, thrown(R, i, stmt), K, 0)
        end
        for s in ir.cfg.blocks[b].succs
            into!(s, R, K, b)
        end
    end
    return 0, ""
end

function bck_any_hint(ir::IRCode, cells::Bool)
    for i = 1:length(ir.stmts)
        s = ir.stmts[i][:stmt]
        (cells ? bck_is_cell_free(s) : bck_is_release(s) || bck_is_finhint(s)) && return i
    end
    return 0
end

# The kinds of statements that `bck_validate_hints` knows. In a method with another one, no hint is accepted.
# Expressions that neither change nor return a reference, and are no calls:
const BCK_NO_EFFECT = Symbol[:gc_preserve_end, :leave, :pop_exception, :boundscheck, :static_parameter, :loopinfo, :meta, :inbounds,
    :code_coverage_effect, :aliasscope, :popaliasscope, :isdefined, :throw_undef_if_not, :latestworld, :inline, :noinline]
# Those that may do anything with their operands:
const BCK_ANY_EFFECT = Symbol[:invoke_modify, :(=), :cfunction, :new_opaque_closure, :copyast, :foreignglobal]
const BCK_KNOWN_EFFECT = Symbol[:call, :invoke, :foreigncall, :new, :splatnew, :gc_preserve_begin, :the_exception]
# What is neither an expression nor a literal
const BCK_NOT_LITERAL = Union{SlotNumber,NewvarNode,LineNumberNode,CodeInfo}
function bck_is_known_statement(@nospecialize stmt)
    isa(stmt, Expr) || return !isa(stmt, BCK_NOT_LITERAL)
    return contains_is(BCK_KNOWN_EFFECT, stmt.head) || contains_is(BCK_NO_EFFECT, stmt.head) || contains_is(BCK_ANY_EFFECT, stmt.head)
end

# Does this function run code of others that is not checked, namely a trusted function?
function bck_runs_unknown(fn::BckFn, seen::Vector{BckFn}=BckFn[])
    fn.status === :trusted && return fn.mi !== nothing
    contains_is(seen, fn) && return false
    push!(seen, fn)
    for b in fn.blocks, op in b.ops
        (op.kind === OP_CALL || op.kind === OP_FIN || op.kind === OP_SPAWN) && bck_runs_unknown(op.fn::BckFn, seen) && return true
    end
    return false
end

bck_writes_global(@nospecialize f) = f === setglobal! || f === Core.swapglobal! || f === Core.modifyglobal! || f === Core.replaceglobal! ||
    f === Core.setglobalonce! || f === Core.setglobal_partition || f === Core.swapglobal_partition || f === Core.modifyglobal_partition ||
    f === Core.replaceglobal_partition || f === Core.setglobalonce_partition
# The variables that each block, or one after it, may use, but that get their value before it. Those of phi nodes are among
# them, and those that a handler uses are live from the start of each block that can go there. `gid` gives numbers.
function bck_live_variables(ir::IRCode, gid, catchof, slots::IdDict{Int,Vector{Int}}, slotnum::IdDict{Int,Int})
    nb = length(ir.cfg.blocks)
    uses = BitSet[BitSet() for _ = 1:nb]
    defs = BitSet[BitSet() for _ = 1:nb]
    atend = BitSet[BitSet() for _ = 1:nb] # what goes into the phi nodes of successors
    handler = Vector{Int}[Int[] for _ = 1:nb]
    for b = 1:nb, i in ir.cfg.blocks[b].stmts
        stmt = ir.stmts[i][:stmt]
        h = catchof(i)
        h == 0 || contains_is(handler[b], h) || push!(handler[b], h)
        d = gid(SSAValue(i))
        if isa(stmt, PhiCNode)
            d == 0 || slotnum[i] in defs[b] || push!(uses[b], slotnum[i])
        elseif isa(stmt, PhiNode)
            d == 0 || push!(uses[b], d)
            for k = 1:length(stmt.edges)
                isassigned(stmt.values, k) || continue
                g = gid(stmt.values[k])
                g == 0 || push!(atend[stmt.edges[k]], g)
            end
        else
            for u in userefs(stmt)
                g = gid(u[])
                g == 0 || g in defs[b] || push!(uses[b], g)
            end
        end
        d == 0 || push!(defs[b], d)
        for g in get(slots, i, NO_ARGS)
            push!(defs[b], g)
        end
    end
    live = BitSet[copy(uses[b]) for b = 1:nb]
    changed = true
    while changed
        changed = false
        for b = nb:-1:1
            S = copy(atend[b])
            for s in ir.cfg.blocks[b].succs
                T = live[s]
                for i in ir.cfg.blocks[s].stmts # these get their value on the way
                    isa(ir.stmts[i][:stmt], PhiNode) || (ir.stmts[i][:stmt] === nothing && continue; break)
                    d = gid(SSAValue(i))
                    d == 0 && continue
                    T === live[s] && (T = copy(T))
                    delete!(T, d)
                end
                union!(S, T)
            end
            setdiff!(S, defs[b])
            for h in handler[b]
                union!(S, live[h])
            end
            issubset(S, live[b]) || (union!(live[b], S); changed = true)
        end
    end
    return Vector{Int}[Int[g for g in L] for L in live]
end

bck_memory_type(@nospecialize t) = fieldtype(fieldtype(t, :ref), :mem)

# Can `t` be the container itself in a growth hint for `Dict` or `Set` without its entries being able to hold a reference to its own old `Memory`?
function bck_is_safe_grown_container(@nospecialize t)
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) || return false
    if t <: Base.Set
        K = t.parameters[1]
        return bck_kind(K, 1) !== BCK_TRACKED && !bck_holds_ptr(K)
    elseif t <: Base.Dict
        K, V = t.parameters[1], t.parameters[2]
        return bck_kind(K, 1) !== BCK_TRACKED && !bck_holds_ptr(K) &&
               bck_kind(V, 1) !== BCK_TRACKED && !bck_holds_ptr(V)
    end
    return false
end

# Could a value of this type be (or contain) a reference to the memory of an array itself, another array aliasing it,
# or an address in it? Plain-element top-level arrays (e.g. `Vector{Int}`) return `false` because `bck_validate_hints`
# checks same-array identity separately, preserving `_growth_hint` for plain arrays while rejecting aliased containers.
function bck_holds_buffer(@nospecialize(t), seen::Vector{Any}=Any[], top::Bool=true)
    t = widenconst(t)
    t === Bottom && return false
    isa(t, Union) && return bck_holds_buffer(t.a, seen, top) || bck_holds_buffer(t.b, seen, top)
    isa(t, DataType) && isconcretetype(t) || return true
    (bck_is_memory(t) || bck_is_memoryref(t) || bck_holds_ptr(t) || bck_kind(t) !== BCK_TRACKED) && return true
    if bck_is_array(t)
        top || return true
        el = t.parameters[1]
        return bck_kind(el, 1) === BCK_TRACKED || bck_holds_ptr(el)
    end
    contains_is(seen, t) && return false
    length(seen) < 200 || return true
    push!(seen, t)
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        bck_kind(ft, 1) === BCK_PLAIN && !bck_holds_ptr(ft) && continue
        bck_holds_buffer(ft, seen, false) && return true
    end
    return false
end

function bck_holds_ptr(@nospecialize(t), seen::Vector{Any}=Any[])
    t = widenconst(t)
    t === Bottom && return false
    t isa TypeVar && return bck_holds_ptr(t.ub, seen)
    t isa Union && return bck_holds_ptr(t.a, seen) || bck_holds_ptr(t.b, seen)
    t = unwrap_unionall(t)
    t isa Union && return bck_holds_ptr(t.a, seen) || bck_holds_ptr(t.b, seen)
    t isa Type || return true
    t <: Type && return false
    t isa DataType || return true
    (t === Symbol || t === Module || t <: Builtin) && return false
    (t.name === Ptr.body.name || t.name === Core.LLVMPtr.body.body.name) && return true
    isprimitivetype(t) && return false
    isconcretetype(t) || return true
    contains_is(seen, t) && return false
    length(seen) < 200 || return true
    push!(seen, t)
    types = (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t)) ? t.parameters : Base.datatype_fieldtypes(t)
    for u in types
        u = Base.unwrapva(u)
        (isa(u, Type) || isa(u, TypeVar)) && bck_holds_ptr(u, seen) && return true
    end
    return false
end

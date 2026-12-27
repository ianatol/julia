# The accounting audit (account.jl). Every ledger here is made by this file or by hand (corpus/ledgers.jl), so it needs neither the gate nor the solver:
#
#     julia test/borrowck/core/account.jl [--quick] [--every] [--parts | --no-parts]
#
# 1. right ledgers pass, 2. after any change of one ticket or of one operation that must exist, they do not, 3. each rule A1 to A9 finds what it is for,
# 4. the functions of account.jl do what they should by themselves (account_parts.jl, `--parts` runs only these).
using Test
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
@isdefined(stage1_table) || include("corpus/rows1.jl")
@isdefined(Case) || include("corpus/corpus.jl")
@isdefined(PROGS) || include("corpus/progs.jl")
@isdefined(EXAMPLE_STAGES) || include("corpus/examples.jl")
isassigned(BorrowCoreTest.CORE) || load_core()
@isdefined(TICKET_LEDGERS) || include("corpus/ledgers.jl")

audit(L, mi=L.entry.mi, world=L.world) = invokelatest(BorrowCoreTest.CORE[].account, world, mi, L)
acodes(rs) = sort!(unique!(String[split(split(r.text, ": ")[2], " ")[1] for r in rs]))
show_failures(rs) = String[string(r.idx, " ", r.text, r.sig === nothing ? "" : " [$(r.sig)]") for r in rs]

#######################
# A ledger maker      #
#######################
# It follows the tables of interface.md, and makes the tickets of every statement without asking if it is allowed. There are no regions, and one
# block for each statement, with a block for each way to phi nodes. With `parts`, the values that may be represented by parts have no operation. It uses `call_operands`, `split_cases` and `kind`, which
# account.jl does not use. Where it cannot go on (a method that cannot be read, a type that is not known), it returns a text. With `lax`, it goes on, and
# claims that everything is fine: a gate with holes.

struct Stop <: Exception; why::String; end

function make_ledger(mi::Core.MethodInstance; table=stage1_table(), parts::Bool=false, lax::Bool=false)
    try
        return invokelatest(_make_ledger, BorrowCoreTest.CORE[], mi, table, parts, lax)
    catch e
        e isa Stop ? e.why : rethrow()
    end
end
make_ledger(@nospecialize(f), types::Type; kw...) = make_ledger(C.specialize_method(C._findsup(exact_call(Base.signature_type(f, types)), nothing, Base.get_world_counter())[1]); kw...)
function _make_ledger(BC::Module, mi, table, parts, lax)
    world = Base.get_world_counter()
    key = BC.FnKey(mi)
    L = BC.Ledger(world, key, table)
    interp = BC.KernelInterpreter(world)
    BC.add_fn!(L, key, something(BC.infer_ir(interp, key), Some(nothing)))
    i = 0
    while (i += 1) <= length(L.order)
        length(L.order) > 300 && throw(Stop("too large"))
        make_tickets!(BC, L, interp, L.order[i], lax)
    end
    for fn in L.order
        fn.cfn = BC.CFn(fn.number, BC.cfn_name(fn.key, fn.number), :checked, fn.key)
        push!(L.cfns, fn.cfn)
    end
    for fn in L.order
        make_ops!(BC, L, fn, parts)
    end
    return L
end

function make_tickets!(BC, L, interp, fn, lax)
    ir = fn.ir
    ir === nothing && throw(Stop("no code"))
    for k in L.table.makers
        k.method === fn.key.mi.def && fn.key.mi.specTypes <: k.types && (fn.maker = k.id)
    end
    for i in 1:length(ir.stmts)
        s = ir.stmts[i][:stmt]
        if Meta.isexpr(s, (:new, :splatnew))
            T = Base.type_parameter(C.widenconst(C.argextype(s.args[1], ir)))
            base = Base.moduleroot(T.name.module) in (Base, Core) && !(T <: Tuple) && fieldcount(T) > 0
            base && fn.maker == 0 && (lax ? (base = false) : throw(Stop("no maker for $T")))
            push!(fn.tickets, base ? BC.Ticket(i, 0, BC.T_MAKER, fn.maker, nothing) : BC.Ticket(i, BC.T_FORM))
        elseif Meta.isexpr(s, :call)
            ops = BC.call_operands(ir, s)
            ops === nothing && lax && (push!(fn.tickets, BC.Ticket(i, BC.T_BUILTIN)); continue)
            ops === nothing && throw(Stop("operands of $s"))
            !lax && C.singleton_type(ops[1].type) === getglobal && !(ir.stmts[i][:type] isa Core.Const) && throw(Stop("a global that is not constant"))
            f = C.singleton_type(ops[1].type)
            if f isa Core.Builtin
                f in (getfield, setfield!, tuple, ===, isa, <:, typeof, nfields, Core.ifelse, typeassert, isdefined, Core.apply_type, fieldtype,
                      Core.sizeof, getglobal, throw, Core.donotdelete, Core.compilerbarrier) || f isa Core.IntrinsicFunction || lax || throw(Stop("$f"))
                push!(fn.tickets, BC.Ticket(i, f isa Core.IntrinsicFunction ? BC.T_INTRINSIC : BC.T_BUILTIN))
            elseif f === (!==) || f === (>:) || f === getproperty && ops[2].type isa Core.Const && ops[2].type.val isa Module && ops[3].type isa Core.Const
                push!(fn.tickets, BC.Ticket(i, BC.T_FORM))
            else
                cases = BC.split_cases(Any[BC.dispatch_type(o.type) for o in ops])
                cases === nothing && throw(Stop("cases"))
                for (n, c) in enumerate(cases)
                    exact = all(Base.isdispatchelem, c)
                    exact || lax || throw(Stop("types $c"))
                    exact || (push!(fn.tickets, BC.Ticket(i, BC.T_FORM)); continue)
                    match = C._findsup(Tuple{c...}, nothing, L.world)[1]
                    match === nothing && lax && (push!(fn.tickets, BC.Ticket(i, BC.T_FORM)); continue)
                    match === nothing && throw(Stop("no method for $c"))
                    push!(fn.tickets, make_ticket(BC, L, interp, i, n, match, ops, lax))
                end
            end
        else
            Meta.isexpr(s, :isdefined) && !Meta.isexpr(s.args[1], :static_parameter) && !lax && throw(Stop("$s"))
            push!(fn.tickets, BC.Ticket(i, BC.T_FORM))
        end
    end
end
function make_ticket(BC, L, interp, i, n, match, ops, lax)
    m, mi = match.method, C.specialize_method(match)
    for r in L.table.rows
        r.method === m || continue
        mi.specTypes <: r.types || lax || throw(Stop("row $(r.id) for $(mi.specTypes)"))
        return BC.Ticket(i, n, BC.T_ROW, r.id, BC.FnKey(mi))
    end
    meta = BC.own_meta(m)
    meta !== nothing && meta.trusted !== nothing && return BC.Ticket(i, n, BC.T_TRUSTED, 0, BC.FnKey(mi))
    src = isdefined(m, :source) && m.source !== nothing ? Base.uncompressed_ir(m) : throw(Stop("no source: $m"))
    (m.purity != 0 || isdefined(m, :generator) || any(x -> (x >> 3) & 0x7ff != 0, src.ssaflags)) && !lax && throw(Stop("not readable: $m"))
    consts = Tuple(Any[(k, o.type.val) for (k, o) in enumerate(ops) if o.type isa Core.Const && o.type.val isa Symbol && !(m.isva && k >= m.nargs)])
    key = BC.FnKey(mi, consts)
    haskey(L.fns, key) || BC.add_fn!(L, key, something(BC.infer_ir(interp, key), Some(nothing)))
    return BC.Ticket(i, n, BC.T_BODY, 0, key)
end

function make_ops!(BC, L, fn, parts)
    ir, c = fn.ir, fn.cfn
    tracked(t) = BC.kind(t) === BC.K_TRACKED
    whole(t) = all(u -> !tracked(u) || (u isa DataType && isconcretetype(u) && ismutabletype(u)), Base.uniontypes(C.widenconst(t)))
    vars = Dict{Any,Int}()
    newvar(ssa, t) = (push!(c.vars, BC.Var(length(c.vars) + 1, ssa, t)); length(c.vars))
    hasvar(t) = tracked(t) && !(parts && !whole(t))
    function var(x)
        x isa BC.Operand && return x.elt == 0 ? var(x.x) : hasvar(x.type) ? step(:OP_LOAD, Int[var(x.x)], x.type) : 0
        t = C.argextype(x, ir)
        hasvar(t) || return 0
        return get!(() -> newvar(x isa Core.SSAValue ? x.id : x isa Core.Argument ? -x.n : 0, t), vars, x)
    end
    now = Ref{Any}(nothing)     # `op` of the current statement
    # a new variable that is only made for another operation of this statement
    step(kind, args, T=Any) = (v = newvar(0, T); args = filter(!=(0), args); isempty(args) || now[](kind, v, args); v)
    for i in 1:length(ir.argtypes)
        push!(c.params, var(Core.Argument(i)))
        push!(c.origin, i)
        push!(c.argtypes, C.widenconst(ir.argtypes[i]))
    end
    tries = C.compute_trycatch(ir)
    handler(i) = (h = C.gethandler(tries, i); h === nothing ? 0 : first(ir.cfg.blocks[ir.stmts[h.enter_idx][:stmt].catch_dest].stmts) + 1)
    for i in 0:length(ir.stmts)     # block 1 leads to the first statement, and nothing leads to it
        push!(c.blocks, BC.Block(i == 0 ? 0 : handler(i)))
    end
    push!(c.blocks[1].succs, 2)
    ways = Dict{Tuple{Int,Int},Int}()
    way(from, to) = get!(() -> (push!(c.blocks, BC.Block()); push!(c.blocks[end].succs, first(ir.cfg.blocks[to].stmts) + 1); length(c.blocks)), ways, (from, to))
    for i in 1:length(ir.stmts)
        b = c.blocks[i+1]
        s, t = ir.stmts[i][:stmt], ir.stmts[i][:type]
        D = hasvar(t) ? var(Core.SSAValue(i)) : 0
        n = 0
        op(kind, dst, args; n=n, kw...) = push!(b.ops, BC.Op(getglobal(BC, kind), i, dst, Int[a for a in args if a != 0 || kind === :OP_CALL]; n, kw...))
        now[] = op
        copy(xs) = D == 0 || (vs = filter(!=(0), Int[var(x) for x in xs]); isempty(vs) ? op(:OP_ALLOC, D, ()) : op(:OP_COPY, D, vs))
        reads(xs) = for x in xs; v = var(x); v == 0 || op(:OP_READ, 0, (v,)); end
        if s isa Core.PhiNode
            for k in 1:length(s.edges)
                b = c.blocks[way(Int(s.edges[k]), C.block_for_inst(ir.cfg, i))]
                n = Int(s.edges[k])     # for the operations of phi nodes: where control comes from
                isassigned(s.values, k) ? copy((s.values[k],)) : copy(())
            end
        elseif s isa Core.PhiCNode
            copy(s.values)
        elseif s isa Core.PiNode || s isa Core.UpsilonNode
            copy(isdefined(s, :val) ? (s.val,) : ())
        elseif s isa Core.SSAValue || s isa Core.Argument
            copy((s,))
        elseif s isa Core.ReturnNode
            b.retidx = i
            b.term = isdefined(s, :val) ? BC.TERM_RET : BC.TERM_THROW
            if isdefined(s, :val) && tracked(C.argextype(s.val, ir))
                b.retv = var(s.val) == 0 ? newvar(i, Any) : var(s.val)
            end
        elseif Meta.isexpr(s, :the_exception)
            # it can be anything, so nobody can take it apart
            D == 0 && !tracked(t) || op(:OP_ALLOC, D == 0 ? newvar(i, t) : D, ())
        elseif Meta.isexpr(s, (:new, :splatnew))
            ismutabletype(C.widenconst(t)) ? (D == 0 || op(:OP_ALLOC, D, Int[var(x) for x in s.args[2:end]])) : copy(s.args[2:end])
        elseif Meta.isexpr(s, :call)
            ops = BC.call_operands(ir, s)
            ops === nothing && continue             # only with `lax`
            f = C.singleton_type(ops[1].type)
            ts = BC.tickets_at(fn, i)
            args = ops[2:end]
            if f in (===, !==, <:, >:, isa, typeof, nfields, isdefined, throw, Core.donotdelete)
                reads(args)
            elseif f in (typeassert, Core.ifelse, Core.compilerbarrier, tuple)
                copy(args)
            elseif f === getfield
                D == 0 ? reads(args[1:1]) : var(args[1]) == 0 ? nothing : op(:OP_LOAD, D, (var(args[1]),))
            elseif f === setfield!
                x = var(args[1])
                x == 0 || (tracked(args[3].type) ? op(:OP_STORE, 0, (x, var(args[3]) == 0 ? newvar(0, Any) : var(args[3]))) : op(:OP_WRITE, 0, (x,)))
                copy(args[3:3])
            elseif !(f isa Core.Builtin)
                for tk in ts
                    tk.callee === nothing && continue
                    r = tk.kind === BC.T_ROW ? only(r for r in L.table.rows if r.id == tk.id) : nothing
                    case = tk.callee.mi.specTypes.parameters
                    vs = Int[tracked(case[k]) ? (hasvar(ops[k].type) ? var(ops[k]) : newvar(0, Any)) : 0 for k in eachindex(ops)]
                    now[] = (kind, dst, args) -> op(kind, dst, args; n=Int(tk.n))
                    if r !== nothing && r.lowering === BC.L_READ
                        foreach(v -> v == 0 || op(:OP_READ, 0, (v,); n=Int(tk.n)), vs)
                    elseif r !== nothing && r.lowering === BC.L_RELEASE
                        all(==(0), vs) || op(:OP_RELEASE, 0, vs; n=Int(tk.n))
                    else
                        # further operands of a method with varargs are one argument
                        na = Int(tk.callee.mi.def.nargs)
                        tk.kind === BC.T_BODY && tk.callee.mi.def.isva && (vs = Int[vs[1:na-1]; all(==(0), vs[na:end]) ? 0 : step(:OP_COPY, vs[na:end])])
                        op(:OP_CALL, tracked(t) ? (D == 0 ? newvar(i, t) : D) : 0, vs; n=Int(tk.n), fn=callee_number!(BC, L, tk))
                    end
                end
            end
        end
    end
    for i in 1:length(ir.stmts)
        s, p = ir.stmts[i][:stmt], C.block_for_inst(ir.cfg, i)
        s isa Core.ReturnNode && continue
        if i < last(ir.cfg.blocks[p].stmts)
            push!(c.blocks[i+1].succs, i + 2)
        else
            for q in (s isa Core.GotoNode ? (s.label,) : s isa Core.GotoIfNot ? (p + 1, s.dest) : (p + 1,))
                q <= length(ir.cfg.blocks) && push!(c.blocks[i+1].succs, get(ways, (p, q), first(ir.cfg.blocks[q].stmts) + 1))
            end
        end
    end
end

# The number of the function that a ticket calls. One without a body gets a new one
function callee_number!(BC, L, tk)
    tk.kind === BC.T_BODY && return L.fns[tk.callee].number
    k = findfirst(c -> c.key === tk.callee && c.row == tk.id && c.number > length(L.order), L.cfns)
    k === nothing || return k
    c = BC.CFn(length(L.cfns) + 1, "row", :trusted, tk.callee; row=Int(tk.id), argtypes=collect(Any, tk.callee.mi.specTypes.parameters))
    for (i, t) in enumerate(c.argtypes)
        push!(c.origin, i); push!(c.params, BC.kind(t) === BC.K_TRACKED ? 1 : 0)
    end
    push!(L.cfns, c)
    return length(L.cfns)
end

"A copy that can be changed. The code is shared"
copy_ledger(L) = invokelatest(_copy_ledger, BorrowCoreTest.CORE[], L)
function _copy_ledger(BC::Module, L)
    N = BC.Ledger(L.world, L.entry, L.table)
    append!(N.evidence, L.evidence); append!(N.refusals, L.refusals)
    for c in L.cfns
        d = BC.CFn(c.number, c.name, c.status, c.key; c.reason, c.row, c.annotated, c.argtypes)
        for k in (:vars, :params, :origin, :group, :mode, :violations, :lints)
            append!(getfield(d, k), getfield(c, k))
        end
        for b in c.blocks
            x = BC.Block(b.handler)
            append!(x.ops, b.ops); append!(x.succs, b.succs)
            x.term, x.retv, x.retidx = b.term, b.retv, b.retidx
            push!(d.blocks, x)
        end
        d.ret = c.ret
        push!(N.cfns, d)
    end
    for fn in L.order
        g = BC.add_fn!(N, fn.key, fn.ir)
        append!(g.tickets, fn.tickets); append!(g.refusals, fn.refusals)
        g.maker = fn.maker
        fn.cfn === nothing || (g.cfn = N.cfns[fn.number])
    end
    return N
end

##############
# Changes    #
##############

"""
All ledgers with one ticket changed, as `(what, function that makes the change)`. None of them may pass.
"""
function ticket_changes(BC::Module, L)
    r = Tuple{String,Function}[]
    other = L.order[end]
    for (k, fn) in enumerate(L.order), (j, t) in enumerate(fn.tickets)
        put(what, new...) = push!(r, ("$what $(fn.cfn.name) statement $(t.idx).$(t.n)", M -> splice!(M.order[k].tickets, j, collect(BC.Ticket, new))))
        put("removed")
        put("twice", t, t)
        put("added", t, BC.Ticket(t.idx, Int16(t.n + 1), t.kind, t.id, t.callee))
        for kind in 0x00:0x08
            kind === t.kind || put("kind $kind instead of $(t.kind)", BC.Ticket(t.idx, t.n, kind, t.id, t.callee))
        end
        put("another case", BC.Ticket(t.idx, Int16(t.n + 1), t.kind, t.id, t.callee))
        put("another one for statement 0", t, BC.Ticket(Int32(0), t.n, t.kind, t.id, t.callee))
        put("another one after the last statement", t, BC.Ticket(Int32(length(fn.ir.stmts) + 1), t.n, t.kind, t.id, t.callee))
        put("statement 0", BC.Ticket(Int32(0), t.n, t.kind, t.id, t.callee))
        put("the next statement", BC.Ticket(t.idx + Int32(1), t.n, t.kind, t.id, t.callee))
        for id in (0, 1, 2, 5, 31, 38, 999)
            id == t.id || put("number $id", BC.Ticket(t.idx, t.n, t.kind, Int32(id), t.callee))
        end
        t.callee === nothing || put("no callee", BC.Ticket(t.idx, t.n, t.kind, t.id, nothing))
        t.callee === fn.key || put("the callee is the caller", BC.Ticket(t.idx, t.n, t.kind, t.id, fn.key))
        t.callee === other.key || put("the callee is the last body", BC.Ticket(t.idx, t.n, t.kind, t.id, other.key))
        if t.callee !== nothing
            t.callee.consts === () || put("no constants", BC.Ticket(t.idx, t.n, t.kind, t.id, BC.FnKey(t.callee.mi)))
            put("other constants", BC.Ticket(t.idx, t.n, t.kind, t.id, BC.FnKey(t.callee.mi, ((2, :something),))))
        end
    end
    return r
end

"Ledgers with one operation or one result less, or another end of a block. Returns the change, and the operation"
function op_changes(BC::Module, L)
    r = Any[]
    for (k, fn) in enumerate(L.order), (a, b) in enumerate(fn.cfn.blocks)
        for (j, op) in enumerate(b.ops)
            push!(r, ("operation $(op.kind) $(fn.cfn.name) statement $(op.idx).$(op.n)", M -> deleteat!(M.order[k].cfn.blocks[a].ops, j), op, fn, op.idx))
            if op.kind === BC.OP_CALL
                push!(r, ("called twice $(fn.cfn.name) statement $(op.idx).$(op.n)", M -> push!(M.order[k].cfn.blocks[a].ops, op), nothing, fn, op.idx))
                # (inference gives `Any` to a value that nobody uses)
                op.dst != 0 && fn.ir.stmts[op.idx][:type] !== Any && push!(r, ("no result $(fn.cfn.name) statement $(op.idx).$(op.n)",
                                         M -> (M.order[k].cfn.blocks[a].ops[j] = BC.Op(op.kind, op.idx, op.n, 0, op.args, op.fn)), BC.Op(BC.OP_ALLOC, op.idx, op.dst, Int[]), fn, op.idx))
            end
        end
        b.retidx == 0 || push!(r, ("end $(fn.cfn.name) statement $(b.retidx)", M -> (M.order[k].cfn.blocks[a].retidx = 0), nothing, fn, b.retidx))
        b.retidx == 0 || push!(r, ("another end $(fn.cfn.name) statement $(b.retidx)", M -> (x = M.order[k].cfn.blocks[a]; x.term = x.term === BC.TERM_RET ? BC.TERM_THROW : BC.TERM_RET), nothing, fn, b.retidx))
        b.term === BC.TERM_RET && push!(r, ("result $(fn.cfn.name) statement $(b.retidx)", M -> (x = M.order[k].cfn.blocks[a]; x.retv = x.retv == 0 ? 1 : 0), nothing, fn, b.retidx))
    end
    return r
end

# Can the operation be missing in a right ledger? This is so if its result, or an operand of one without a result, may be represented by parts, or if inference had
# no type for the value because nobody uses it
function may_be_missing(BC::Module, x)
    op, c = x[3], x[4].cfn
    op === nothing && return false
    whole(v) = (t = c.vars[v].type; t !== Any && all(u -> isconcretetype(u) && (BC.kind(u) !== BC.K_TRACKED || ismutabletype(u)), Base.uniontypes(C.widenconst(t))))
    op.kind === BC.OP_CALL && return false
    op.kind === BC.OP_LOAD && !all(whole, op.args) && return true   # the field may be a part
    return !(op.dst != 0 ? whole(op.dst) : all(whole, op.args))
end

"Ledgers with another control flow: one edge less, no handler, two operations in another order. (Rule A10)"
function flow_changes(BC::Module, L)
    r = Any[]
    for (k, fn) in enumerate(L.order), (a, b) in enumerate(fn.cfn.blocks)
        block(M) = M.order[k].cfn.blocks[a]
        for j in eachindex(b.succs)
            # two edges to the same block count once
            count(==(b.succs[j]), b.succs) == 1 && push!(r, ("edge $j of block $a of $(fn.cfn.name)", M -> deleteat!(block(M).succs, j), (k, a)))
        end
        # (a block without operations can lead to the handler through the next one)
        b.handler == 0 || isempty(b.ops) || push!(r, ("handler of block $a of $(fn.cfn.name)", M -> (block(M).handler = 0), (k, a)))
        for j in 2:length(b.ops)
            b.ops[j].idx == b.ops[j-1].idx || push!(r, ("order of operations $(j - 1) and $j of block $a of $(fn.cfn.name)", M -> (o = block(M).ops; (o[j-1], o[j]) = (o[j], o[j-1])), (k, a)))
        end
    end
    return r
end
# Can this block be reached from the start, and does something happen after it?
function matters(c, a::Int)
    after(from) = (seen = Set{Int}(); todo = [from]; while !isempty(todo); k = pop!(todo); k in seen && continue; push!(seen, k); append!(todo, c.blocks[k].succs); c.blocks[k].handler == 0 || push!(todo, c.blocks[k].handler); end; seen)
    return a in after(1)
end

"""
Ledgers in which an operation has another variable in one place, or with two variables in the wrong order. (Rule A11.) Only variables that hold a value of
the code are taken, and another value than before.
"""
function operand_changes(BC::Module, L)
    r = Any[]
    for (k, fn) in enumerate(L.order)
        c = fn.cfn
        from = [Set{Int}() for _ in c.vars]
        for (p, v) in enumerate(c.params); v == 0 || push!(from[v], -c.origin[p]); end
        for b in c.blocks, op in b.ops; op.dst == 0 || push!(from[op.dst], op.idx); end
        for (a, b) in enumerate(c.blocks), (j, op) in enumerate(b.ops), i in eachindex(op.args)
            op.args[i] == 0 && continue
            put(what, args) = push!(r, ("$what $i of $(op.kind) $(c.name) statement $(op.idx).$(op.n)", M -> (M.order[k].cfn.blocks[a].ops[j] = BC.Op(op.kind, op.idx, op.n, op.dst, args, op.fn))))
            for v in eachindex(c.vars)
                isempty(from[v]) || op.idx in from[v] || !isdisjoint(from[v], from[op.args[i]]) || put("variable $v as argument", Int[n == i ? v : x for (n, x) in enumerate(op.args)])
            end
        end
    end
    return r
end

"Those of `changes` that the audit does not find"
function survivors(L, changes)
    left = Any[]
    for x in changes
        M = copy_ledger(L)
        invokelatest(x[2], M)
        isempty(audit(M)) && push!(left, x)
    end
    return left
end

module AccountPrograms
using Base: @borrowck, @own, drop!, move
const choose, barrier = Core.ifelse, Core.compilerbarrier     # `Core.ifelse(...)` calls `getproperty(::Module, ::Symbol)`, which nobody can read
mutable struct Node; val::Int; next::Union{Node,Nothing}; end
mutable struct Obj; x::Int; v::Vector{Int}; end
struct Im; v::Vector{Int}; end
two(x::Int) = x
two(x::Float64) = 1
two(x::Vector{Int}) = x[1]
unions(a::Union{Int,Float64}, b::Union{Int,Float64,Vector{Int}}) = two(a) + two(b)
loop(n::Int) = (h = Node(1, nothing); for i in 1:n; h = Node(i, h); end; h)
pick(c::Bool, a::Obj, b::Obj) = (x = c ? a : b; x.v = a.v; x.x = 1; choose(c, a, b))
splat(t::Tuple{Int,Float64}) = min(t...)
va(xs...) = length(xs)
splatted(a::Obj, t::Tuple{Obj,Int}) = va(a, t...)
catches(f::Obj) = try; f.x = 1; throw(f); catch e; e isa Obj ? 1 : 2; end
im(v::Vector{Int}) = (a = Im(v); b = (a, 1); b[1].v[1])
kw(; a=1) = a
callkw() = kw(; a=2)
moved(n::Int) = (v = [n]; w = move(v); drop!(w); n)
reads(v::Vector{Int}, w::Union{Vector{Int},Matrix{Int}}) = length(v) + size(w, 1)
same(a::Obj) = (b = barrier(:const, a); b === a)
@own trusted=:just_a_test believed(x::Int) = x
believes(x::Int) = believed(x)
narrow(n::Union{Nothing,Node}) = n === nothing ? 0 : n
kept(a::Obj, b::Obj) = (x = a; try; two(1); x = b; two(2); catch; end; x)
sym(o::Obj) = getproperty(o, :v)
neq(a::Obj, b::Obj) = a !== b
end

const AP = AccountPrograms
const OWN_PROGRAMS = Any[
    (AP.unions, Tuple{Union{Int,Float64},Union{Int,Float64,Vector{Int}}}), (AP.loop, Tuple{Int}), (AP.pick, Tuple{Bool,AP.Obj,AP.Obj}), (AP.splat, Tuple{Tuple{Int,Float64}}),
    (AP.splatted, Tuple{AP.Obj,Tuple{AP.Obj,Int}}), (AP.catches, Tuple{AP.Obj}), (AP.im, Tuple{Vector{Int}}), (AP.callkw, Tuple{}), (AP.moved, Tuple{Int}),
    (AP.sym, Tuple{AP.Obj}), (AP.reads, Tuple{Vector{Int},Union{Vector{Int},Matrix{Int}}}), (AP.same, Tuple{AP.Obj}), (AP.believes, Tuple{Int}),
    (AP.narrow, Tuple{Union{Nothing,AP.Node}}), (AP.kept, Tuple{AP.Obj,AP.Obj}), (AP.neq, Tuple{AP.Obj,AP.Obj})]

############
# Tests    #
############

const ONLY_PARTS = "--parts" in ARGS

ONLY_PARTS || @testset "account: hand-written ledgers" begin
    BC = BorrowCoreTest.CORE[]
    @testset "$(e.name)" for e in TICKET_LEDGERS
        L = solved_ledger(e)
        @test show_failures(audit(L)) == []
        @test [x[1] for x in survivors(L, ticket_changes(BC, L))] == []
        @test [x[1] for x in survivors(L, op_changes(BC, L))] == []
    end
end

instance(@nospecialize(f), ts) = C.specialize_method(C._findsup(exact_call(Base.signature_type(f, ts)), nothing, Base.get_world_counter())[1])
ONLY_PARTS || @testset "account: operations" begin
    BC = BorrowCoreTest.CORE[]
    kinds = Set{UInt8}()
    @testset "$f" for (f, ts) in OWN_PROGRAMS
        L = make_ledger(instance(f, ts))
        L isa String && continue
        @test show_failures(audit(L)) == []
        changes = op_changes(BC, L)
        left = [x[1] for x in survivors(L, changes)]
        @test [x[1] for x in changes if x[1] in left && !may_be_missing(BC, x)] == []
        @test [x[1] for x in survivors(L, operand_changes(BC, L))] == []
        # each edge of these ledgers leads to something that happens, and so does each handler
        @test [x[1] for x in survivors(L, flow_changes(BC, L)) if matters(L.order[x[3][1]].cfn, x[3][2])] == []
        union!(kinds, (x[3].kind for x in changes if x[3] !== nothing && !(x[1] in left)))
    end
    @test kinds == Set(0x01:0x08)
    L = make_ledger(instance(AP.believes, Tuple{Int}))
    @test any(t -> t.kind === BC.T_TRUSTED, L.order[1].tickets)
    @test [x[1] for x in survivors(L, ticket_changes(BC, L))] == []
end

const EVERY = "--every" in ARGS     # change every ticket of every program, not only those of small ones
if !("--quick" in ARGS)
ONLY_PARTS || @testset "account: programs" begin
    BC = BorrowCoreTest.CORE[]
    made = Any[]
    @testset "$name" for (name, get) in vcat(Any[(c.id, () -> load_case(c)) for c in vcat(PROGS, example_cases(joinpath(@__DIR__, ".."))) if c.stage == 1 && !(c.id in ("shared_state", "bounds"))],
                                             Any[(string(f), () -> instance(f, ts)) for (f, ts) in OWN_PROGRAMS])
        mi = get()
        for parts in (false, true)
            L = make_ledger(mi; parts)
            if L isa String
                println("no ledger for ", name, ": ", L)
                break
            end
            parts || push!(made, name)
            if name == "s_zip"
                # The native code of `zip(::Vector, ::Vararg{Vector})` gives a type made of a type parameter that is not known there, which has no rule. The program is refused anyway
                @test any(r -> occursin(": A13 ", r.text), audit(L))
                continue
            end
            # (this maker has no operations for parts, so a variable can come from nowhere)
            @test show_failures(filter(r -> !(parts && occursin(": A11 ", r.text)), audit(L))) == []
            n = sum(fn -> length(fn.tickets), L.order)
            (EVERY || n <= 60) && !parts || continue
            @test [x[1] for x in survivors(L, ticket_changes(BC, L))] == []
            @test [x[1] for x in survivors(L, op_changes(BC, L)) if !may_be_missing(BC, x)] == []
        end
    end
    println(length(made), " programs with a ledger")
    @test length(made) >= 50
end
end

module BadPrograms
using Base: @borrowck, @own
struct S; end
mutable struct Obj; x::Int; end
struct Holder; v::Vector{Int}; end
const VEC = [1]
const DEEP = (1, Holder([1]))
const DEEP_TEXT = "a"
global counter::Int = 1
Base.:(!==)(::S, ::S) = false
g(x) = 1
overload() = S() !== S()
callee(x::Int) = x + 1
latest(x::Int) = invokelatest(callee, x)
dynamic(@nospecialize(f)) = f()
many(@nospecialize(x)) = x + x
builtins(f::Union{typeof(typeof),typeof(nfields)}) = f(1)
cfun() = @cfunction(callee, Int, (Int,))
invoked(x::Int) = invoke(callee, Tuple{Int}, x)
unknown(r::Ref{Any}) = g(Core.compilerbarrier(:type, r))
splat(v::Vector{Int}) = max(v...)
modify(o::Obj) = modifyfield!(o, :x, callee_two, 1)
callee_two(a, b) = a
tvar() = TypeVar(:T)
rt() = Core.Compiler.return_type(callee, Tuple{Int})
wide(x::Ref{Any}) = callee(x[])
loadptr(p::Ptr{Int}) = unsafe_load(p)
fast(x::Float64) = Core.Intrinsics.add_float_fast(x, x)
ccalls() = ccall(:jl_gc_safepoint, Cvoid, ())
closure(x::Int) = Base.Experimental.@opaque () -> x
vec() = VEC
nested() = DEEP
@eval literal() = $([1, 2])
@eval quoted() = $(QuoteNode(Ref(1)))
notconst() = counter
@eval newrange() = $(Expr(:new, UnitRange{Int}, 5, -5))
@eval newtype(T) = $(Expr(:new, :T))
size1(v::Vector{Int}) = getfield(v, :size)
setsize(v::Vector{Int}) = setfield!(v, :size, (100,))
taskfield(t::Task) = getfield(t, :result)
refname(r::Base.RefValue{Int}) = getfield(r, 1)
substr(s::SubString{String}) = getfield(s, :offset)
Base.@assume_effects :total promise(x::Int) = x + 1
site(x::Int) = Base.@assume_effects :nothrow callee(x)
callpromise(x::Int) = promise(x)
type_of_type(x) = 1
wide(@nospecialize(x::Integer)) = type_of_type(typeof(x))
grows(x::Type{T}, y::Int) where T = grows(Vector{T}, 1)
grows(x::Type{Vector{Vector{Vector{Vector{Int}}}}}, y::Int) = 1
@inline inb(v::Vector{Int}) = @inbounds v[1]
@generated gen(x::Int) = :(x + 1)
ivdep(n::Int) = (s = 0; @simd ivdep for i in 1:n; s += i; end; s)
end
const BP = BadPrograms
const VI = Vector{Int}
const BAD = Any[
    ("A1", BP.overload, Tuple{}), ("A1", BP.latest, Tuple{Int}), ("A1", BP.invoked, Tuple{Int}), ("A1", BP.modify, Tuple{BP.Obj}),
    ("A1", BP.tvar, Tuple{}), ("A1", BP.rt, Tuple{}),
    ("A2", BP.fast, Tuple{Float64}), ("A2", BP.ccalls, Tuple{}), ("A2", BP.closure, Tuple{Int}),
    ("A2", BP.loadptr, Tuple{Ptr{Int}}),
    ("A5", BP.vec, Tuple{}), ("A5", BP.nested, Tuple{}), ("A5", BP.literal, Tuple{}), ("A5", BP.quoted, Tuple{}), ("A5", BP.notconst, Tuple{}),
    ("A6", BP.newrange, Tuple{}),
    ("A7", BP.size1, Tuple{VI}), ("A7", BP.setsize, Tuple{VI}), ("A7", BP.taskfield, Tuple{Task}), ("A7", BP.refname, Tuple{Base.RefValue{Int}}),
    ("A7", BP.substr, Tuple{SubString{String}}),
    ("A8", BP.promise, Tuple{Int}), ("A8", BP.site, Tuple{Int}), ("A8", BP.callpromise, Tuple{Int}), ("A8", BP.inb, Tuple{VI}), ("A8", BP.gen, Tuple{Int}),
    ("A8", BP.ivdep, Tuple{Int}), ("A12", BP.wide, Tuple{Int}), ("A12", BP.grows, Tuple{Type{Int},Int})]

# What a gate with holes would pass on is found, by the rule that is for it
ONLY_PARTS || @testset "account: wrong claims" begin
    @testset "$code $f" for (code, f, ts) in BAD
        L = make_ledger(f, ts; lax=true)
        @test L isa BorrowCoreTest.CORE[].Ledger
        L isa String && (println(f, ": ", L); continue)
        @test code in acodes(audit(L))
    end
end

# Single statements, as inference would leave them behind or as nobody would ever make them
ONLY_PARTS || @testset "account: statements" begin
    BC = BorrowCoreTest.CORE[]
    L = make_ledger(AP.sym, Tuple{AP.Obj})
    A, S, G = Core.Argument, Core.SSAValue, GlobalRef
    function look(@nospecialize(stmt), @nospecialize(T), kind::UInt8, argtypes...; n::Int=0, flag::UInt32=UInt32(0))
        fn = small_fn(Any[stmt], Any[T]; argtypes=Any[argtypes...], flags=[flag])
        w = BC.AccountWalk(Base.get_world_counter(), L)
        ts = n == 0 ? [BC.Ticket(1, kind)] : [BC.Ticket(1, k, kind, 0, L.entry) for k in 1:n]
        BC.account_constants!(w, fn.ir, 1, stmt)
        BC.account_statement!(w, fn, fn.ir, 1, stmt, ts)
        return acodes(w.found)
    end
    F, B, I = BC.T_FORM, BC.T_BUILTIN, BC.T_INTRINSIC
    call(xs...) = Expr(:call, xs...)
    @test look(call(typeof, A(1)), DataType, B, Int) == []
    @test look(call(typeof, A(1)), DataType, F, Int) == ["A2"]
    @test look(call(typeof, G(BP, :VEC)), DataType, B) == ["A5"]
    @test look(call(typeof, G(BP, :counter)), DataType, B) == ["A5"]
    @test look(call(typeof, [1]), DataType, B) == ["A5"]
    @test look(call(typeof, QuoteNode(ArgumentError("a"))), DataType, B) == ["A5"]
    @test look(call(typeof, A(1)), Core.Const(BP.DEEP), B, Int) == ["A5"]
    @test look(call(typeof, A(1)), Core.Const(ArgumentError("a")), B, Int) == []
    @test look(Core.PhiNode(Int32[1], Any[[1]]), VI, F) == ["A5"]
    @test look(Core.PiNode([1], VI), VI, F) == ["A5"]
    @test look(Core.ReturnNode([1]), Any, F) == ["A5"]
    @test look(Core.UpsilonNode([1]), VI, F) == ["A5"]
    @test look([1], VI, F) == ["A2", "A5"]
    @test look(Core.GotoIfNot(G(BP, :counter), 1), Any, F) == ["A5"]
    # types of which it is not known which one they are
    for T in (Type{Int}, Tuple{Type{Int}}, Union{Int,Type{Int}})
        @test look(call(typeof, A(1)), DataType, B, T) == ["A1"]
        @test "A6" in look(Expr(:new, G(AP, :Obj), A(1)), AP.Obj, F, T)
    end
    @test look(call(typeof, A(1)), DataType, B, Core.TypeEgal{Int}) == [] && look(call(typeof, A(1)), DataType, B, DataType) == []
    # operands that do not exist
    @test look(S(9), Any, F) == ["A2"] && look(A(9), Any, F) == ["A2"]
    @test look(Core.PiNode(Expr(:copyast), Int), Int, F) == ["A2"]
    # forms
    @test look(nothing, Nothing, F) == [] && look(1, Int, F) == [] && look("a", String, F) == [] && look(QuoteNode(:a), Symbol, F) == []
    @test look(Core.SlotNumber(1), Any, F) == ["A2"] && look(Core.NewvarNode(Core.SlotNumber(1)), Any, F) == ["A2"] && look(LineNumberNode(1), Any, F) == ["A2"]
    P(xs...) = Expr(:static_parameter, xs...)
    @test look(P(1), Any, F) == [] && look(P(2), Any, F) == ["A2"] && look(P(0), Any, F) == ["A2"] && look(P(), Any, F) == ["A2"] && look(P(1, 1), Any, F) == ["A2"]
    @test look(Expr(:isdefined, P(1)), Bool, F) == [] && look(Expr(:isdefined, P(1)), Core.Const(true), F) == []
    for x in (Expr(:isdefined, P(2)), Expr(:isdefined, P()), Expr(:isdefined, P(1), true), Expr(:isdefined, P(1), P(1)), Expr(:isdefined), Expr(:isdefined, :x), Expr(:isdefined, A(1)),
              Expr(:isdefined, G(BP, :VEC)))
        @test "A2" in look(x, Bool, F, Int)
    end
    @test look(Expr(:isdefined, P(1)), Any, F) == ["A2"] && look(Expr(:isdefined, P(1)), Int, F) == ["A2"]
    # globals of modules
    field_of(m, x, T, kind=F, ts...) = look(call(getproperty, m, x), T, kind, ts...)
    @test field_of(BP, QuoteNode(:DEEP_TEXT), String) == [] && field_of(G(Main, :Base), QuoteNode(:Iterators), Module) == [] && look(call(getglobal, BP, QuoteNode(:DEEP_TEXT)), Core.Const(BP.DEEP_TEXT), B) == []
    @test field_of(BP, QuoteNode(:VEC), Any) == ["A5"] && field_of(BP, QuoteNode(:counter), Any) == ["A5"] && field_of(BP, QuoteNode(:no_such_name), Any) == ["A5"]
    @test field_of(BP, QuoteNode(:DEEP_TEXT), String, B) == ["A2"] && field_of(A(1), QuoteNode(:VEC), Any, F, Module) != [] && field_of(BP, A(1), Any, F, Symbol) != []
    @test "A5" in look(call(typeof, BP), DataType, B) && "A5" in look(call(tuple, G(Main, :Base)), Any, B) && "A5" in look(Core.ReturnNode(BP), Any, F) && "A5" in look(Core.PiNode(QuoteNode(BP), Module), Module, F)
    @test "A5" in look(Core.PhiNode(Int32[1], Any[BP]), Module, F) && "A5" in look(Expr(:new, BP.Obj, BP), BP.Obj, F) && "A5" in look(QuoteNode(BP), Module, F) && "A5" in look(BP, Module, F)
    @test "A5" in look(call(getproperty, BP, QuoteNode(BP)), Any, F) && "A5" in look(call(===, BP, BP), Bool, B)
    @test look(Core.EnterNode(1), Any, F) == [] && look(Core.EnterNode(1, 1), Any, F) == ["A2"]
    @test look(Expr(:loopinfo, Symbol("julia.simdloop"), nothing), Any, F) == [] && look(Expr(:loopinfo, Symbol("julia.simdloop"), Symbol("julia.ivdep")), Any, F) == ["A8"]
    @test look(Expr(:meta, :inline), Any, F) == [] && look(Expr(:meta, :purity, true), Any, F) == ["A8"] && look(Expr(:meta, Expr(:purity, true)), Any, F) == ["A8"]
    for head in (:invoke, :foreigncall, :cfunction, :new_opaque_closure, :inbounds, :copyast, :latestworld, :foreignglobal, :gc_preserve_begin, :gc_preserve_end,
                 :isdefined, :(=), :method, :no_such_thing)
        @test look(Expr(head), Any, F) == ["A2"]
    end
    # new objects
    # (an object of the program only in a constructor, see account_parts.jl)
    @test look(Expr(:new, BP.Obj, 1), BP.Obj, F) == ["A6"] && look(Expr(:new, Tuple{Int}, 1), Tuple{Int}, F) == []
    @test look(Expr(:new, A(1)), Any, F, DataType) == ["A6"] && look(Expr(:new, Pair, 1, 1), Any, F) == ["A6"] && look(Expr(:new), Any, F) == ["A6"]
    @test look(Expr(:new, Base.RefValue{Int}, 1), Base.RefValue{Int}, F) == ["A6"] && look(Expr(:splatnew, UnitRange{Int}, (1, 2)), UnitRange{Int}, F) == ["A6"]
    # calls
    @test look(call(BP.callee, 1), Int, BC.T_BODY; n=1, flag=C.IR_FLAG_INBOUNDS) == ["A1", "A8"]
    @test look(call(Core._apply_iterate, iterate, tuple, A(1)), Any, B, VI) == ["A1"]
    @test look(call(Core._apply_iterate, iterate, tuple, A(1)), Any, B, Tuple{Vararg{Int}}) == ["A1"]
    @test look(call(Core._apply_iterate, first, tuple, A(1)), Any, B, Tuple{Int}) == ["A1"]
    @test look(call(Core._apply_iterate, iterate, tuple, A(1)), Any, B, Tuple{Int}) == []
    @test look(call(getglobal, A(1), QuoteNode(:VEC)), Any, B, Module) == ["A5"]
    @test look(call(getglobal, BP, QuoteNode(:VEC)), Core.Const(BP.VEC), B) == ["A5"]
    @test look(call(BP.callee, ntuple(A, 5)...), Any, BC.T_BODY, ntuple(_ -> Union{Int8,Int16}, 5)...; n=1) == ["A1"]
    @test look(call(BP.g, A(1)), Any, BC.T_BODY, Any; n=1) == ["A1"]
    @test look(call(BP.callee, "a"), Union{}, BC.T_BODY; n=1) == ["A1"]
    @test look(call(A(1), A(2)), Any, BC.T_BODY, Union{typeof(typeof),typeof(sin)}, Int; n=2) == ["A1"]
    @test look(call(A(1), 1), Any, BC.T_BODY, Any; n=1) == ["A1"]
    @test look(call(Core.Intrinsics.add_int, 1, 2), Int, I) == [] && look(call(Core.Intrinsics.add_int, 1, 2), Int, B) == ["A2"]
    @test look(call(Core.Intrinsics.pointerref, A(1), 1, 1), Int, I, Ptr{Int}) == ["A2"]
    @test look(call(!==, A(1), A(2)), Bool, F, Any, Any) == ["A1"]        # `BadPrograms` has a method that this could call
    @test look(call(!==, A(1), nothing), Bool, F, Int) == [] && look(call(>:, A(1), Int), Bool, F, DataType) == []
    # fields
    field(xs...) = look(call(getfield, A(1), xs[2:end]...), Any, B, xs[1])
    @test field(BP.Obj, QuoteNode(:x)) == [] && field(Tuple{Int}, 1) == [] && field(Base.RefValue{Int}, QuoteNode(:x)) == [] && field(Core.Box, QuoteNode(:contents)) == []
    @test field(BP.Obj) == ["A7"] && field(Any, QuoteNode(:x)) == ["A7"] && field(Union{Int,Vector}, QuoteNode(:x)) == ["A7"]
    @test field(VI, QuoteNode(:ref)) == ["A7"] && field(Memory{Int}, QuoteNode(:length)) == ["A7"] && field(MemoryRef{Int}, QuoteNode(:mem)) == ["A7"]
    @test field(typeof(view([1], 1:1)), QuoteNode(:parent)) == ["A7"] && field(Module, QuoteNode(:VEC)) == ["A7"] && field(Union{BP.Obj,Task}, QuoteNode(:x)) == ["A7"]
    @test look(call(setfield!, A(1), QuoteNode(:re), 1.0), Any, B, ComplexF64) == ["A7"]
end

"The table of stage 1, with one row changed"
function with_row(BC::Module, id::Int; kw...)
    t = stage1_table()
    kw = Dict{Symbol,Any}(kw)
    rows = BC.Row[r.id == id ? BC.Row(Any[get(kw, k, getfield(r, k)) for k in fieldnames(BC.Row)]...) : r for r in t.rows]
    return BC.RowTable(rows, t.makers, t.needs)
end
with_table(BC::Module, L, table) = (M = copy_ledger(L); N = BC.Ledger(L.world, L.entry, table); append!(N.order, M.order); merge!(N.fns, M.fns); append!(N.cfns, M.cfns); N)

module MoreMethods
kind(x) = 1
kind(x::Int) = 2
calls(x::Int) = kind(x)
two(x::Union{Int,Char}) = kind(x)
arg(v::Vector{Int}, i::Int) = v[i]
range(n::Int) = 1:n
end
const MM = MoreMethods

ONLY_PARTS || @testset "account: ledgers and tables" begin
    BC = BorrowCoreTest.CORE[]
    codes(L, args...) = acodes(audit(L, args...))
    L = make_ledger(MM.arg, Tuple{VI,Int})
    @test codes(L) == []
    # the ledger of another program or world
    @test codes(L, instance(MM.calls, Tuple{Int})) == ["A2"]
    @test codes(L, L.entry.mi, L.world - 1) == ["A2"]
    # refusals and violations are never overlooked
    M = copy_ledger(L); push!(M.order[1].refusals, BC.refusal(1, :form)); @test codes(M) == ["A2"]
    M = copy_ledger(L); push!(M.cfns[1].violations, BC.Violation(:bounds, "", 1, 0)); @test codes(M) == ["A2"]
    # the code of a body is another one, or there is none
    P = make_ledger(MM.two, Tuple{Union{Int,Char}})
    @test codes(P) == [] && length(P.order) == 3
    M = copy_ledger(P); M.order[2].ir = M.order[1].ir; @test "A2" in codes(M)
    M = copy_ledger(P); M.order[2].ir = nothing; @test codes(M) == ["A2"]
    M = copy_ledger(L); M.order[1].ir = copy(M.order[1].ir); @test codes(M) == []
    ir = M.order[1].ir; k = findfirst(i -> ir.stmts[i][:stmt] isa Core.ReturnNode, 1:length(ir.stmts))
    ir.stmts.stmt[k] = Core.ReturnNode(1); @test codes(M) == ["A13", "A2"]
    M = copy_ledger(L); ir = M.order[1].ir = copy(M.order[1].ir); ir.stmts.type[k - 1] = Any; @test codes(M) == ["A2"]
    M = copy_ledger(L); M.order[1].ir = copy(M.order[1].ir); push!(M.order[1].ir.cfg.blocks[1].succs, 1); @test codes(M) == ["A2"]
    # a body that nobody calls, one that is missing, and lists that do not agree
    M = copy_ledger(L); key = BC.FnKey(instance(MM.calls, Tuple{Int}))
    BC.add_fn!(M, key, BC.infer_ir(BC.KernelInterpreter(L.world), key)); @test codes(M) == ["A2"]
    M = copy_ledger(P); delete!(M.fns, M.order[3].key); @test codes(M) == ["A2"]
    M = copy_ledger(P); delete!(M.fns, M.order[3].key); pop!(M.order); @test codes(M) == ["A1"]
    M = copy_ledger(L); M.fns[P.entry] = P.order[1]; @test codes(M) == ["A2"]
    M = copy_ledger(L); f = BC.KFn(key, 7, L.order[1].ir); push!(M.order, f); M.fns[key] = f; @test codes(M) == ["A2"]
    M = copy_ledger(P); f = BC.KFn(M.order[3].key, 2, M.order[3].ir); append!(f.tickets, M.order[3].tickets); f.cfn = M.order[3].cfn
    M.order[3] = f; M.fns[f.key] = f; @test codes(M) == ["A2"]
    # the entry point is another one in one place
    for (entry, first) in ((P.entry, L), (L.entry, P))
        M = BC.Ledger(L.world, entry, L.table); g = copy_ledger(first)
        append!(M.order, g.order); merge!(M.fns, g.fns); append!(M.cfns, g.cfns)
        @test codes(M, L.entry.mi) == ["A2"]
    end
    # an exception in the audit is not a yes
    M = copy_ledger(L); resize!(M.order, 2); M.fns[key] = P.order[1]; @test codes(M) == ["A2"]
    # not translated
    M = copy_ledger(L); M.order[1].cfn = nothing; @test codes(M) == ["A9"]
    # a less special method, as `invoke` would call it
    Q = make_ledger(MM.calls, Tuple{Int})
    general = which(MM.kind, (Char,))
    key = BC.FnKey(C.specialize_method(general, Tuple{typeof(MM.kind),Int}, Core.svec()))
    M = copy_ledger(Q)
    BC.add_fn!(M, key, BC.infer_ir(BC.KernelInterpreter(L.world), key))
    j = findfirst(t -> t.callee !== nothing, M.order[1].tickets); t = M.order[1].tickets[j]
    M.order[1].tickets[j] = BC.Ticket(t.idx, t.n, t.kind, t.id, key)
    @test "A1" in codes(M)

    # rows. Row 3 is `getindex(::Array, ::Int)`
    row = only(r for r in stage1_table().rows if r.id == 3)
    user = which(MM.kind, (Int,))
    @test codes(with_table(BC, L, with_row(BC, 3))) == []
    @test codes(with_table(BC, L, with_row(BC, 3; types=Tuple{typeof(getindex),Vector{Char},Int}))) == ["A3"]
    @test codes(with_table(BC, L, with_row(BC, 3; method=which(axes, (VI,))))) == ["A3"]
    @test codes(with_table(BC, L, with_row(BC, 3; below=vcat(row.below, user)))) == ["A3"]
    @test codes(with_table(BC, L, with_row(BC, 3; below=Method[]))) == ["A4"]
    needed = [codes(with_table(BC, L, with_row(BC, 3; below=filter(!=(m), row.below)))) for m in row.below]
    @test all(in(([], ["A4"])), needed) && count(==(["A4"]), needed) >= 5
    # a row for a method of the user, and code in rows that cannot be followed
    @testset "row $f" for (f, ts) in ((MM.kind, Tuple{Int}), (BP.latest, Tuple{Int}), (BP.invoked, Tuple{Int}), (BP.modify, Tuple{BP.Obj}), (BP.splat, Tuple{VI}),
                                      (BP.closure, Tuple{Int}), (BP.wide, Tuple{Ref{Any}}), (BP.ccalls, Tuple{}))
        mi = instance(f, ts)
        stored = BC.ACCOUNT_METHODS
        n = length(stored)
        make(; kw...) = BC.mkrow(99, mi.def, mi.specTypes, BC.L_CALL, ntuple(_ -> :value, Int(mi.def.nargs) - 1), :static; kw...)
        look(r) = (w = BC.AccountWalk(Base.get_world_counter(), L); BC.account_row(w, r, mi))
        @test startswith(look(make()), "A3")
        push!(stored, mi.def)       # as if it were a method of Base
        if f !== MM.kind
            @test startswith(look(make()), "A4")
            if f === BP.ccalls
                ir = BC.infer_ir(BC.KernelInterpreter(L.world), BC.FnKey(mi))
                name = only(string(ir.stmts[i][:stmt].args[1]) for i in 1:length(ir.stmts) if Meta.isexpr(ir.stmts[i][:stmt], :foreigncall))
                @test look(make(; foreign=[(name, false)])) == ""
                @test startswith(look(make(; foreign=[(name, true)])), "A4")
                @test startswith(look(make(; foreign=[("other", false)])), "A4")
            end
        else
            @test look(make()) == ""
        end
        resize!(stored, n)
    end
    # calls in rows that are not known at all
    for (f, ts, text) in ((BP.dynamic, Tuple{Any}, "something that is not known"), (BP.many, Tuple{Any}, "too many methods"),
                          (BP.builtins, Tuple{Union{typeof(typeof),typeof(nfields)}}, "something that is not known"), (BP.cfun, Tuple{}, "a function for C"))
        mi = instance(f, ts)
        r = BC.mkrow(99, mi.def, mi.specTypes, BC.L_CALL, ntuple(_ -> :value, Int(mi.def.nargs) - 1), :static)
        push!(BC.ACCOUNT_METHODS, mi.def)
        @test occursin(text, BC.account_row(BC.AccountWalk(Base.get_world_counter(), L), r, mi))
        pop!(BC.ACCOUNT_METHODS)
    end
    # the maker of ranges
    R = make_ledger(MM.range, Tuple{Int})
    @test codes(R) == []
    t1 = stage1_table()
    makers(f) = BC.RowTable(t1.rows, BC.Maker[f(m) for m in t1.makers], t1.needs)
    @test codes(with_table(BC, R, makers(m -> m.id == 31 ? BC.Maker(31, m.method, Tuple{Type{UnitRange{Int8}},Int8,Int8}, m.makes, "") : m))) == ["A6"]
    @test codes(with_table(BC, R, makers(m -> m.id == 31 ? BC.Maker(31, m.method, m.types, Complex.body.name, "") : m))) == ["A6"]
    @test codes(with_table(BC, R, makers(m -> m.id == 31 ? BC.Maker(31, user, m.types, m.makes, "") : m))) == ["A6"]
    M = copy_ledger(R); foreach(fn -> fn.maker = 0, M.order); @test codes(M) == ["A6"]
end

# The audit has its own kinds. They have to agree with those that decide which values have a variable
ONLY_PARTS || @testset "account: kinds" begin
    BC = BorrowCoreTest.CORE[]
    ts = Any[Any, Int, Ptr{Int}, String, Symbol, Module, Type, Type{Int}, DataType, Union{Int,String}, Union{Int,VI}, Vector, VI, Memory{Int}, Core.SimpleVector, Method, Task,
             Tuple{}, Tuple{Int}, Tuple{Any}, Tuple{Vararg{Int}}, Pair{Int,VI}, Pair{Int,String}, Base.RefValue{Int}, Core.Box, Threads.Atomic{Int}, BP.S, BP.Obj, BP.Holder,
             typeof(sin), typeof(getfield), Core.IntrinsicFunction, Nothing, Missing, UnitRange{Int}, ArgumentError, ErrorException, AP.Node, Union{}, ComplexF64, Core.TypeName]
    for mod in (Base, Core), n in names(mod; all=true)
        isdefined(mod, n) && getglobal(mod, n) isa DataType && push!(ts, getglobal(mod, n))
    end
    @test Any[t for t in ts if BC.account_tracked(t) != (BC.kind(t) === BC.K_TRACKED)] == []
    @test length(ts) > 500
end

"--no-parts" in ARGS || include("account_parts.jl")

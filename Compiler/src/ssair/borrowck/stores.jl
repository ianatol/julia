# References that are stored in a loop. When a reference is stored in an object, the collector may have to be told (a write barrier). LLVM's pass `JuliaLICM` moves this in front of a loop if object
# and reference are the same in each round, and that is wrong in two ways: a collection in the loop, before the store, makes the barrier useless, so that the reference is freed while it is in
# use, and if the store is not reached, then the object need not exist. The checker cannot see what LLVM will do. So it refuses each store that can be in a loop, unless the object or the
# reference is surely another one in each round, because it was created in the same round. A loop of a caller counts too, as the code can be inlined there, and so does recursion.
#
# This runs after `solve!`, since it asks which calls return something new. It only adds refusals.

const LOOP_STORE = "a reference is stored in a loop, and the compiler can tell the garbage collector too early. Neither the object nor what is stored in it was created in the same round of the loop"

struct StoreWalk
    ledger::Ledger
    loops::Vector{Vector{BitSet}}               # for each body its loops: the numbers of their basic blocks
    odd::BitSet                                 # bodies with a loop that has more than one entry
    cyclic::BitSet                              # bodies that call themselves, also through others
    looped::BitSet                              # bodies that can run in a loop of a caller, or more than once by recursion
    callers::Vector{Vector{Tuple{Int,Int}}}     # for each body: the calls of it, as body and statement
    seen::Vector{Vector{Tuple{Int,Int}}}        # for each body the pairs of arguments that were looked at in all callers
end

function loop_stores!(L::Ledger)
    n = length(L.order)
    w = StoreWalk(L, Vector{BitSet}[], BitSet(), BitSet(), BitSet(), all_callers(L), Vector{Tuple{Int,Int}}[Tuple{Int,Int}[] for _ = 1:n])
    for i = 1:n
        push!(w.loops, loops_of!(w, i, L.order[i].ir::IRCode))
    end
    for i = 1:n
        reaches_itself(w, i) && (push!(w.cyclic, i); push!(w.looped, i))
        for (j, idx) in w.callers[i]
            is_in_loop(w, j, idx) && push!(w.looped, i)
        end
    end
    changed = true
    while changed
        changed = false
        for i = 1:n
            i in w.looped && continue
            for (j, _) in w.callers[i]
                j in w.looped && (push!(w.looped, i); changed = true)
            end
        end
    end
    for i = 1:n
        stores_of_body!(w, i)
    end
    return L
end

# One entry for each jump back: the blocks from which it can be reached without going through its target. If a target has several of them, LLVM may make several loops of it
function loops_of!(w::StoreWalk, number::Int, ir::IRCode)
    blocks = ir.cfg.blocks
    # the blocks that each one can only be reached through
    all_ = BitSet(1:length(blocks))
    dom = BitSet[b == 1 ? BitSet(1) : copy(all_) for b = 1:length(blocks)]
    changed = true
    while changed
        changed = false
        for b = 2:length(blocks)
            d = copy(all_)
            for p in blocks[b].preds
                p == 0 || intersect!(d, dom[p])
            end
            push!(d, b)
            d == dom[b] || (dom[b] = d; changed = true)
        end
    end
    loops = BitSet[]
    for t = 1:length(blocks), h in blocks[t].succs
        h in dom[t] || (h <= t && push!(w.odd, number); continue)
        body, todo = BitSet(h), Int[t]
        while !isempty(todo)
            b = pop!(todo)
            b in body && continue
            push!(body, b)
            for p in blocks[b].preds
                p == 0 || push!(todo, p)
            end
        end
        push!(loops, body)
    end
    return loops
end
block_of(ir::IRCode, idx::Int) = Compiler.block_for_inst(ir, idx)
function is_in_loop(w::StoreWalk, number::Int, idx::Int)
    number in w.odd && return true
    b = block_of(w.ledger.order[number].ir::IRCode, idx)
    for l in w.loops[number]
        b in l && return true
    end
    return false
end
function reaches_itself(w::StoreWalk, number::Int)
    seen, todo = BitSet(), Int[number]
    while !isempty(todo)
        for (j, _) in w.callers[pop!(todo)]
            j == number && return true
            j in seen || (push!(seen, j); push!(todo, j))
        end
    end
    return false
end

# All stores of one body, also those in audited and trusted methods that it calls
function stores_of_body!(w::StoreWalk, number::Int)
    fn = w.ledger.order[number]
    ir = fn.ir::IRCode
    for t in fn.tickets
        idx = Int(t.idx)
        t.kind === T_BUILTIN || t.kind === T_ROW || t.kind === T_TRUSTED || continue
        ops = call_operands(ir, ir.stmts[idx][:stmt]::Expr, true)::Vector{Operand}
        if t.kind === T_BUILTIN
            # (this is the only builtin function of the accepted language that stores something)
            singleton_type(ops[1].type) === setfield! || continue
            F = type_of_field(ops[2].type, ops[3].type)
            is_plain_inside(F) || needs_no_barrier(ops[4].type) || store!(w, number, idx, ops[2], ops[4])
            continue
        end
        r = t.kind === T_ROW ? find_row(w.ledger, Int(t.id))::Row : nothing
        for i = 1:length(ops), k = 1:length(ops)
            (i == k || is_plain_inside(widenconst(ops[i].type))) && continue
            # what a trusted method does with its arguments is only known by its signature, which has no modes for what is not tracked. So nothing is asked
            r === nothing || row_mode(r, i) === MODE_M || row_mode(r, i) === MODE_V || continue
            r === nothing && kind(ops[i].type) !== K_TRACKED && continue
            needs_no_barrier(ops[k].type) && continue
            # (a number can be in the group of the array that it is stored in, as the row is for all types of elements)
            linked = r !== nothing && row_group(r, i) != 0 && row_group(r, i) == row_group(r, k) && !is_plain_inside(widenconst(ops[k].type))
            linked || has_place_for(ops[i].type, ops[k].type) || continue
            store!(w, number, idx, ops[i], ops[k])
        end
    end
    return nothing
end

# Objects without fields, symbols and a `Bool` are always there, and the compiler makes no barrier for them
function needs_no_barrier(@nospecialize(t))
    t isa TypeofVararg && return false
    t = widenconst(t)
    return t === Union{} || t === Bool || t === Symbol || t isa DataType && Base.issingletontype(t)
end
# Is a value of this type stored without any reference, where a field or an element has this type?
function is_plain_inside(@nospecialize(t))
    Base.allocatedinline(t) || return false
    t isa Union && return is_plain_inside(t.a) && is_plain_inside(t.b)
    return isconcretetype(t) && isbitstype(t)
end
function type_of_field(@nospecialize(object), @nospecialize(name))
    T = widenconst(object)
    T isa DataType && isconcretetype(T) && name isa Const || return Any
    i = field_number(T, name.val)
    return i == 0 ? Any : fieldtype(T, i)
end
# Can an object of the type `T` refer to the value `V`, or to something in it? The fields and elements of what it refers to are asked too
function has_place_for(@nospecialize(T), @nospecialize(V), seen::Vector{Any}=Any[])
    T, V = widenconst(T), widenconst(V)
    T isa Union && return has_place_for(T.a, V, seen) || has_place_for(T.b, V, seen)
    T isa DataType && isconcretetype(T) && length(seen) < 20 || return true
    for s in seen
        s === T && return false
    end
    push!(seen, T)
    plain = isconcretetype(V) && isbitstype(V)
    if T <: GenericMemory || T <: GenericMemoryRef
        E = eltype(T)
        is_plain_inside(E) && return false
        (!plain || Base.allocatedinline(E) || !disjoint(E, V)) && return true
        return has_place_for(E, V, seen)
    end
    T === String || T === Symbol || isbitstype(T) && return false
    for i = 1:fieldcount(T)
        F = fieldtype(T, i)
        is_plain_inside(F) && continue
        # the buffer of an array is no place for anything else
        F <: GenericMemory || F <: GenericMemoryRef || plain && disjoint(F, V) || return true
        has_place_for(F, V, seen) && return true
    end
    return false
end

# The statement `idx` stores `value` in `object`, or calls a method that does. Is one of them another one in each round?
function store!(w::StoreWalk, number::Int, idx::Int, object::Operand, value::Operand)
    is_in_loop(w, number, idx) || number in w.looped || return nothing
    fn = w.ledger.order[number]
    x = object.elt == 0 ? same_value(w, fn, object.x) : nothing
    y = value.elt == 0 ? same_value(w, fn, value.x) : nothing
    number in w.odd || (is_new(w, number, idx, x) || is_new(w, number, idx, y)) && return nothing
    a, b = argument_number(fn, x), argument_number(fn, y)
    # (with recursion, the object that a caller has can be one that it got itself)
    if is_in_loop(w, number, idx) || (a == 0 && b == 0) || number in w.cyclic
        for r in fn.refusals
            r.idx == idx && r.phrase === :loop_store && return nothing
        end
        push!(fn.refusals, refusal(idx, :loop_store))
        return nothing
    end
    # what the callers pass
    (a, b) in w.seen[number] && return nothing
    push!(w.seen[number], (a, b))
    for (j, at) in w.callers[number]
        ops = call_operands(w.ledger.order[j].ir::IRCode, (w.ledger.order[j].ir::IRCode).stmts[at][:stmt], true)::Vector{Operand}
        nothing_ = Operand(nothing, 0, Const(nothing))
        store!(w, j, at, a == 0 ? nothing_ : ops[a], b == 0 ? nothing_ : ops[b])
    end
    return nothing
end
# (the last argument of a method with `args...` is a tuple of what was passed)
function argument_number(fn::KFn, @nospecialize(x))
    x isa Argument || return 0
    m = fn.key.mi.def::Method
    return m.isva && x.n >= m.nargs ? 0 : x.n
end

# Look through statements, and calls of methods such as `convert`, whose result is the same object
function same_value(w::StoreWalk, fn::KFn, @nospecialize(x))
    ir = fn.ir::IRCode
    while x isa SSAValue
        stmt = ir.stmts[x.id][:stmt]
        if stmt isa PiNode
            x = stmt.val
        elseif stmt isa SSAValue || stmt isa Argument
            x = stmt
        else
            i = returned_argument(w, fn, x.id)
            i == 0 && break
            op = (call_operands(ir, stmt, true)::Vector{Operand})[i]
            op.elt == 0 || break
            x = op.x
        end
    end
    return x
end
# The argument that a call returns, or 0
function returned_argument(w::StoreWalk, fn::KFn, idx::Int)
    found = 0
    for t in fn.tickets
        t.idx == idx || continue
        t.kind === T_BODY || return 0
        callee = w.ledger.fns[t.callee::FnKey]
        ir = callee.ir::IRCode
        for i = 1:length(ir.stmts)
            stmt = ir.stmts[i][:stmt]
            stmt isa ReturnNode && Core.isdefined(stmt, :val) || continue
            x = stmt.val
            while x isa SSAValue && ir.stmts[x.id][:stmt] isa PiNode
                x = (ir.stmts[x.id][:stmt]::PiNode).val
            end
            k = argument_number(callee, x)
            k != 0 && (found == 0 || found == k) || return 0
            found = k
        end
    end
    return found
end

# Was this value created after the last start of each loop in which the statement `idx` is, and in this call of the method?
function is_new(w::StoreWalk, number::Int, idx::Int, @nospecialize(x), depth::Int=0)
    x isa SSAValue && depth < 10 || return false
    fn = w.ledger.order[number]
    ir = fn.ir::IRCode
    b, d = block_of(ir, idx), block_of(ir, x.id)
    for l in w.loops[number]
        b in l && !(d in l) && return false
    end
    stmt = ir.stmts[x.id][:stmt]
    if stmt isa PhiNode
        for k = 1:length(stmt.values)
            is_new(w, number, idx, same_value(w, fn, stmt.values[k]), depth + 1) || return false
        end
        return true
    end
    R = widenconst(ir.stmts[x.id][:type])
    # (a tuple, or another immutable object, can consist of the same references each time)
    for u in uniontypes(R)
        u isa DataType && isconcretetype(u) && ismutabletype(u) || return false
    end
    isexpr(stmt, :new) && return true
    isexpr(stmt, :call) || return false
    ops = call_operands(ir, stmt, true)
    known = false
    for t in fn.tickets
        t.idx == x.id || continue
        if t.kind === T_BODY
            ret = ((w.ledger.fns[t.callee::FnKey].cfn)::CFn).ret
        elseif t.kind === T_ROW
            ret = Int((find_row(w.ledger, Int(t.id))::Row).ret)
        else
            return false
        end
        # If it is not new, then it is an argument or is reached from one. So it is also new if no argument can lead to an object of this type
        ret == RET_NEW || ret > 0 && ops !== nothing && !can_lead_to(ops, R) || return false
        known = true
    end
    return known
end
function can_lead_to(ops::Vector{Operand}, @nospecialize(R))
    seen, todo = IdSet{Any}(), Any[widenconst(o.type) for o in ops]
    while !isempty(todo)
        T = pop!(todo)
        if T isa Union
            push!(todo, T.a, T.b)
            continue
        end
        T in seen && continue
        push!(seen, T)
        (T === String || T === Symbol || T === Union{} || T isa DataType && Base.issingletontype(T)) && continue
        T isa Type && T <: Type && continue
        T isa DataType && isconcretetype(T) && length(seen) < 30 || return true
        disjoint(T, R) || return true
        T <: GenericMemory || T <: GenericMemoryRef ? push!(todo, eltype(T)) : append!(todo, fieldtypes(T))
    end
    return false
end

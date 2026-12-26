# Regions, signatures and usable variables. The rules (R1 to R10) are in interface.md.
#
# Only operations, signatures and the names in messages are looked at here, never the code. Nothing depends on this file for a yes:
# `verify` tests the result with the same rules.

##############
# Regions    #
##############

mutable struct Solver
    const c::CFn
    const first::Vector{Int}    # for the root of each region: the first parameter in it, or 0
    changed::Bool               # did a region change?
    signature::Bool             # did the signature change?
end

function Solver(c::CFn)
    s = Solver(c, zeros(Int, length(c.vars)), false, false)
    for i = 1:length(c.params)
        v = c.params[i]
        v == 0 && continue
        g = c.group[i]
        g == i ? (s.first[v] = i) : (c.vars[v].parent = c.params[g])
    end
    return s
end

function root!(c::CFn, v::Int)
    while true
        p = c.vars[v].parent
        p == v && return v
        q = c.vars[p].parent
        c.vars[v].parent = q
        v = q
    end
end

# May nobody change the signature of this function?
is_fixed(c::CFn) = c.annotated || c.status === :trusted

# Make one region of the regions of two variables, unless this would link two arguments with a signature that somebody wrote.
# `check!` finds these cases later.
function join!(s::Solver, a::Int, b::Int)
    c = s.c
    x, y = root!(c, a), root!(c, b)
    x == y && return nothing
    p, q = s.first[x], s.first[y]
    if p != 0 && q != 0
        is_fixed(c) && return nothing
        q < p && ((x, y, p, q) = (y, x, q, p))
        mode = max(c.mode[p], c.mode[q])
        for i = 1:length(c.params)
            c.group[i] == q && (c.group[i] = p)
            c.group[i] == p && (c.mode[i] = mode)
        end
        c.ret == q && (c.ret = p)
        s.signature = true
    elseif q != 0
        x, y = y, x
    end
    c.vars[y].parent = x
    s.changed = true
    return nothing
end

# The region of `v` has to have at least this mode, if it is one of an argument
function raise!(s::Solver, v::Int, mode::UInt8)
    c = s.c
    is_fixed(c) && return nothing
    g = s.first[root!(c, v)]
    (g == 0 || c.mode[g] >= mode) && return nothing
    for i = 1:length(c.params)
        c.group[i] == g && (c.mode[i] = mode)
    end
    s.signature = true
    return nothing
end

# What one call demands of the caller, and of the callee
function call_regions!(s::Solver, op::Op, solvers::Vector{Solver})
    callee = solvers[op.fn].c
    for i = 1:length(op.args)
        a, g = op.args[i], callee.group[i]
        (a == 0 || g == 0) && continue
        for j = 1:i-1
            callee.group[j] == g && op.args[j] != 0 && join!(s, op.args[j], a)
        end
        callee.ret == g && op.dst != 0 && join!(s, op.dst, a)
        callee.mode[i] >= MODE_M && raise!(s, a, callee.mode[i])
    end
    is_fixed(callee) && return nothing
    # Two parts of one argument that are in one region here: nobody chose to have two parameters for them, so the callee has to do with one region
    for i = length(callee.argtypes)+1:length(op.args), j = length(callee.argtypes)+1:i-1
        callee.origin[i] == callee.origin[j] && callee.group[i] != callee.group[j] || continue
        a, b = op.args[i], op.args[j]
        (a == 0 || b == 0) && continue
        callee.mode[i] === MODE_B && callee.mode[j] === MODE_B && continue
        root!(s.c, a) == root!(s.c, b) && join!(solvers[op.fn], callee.params[i], callee.params[j])
    end
    return nothing
end

# The equalities that the results demand
function result_regions!(s::Solver)
    c = s.c
    c.ret == RET_NONE && return nothing
    v = 0
    for b in c.blocks
        b.term === TERM_RET && b.retv != 0 || continue
        if !is_fixed(c)
            # nobody says where the result comes from, so all of them are in one region
            v == 0 ? (v = b.retv) : join!(s, v, b.retv)
        elseif c.ret > 0
            join!(s, c.params[c.ret], b.retv)
        end
    end
    if !is_fixed(c) && v != 0
        g = s.first[root!(c, v)]
        ret = g == 0 ? RET_NEW : g
        ret == c.ret || (c.ret = ret; s.signature = true)
    end
    return nothing
end

function regions!(s::Solver, solvers::Vector{Solver})
    for b in s.c.blocks, op in b.ops
        k = op.kind
        if k === OP_ALLOC || k === OP_COPY || k === OP_LOAD
            for a in op.args
                join!(s, op.dst, a)
            end
        elseif k === OP_STORE
            join!(s, op.args[1], op.args[2])
            raise!(s, op.args[1], MODE_M)
        elseif k === OP_WRITE
            raise!(s, op.args[1], MODE_M)
        elseif k === OP_RELEASE
            for a in op.args
                raise!(s, a, MODE_V)
            end
        elseif k === OP_CALL
            call_regions!(s, op, solvers)
        end
    end
    result_regions!(s)
    return nothing
end

####################
# Usable variables #
####################

# Remove what is not usable any more after `op` from `U`
function remove!(L::Ledger, c::CFn, op::Op, U::BitSet)
    if op.kind === OP_RELEASE
        for a in op.args
            remove_region!(c, region(c, a), U)
        end
    elseif op.kind === OP_CALL
        callee = L.cfns[op.fn]
        for i = 1:length(op.args)
            op.args[i] != 0 && callee.mode[i] === MODE_V && remove_region!(c, region(c, op.args[i]), U)
        end
    end
    return U
end

function remove_region!(c::CFn, r::Int, U::BitSet)
    for v in copy(U)
        region(c, v) == r && delete!(U, v)
    end
    return U
end

# `usable` of the block `j` can be at most `U`
function meet!(c::CFn, j::Int, U::BitSet, work::BitSet)
    t = c.blocks[j].usable
    n = length(t)
    intersect!(t, U)
    length(t) == n || push!(work, j)
    return nothing
end

function usable!(L::Ledger, c::CFn)
    n = length(c.blocks)
    n == 0 && return nothing
    every = BitSet(1:length(c.vars))
    for b in c.blocks
        empty!(b.usable)
        union!(b.usable, every)
    end
    empty!(c.blocks[1].usable)
    for p in c.params
        p == 0 || push!(c.blocks[1].usable, p)
    end
    work = BitSet(1:n)
    while !isempty(work)
        i = first(work)
        delete!(work, i)
        b = c.blocks[i]
        U = copy(b.usable)
        b.handler == 0 || meet!(c, b.handler, U, work)
        for op in b.ops
            remove!(L, c, op, U)
            b.handler == 0 || meet!(c, b.handler, U, work)
            op.dst == 0 || push!(U, op.dst)
        end
        for j in b.succs
            meet!(c, j, U, work)
        end
    end
    return nothing
end

######################
# Names in messages  #
######################

function argument_name(c::CFn, i::Int)
    m = c.key.mi.def::Method
    j = c.origin[i]
    names = _uncompressed_ir(m).slotnames
    (j <= length(c.argtypes) && j <= length(names)) || return "?"
    s = str(names[j])
    Base.startswith(s, "#") || return s
    return j == 1 ? "the called object" : str("argument ", j - 1)
end

# The variable of the program that got the value of this statement
function assigned_name(c::CFn, ir::IRCode, idx::Int)
    code = _uncompressed_ir(c.key.mi.def::Method)
    3idx - 2 <= length(ir.debuginfo.codelocs) || return ""
    pc = Int(ir.debuginfo.codelocs[3idx-2])
    1 <= pc <= length(code.code) || return ""
    for q = pc:min(pc + 3, length(code.code))
        s = code.code[q]
        isexpr(s, :(=)) && s.args[1] isa SlotNumber && (q == pc || s.args[2] === SSAValue(pc)) || continue
        name = str(code.slotnames[s.args[1].id])
        return Base.startswith(name, "#") ? "" : name
    end
    return ""
end

function variable_name(L::Ledger, c::CFn, v::Int)
    s = c.vars[v].ssa
    s < 0 && return str("`", argument_name(c, -s), "`")
    if s > 0 && c.number <= length(L.order)
        ir = L.order[c.number].ir
        name = ir === nothing || s > length(ir.stmts) ? "" : assigned_name(c, ir, s)
        name == "" || return str("`", name, "`")
    end
    return "a value"
end

callee_name(L::Ledger, op::Op) = str("`", (L.cfns[op.fn].key.mi.def::Method).name, "`")

#############
# The rules #
#############

mutable struct Check
    const L::Ledger
    const c::CFn
    const first::Vector{Int}    # for each region: its first parameter, or 0
    idx::Int
end

function report!(k::Check, rule::Symbol, text::String, other::Int=0)
    for v in k.c.violations
        v.rule === rule && v.idx == k.idx && v.text == text && return nothing
    end
    push!(k.c.violations, Violation(rule, text, k.idx, other))
    return nothing
end

# The operation because of which `v` is not usable at operation `j` of block `i`, or `nothing`. Searches backwards.
function find_removal(L::Ledger, c::CFn, i::Int, j::Int, v::Int)
    preds = Vector{Int}[Int[] for _ = 1:length(c.blocks)]
    for q = 1:length(c.blocks)
        b = c.blocks[q]
        for s in b.succs
            push!(preds[s], q)
        end
        b.handler == 0 || push!(preds[b.handler], q)
    end
    seen = BitSet()
    work = Tuple{Int,Int}[(i, j - 1)]
    while !isempty(work)
        b, q = popfirst!(work)
        ops = c.blocks[b].ops
        q < 0 && (q = length(ops))
        defined = false
        while q >= 1 && !defined
            isempty(remove!(L, c, ops[q], BitSet(v))) && return ops[q]
            defined = ops[q].dst == v
            q -= 1
        end
        defined && continue
        for p in preds[b]
            p in seen && continue
            push!(seen, p)
            push!(work, (p, -1))
        end
    end
    return nothing
end

function not_usable!(k::Check, i::Int, j::Int, v::Int)
    L, c = k.L, k.c
    op = find_removal(L, c, i, j, v)
    name = variable_name(L, c, v)
    op === nothing && return report!(k, :use_after_move, str(name, " may not have a value here"))
    how = op.kind === OP_CALL ? str("was moved to ", callee_name(L, op)) : "was dropped"
    for a in op.args
        if a != 0 && a != v && region(c, a) == region(c, v)
            other = variable_name(L, c, a)
            other == name || other == "a value" || (how = str(how, ", together with ", other, ", which may refer to it"))
            break
        end
    end
    return report!(k, :use_after_move, str(name, " is used after it ", how), op.idx)
end

# The region of `v` has to be one that may be changed (MODE_M) or given away (MODE_V)
function need!(k::Check, v::Int, mode::UInt8, what::String)
    c = k.c
    g = k.first[region(c, v)]
    (g == 0 || c.mode[g] >= mode) && return nothing
    arg = argument_name(c, g)
    return mode === MODE_M ?
        report!(k, :read_only, str(what, " something that `", arg, "` may refer to, which is only borrowed. Declare `", arg, "=:mut`")) :
        report!(k, :not_owned, str(what, " something that `", arg, "` may refer to, which belongs to the caller. Declare `", arg, "=:move`"))
end

# Two variables have to be in one region. They are, unless both belong to arguments whose signature somebody wrote.
function need_same!(k::Check, a::Int, b::Int)
    c = k.c
    x, y = region(c, a), region(c, b)
    x == y && return nothing
    p, q = k.first[x], k.first[y]
    (p == 0 || q == 0) && return report!(k, :signature, "two regions should be one")
    p > q && ((p, q) = (q, p))
    m, n = argument_name(c, p), argument_name(c, q)
    return report!(k, :signature, str("this may link `", m, "` and `", n, "`, but the signature does not say so. Declare `", n, "=into(", m, ")`"))
end

function check_call!(k::Check, op::Op)
    c, callee = k.c, k.L.cfns[op.fn]
    name = callee_name(k.L, op)
    length(op.args) == length(callee.params) || return report!(k, :unsupported, str("the number of arguments of ", name, " is wrong"))
    for i = 1:length(op.args)
        a, g = op.args[i], callee.group[i]
        a == 0 && continue
        g == 0 && (report!(k, :unsupported, str("an argument of ", name, " refers to an object, but the parameter does not")); continue)
        mode = callee.mode[i]
        mode >= MODE_M && need!(k, a, mode, str("the call of ", name, mode === MODE_M ? " may change" : " takes"))
        callee.ret == g && op.dst != 0 && need_same!(k, op.dst, a)
        for j = 1:i-1
            b = op.args[j]
            b == 0 && continue
            if callee.group[j] == g
                need_same!(k, b, a)
            elseif region(c, a) == region(c, b) && !(mode === MODE_B && callee.mode[j] === MODE_B)
                m, n = argument_name(callee, j), argument_name(callee, i)
                report!(k, :aliased_arguments, str("the arguments `", m, "` and `", n, "` of ", name, " may refer to the same object, but `",
                    mode === MODE_B ? m : n, "` is changed or given away"))
            end
        end
    end
    callee.ret == RET_NONE && op.dst != 0 && report!(k, :unsupported, str("the result of ", name, " is not known"))
    return nothing
end

function check_result!(k::Check, v::Int)
    c = k.c
    g = k.first[region(c, v)]
    if c.ret == RET_NONE
        report!(k, :signature, "the function returns something that refers to an object")
    elseif c.ret == RET_NEW
        if g != 0 && c.mode[g] !== MODE_V
            arg = argument_name(c, g)
            report!(k, :signature, str("the result may refer to `", arg, "`, but the signature promises a new object. Declare `ret=:", arg, "`, or return a copy"))
        end
    elseif g != c.ret
        report!(k, :signature, str("the result may not be in the region of `", argument_name(c, c.ret), "`, as the signature says"))
    end
    return nothing
end

function check_function!(L::Ledger, c::CFn, first_::Vector{Int})
    k = Check(L, c, first_, 0)
    for i = 1:length(c.blocks)
        b = c.blocks[i]
        U = copy(b.usable)
        for j = 1:length(b.ops)
            op = b.ops[j]
            k.idx = op.idx
            for a in op.args
                a == 0 || a in U || not_usable!(k, i, j, a)
            end
            kind_ = op.kind
            if kind_ === OP_ALLOC || kind_ === OP_COPY || kind_ === OP_LOAD
                for a in op.args
                    need_same!(k, op.dst, a)
                end
            elseif kind_ === OP_STORE || kind_ === OP_WRITE
                kind_ === OP_STORE && need_same!(k, op.args[1], op.args[2])
                need!(k, op.args[1], MODE_M, "this changes")
            elseif kind_ === OP_RELEASE
                for a in op.args
                    need!(k, a, MODE_V, "this drops")
                end
            elseif kind_ === OP_CALL
                check_call!(k, op)
            elseif kind_ !== OP_READ
                report!(k, :unsupported, "an unknown operation")
            end
            remove!(L, c, op, U)
            op.dst == 0 || push!(U, op.dst)
        end
        if b.term === TERM_RET && b.retv != 0
            k.idx = b.retidx
            b.retv in U || not_usable!(k, i, length(b.ops) + 1, b.retv)
            check_result!(k, b.retv)
        end
    end
    return nothing
end

# Unites regions, finds the signatures that nobody wrote, sets `Block.usable`, and adds violations of the rules to `CFn.violations`
function solve!(L::Ledger)
    n = length(L.cfns)
    solvers = Solver[]
    callers = BitSet[]
    for c in L.cfns
        push!(solvers, Solver(c))
        push!(callers, BitSet())
    end
    for c in L.cfns, b in c.blocks, op in b.ops
        op.kind === OP_CALL && push!(callers[op.fn], c.number)
    end
    # All regions and modes only grow, so this ends, and the order does not matter for the result. Callees usually have higher numbers.
    work = BitSet(1:n)
    while !isempty(work)
        i = last(work)
        delete!(work, i)
        s = solvers[i]
        regions!(s, solvers)
        s.changed && push!(work, i)
        s.changed = false
        for q in work_after!(solvers, i, callers)
            push!(work, q)
        end
    end
    for i = 1:n
        c = L.cfns[i]
        for v = 1:length(c.vars)
            c.vars[v].parent = root!(c, v)
        end
    end
    for c in L.cfns
        usable!(L, c)
    end
    for i = 1:n
        check_function!(L, L.cfns[i], solvers[i].first)
    end
    return L
end

# The functions that have to be looked at again after `regions!` of function `i`: callers of those whose signature changed, and callees
# in which two regions became one
function work_after!(solvers::Vector{Solver}, i::Int, callers::Vector{BitSet})
    r = BitSet()
    todo = BitSet(i)
    for b in solvers[i].c.blocks, op in b.ops
        op.kind === OP_CALL && push!(todo, op.fn)
    end
    for q in todo
        s = solvers[q]
        if s.changed
            push!(r, q)
            s.changed = false
        end
        if s.signature
            union!(r, callers[q])
            push!(r, q)
            s.signature = false
        end
    end
    return r
end

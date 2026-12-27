# A second look at the solution of the solver: the rules of interface.md, tested in one pass for each function. It does not find
# anything out itself: regions, modes and usable variables are claims, and each of them is compared with what the operations need.
# It does not share code with solve.jl or lower.jl. The names S1, R1, C1, ... are those of interface.md.

# Everything. An empty result is one of the conditions for a yes
function verify(L::Ledger)
    try
        rs = Refusal[]
        # the other rules rely on the form
        verify_solution!(rs, L) && append!(rs, verify_links(L))
        return rs
    catch e
        e isa InterruptException && rethrow()
        # `Core.typeof` cannot fail, printing `e` could
        return Refusal[refusal(0, :solution, str("C0 : ", Core.typeof(e)))]
    end
end

function verify_bad!(rs::Vector{Refusal}, idx::Int, rule::String, c::CFn, text::String)
    push!(rs, refusal(0 <= idx <= Int(typemax(Int32)) ? idx : 0, :solution, str(rule, " ", c.name, ": ", text)))
    return rs
end

#########################
# The form (S1 to S7)   #
#########################

# Do the regions, modes and usable variables of `L.cfns` satisfy the rules S and R? This looks at nothing else
function verify_rules(L::Ledger)
    rs = Refusal[]
    verify_solution!(rs, L)
    return rs
end

# Returns if the form is right. The rules R are only tested then
function verify_solution!(rs::Vector{Refusal}, L::Ledger)
    isempty(L.cfns) && (push!(rs, refusal(0, :solution, "S1 : there is no function")); return false)
    regions = Vector{Int}[]
    for i = 1:length(L.cfns)
        c = L.cfns[i]
        push!(regions, verify_regions(c))
        verify_form!(rs, L, c, i, regions[i])
    end
    isempty(rs) || return false
    for i = 1:length(L.cfns)
        verify_function!(rs, L, L.cfns[i], regions[i])
    end
    return true
end

# The root of each variable. 0 if following `parent` leaves the variables, or never ends. Each variable is visited at most twice
function verify_regions(c::CFn)
    n = length(c.vars)
    root = fill(-1, n)      # -1: not seen, -2: on the path that is followed now
    path = Int[]
    for v = 1:n
        empty!(path)
        w = v
        r = 0
        while true
            1 <= w <= n || break
            if root[w] == -2
                break       # a circle
            elseif root[w] != -1
                r = root[w]
                break
            end
            root[w] = -2
            push!(path, w)
            if c.vars[w].parent == w
                r = w
                break
            end
            w = c.vars[w].parent
        end
        for p in path
            root[p] = r
        end
    end
    return root
end

verify_isvar(c::CFn, v::Int) = 1 <= v <= length(c.vars)

# The first rule that is broken ends the test of a function, as the later ones rely on the earlier ones
function verify_form!(rs::Vector{Refusal}, L::Ledger, c::CFn, i::Int, region::Vector{Int})
    trusted = c.status === :trusted
    c.number == i || return verify_bad!(rs, 0, "S1", c, "the number is wrong")
    trusted || c.status === :checked || c.status === :library || return verify_bad!(rs, 0, "S1", c, "unknown status")
    i == 1 && trusted && return verify_bad!(rs, 0, "S1", c, "the entry point is trusted")
    for v = 1:length(region)
        region[v] > 0 || return verify_bad!(rs, 0, "S2", c, str("variable ", v, " has no region"))
    end
    # parameters
    n = length(c.params)
    n == length(c.group) == length(c.mode) == length(c.origin) || return verify_bad!(rs, 0, "S3", c, "the lists of parameters have different lengths")
    seen = BitSet()
    for p = 1:n
        v = c.params[p]
        if v == 0
            c.group[p] == 0 && c.mode[p] === MODE_VALUE || return verify_bad!(rs, 0, "S3", c, str("parameter ", p, " has a group or mode, but no variable"))
            continue
        end
        verify_isvar(c, v) && !(v in seen) || return verify_bad!(rs, 0, "S3", c, str("parameter ", p, " is not a variable of its own"))
        push!(seen, v)
        g = 1
        while c.params[g] == 0 || region[c.params[g]] != region[v]
            g += 1      # ends at `p`, and all parameters before it exist
        end
        mode = c.mode[p]
        c.group[p] == g && mode === c.mode[g] && (mode === MODE_B || mode === MODE_M || mode === MODE_V) ||
            return verify_bad!(rs, 0, "S3", c, str("the group or mode of parameter ", p, " is wrong"))
    end
    ret = c.ret
    ret == RET_NONE || ret == RET_NEW || (1 <= ret <= n && c.group[ret] == ret) || return verify_bad!(rs, 0, "S4", c, "unknown origin of the result")
    # blocks
    trusted == isempty(c.blocks) || return verify_bad!(rs, 0, "S5", c, "blocks of a trusted function, or none")
    nb = length(c.blocks)
    for b in c.blocks
        ok = b.handler == 0 || 2 <= b.handler <= nb
        for s in b.succs
            ok &= 2 <= s <= nb
        end
        if b.term === TERM_GOTO
            ok &= !isempty(b.succs) && b.retv == 0
        elseif b.term === TERM_RET
            ok &= isempty(b.succs) && (b.retv == 0 || verify_isvar(c, b.retv))
        elseif b.term === TERM_THROW
            ok &= isempty(b.succs) && b.retv == 0
        else
            ok = false
        end
        ok || return verify_bad!(rs, b.retidx, "S5", c, "an end or a handler of a block is wrong")
    end
    for b in c.blocks
        for v in b.usable
            verify_isvar(c, v) || return verify_bad!(rs, 0, "S6", c, "a usable variable does not exist")
        end
    end
    trusted || c.blocks[1].usable == seen || return verify_bad!(rs, 0, "S6", c, "not exactly the parameters are usable at the start")
    for b in c.blocks, op in b.ops
        verify_shape(L, c, op) || return verify_bad!(rs, op.idx, "S7", c, "an operation has a wrong shape")
    end
    return rs
end

function verify_shape(L::Ledger, c::CFn, op::Op)
    n = length(op.args)
    k = op.kind
    if k === OP_CALL
        1 <= op.fn <= length(L.cfns) || return false
        op.dst == 0 || verify_isvar(c, op.dst) || return false
        for v in op.args
            v == 0 || verify_isvar(c, v) || return false
        end
        return true
    end
    op.fn == 0 || return false
    for v in op.args
        verify_isvar(c, v) || return false
    end
    if k === OP_ALLOC
        return verify_isvar(c, op.dst)
    elseif k === OP_COPY
        return verify_isvar(c, op.dst) && n >= 1
    elseif k === OP_LOAD
        return verify_isvar(c, op.dst) && n == 1
    elseif k === OP_STORE
        return op.dst == 0 && n == 2
    elseif k === OP_READ || k === OP_WRITE
        return op.dst == 0 && n == 1
    elseif k === OP_RELEASE
        return op.dst == 0 && n >= 1
    end
    return false    # a kind that this file does not know
end

###########################
# The rules (R1 to R10)   #
###########################

function verify_function!(rs::Vector{Refusal}, L::Ledger, c::CFn, region::Vector{Int})
    # the mode of the region of each root. No parameter: owned, as with MODE_V
    mode = fill(MODE_V, length(c.vars))
    for p = 1:length(c.params)
        v = c.params[p]
        v == 0 || (mode[region[v]] = c.mode[p])
    end
    for b in c.blocks
        verify_block!(rs, L, c, region, mode, b)
    end
    return rs
end

verify_writable(mode::Vector{UInt8}, r::Int) = mode[r] === MODE_V || mode[r] === MODE_M

function verify_block!(rs::Vector{Refusal}, L::Ledger, c::CFn, region::Vector{Int}, mode::Vector{UInt8}, b::Block)
    U = copy(b.usable)
    handler = b.handler == 0 ? nothing : c.blocks[b.handler].usable
    handler === nothing || issubset(handler, U) || verify_bad!(rs, 0, "R10", c, "a handler uses what is not usable at the start of a block")
    gone = BitSet()         # the regions that the operation gives away
    for op in b.ops
        k = op.kind
        args = op.args
        for v in args
            v == 0 || v in U || verify_bad!(rs, op.idx, "R1", c, str("variable ", v, " is not usable"))
        end
        empty!(gone)
        if k === OP_ALLOC || k === OP_COPY || k === OP_LOAD
            for v in args
                region[v] == region[op.dst] || verify_bad!(rs, op.idx, "R2", c, str("variables ", v, " and ", op.dst, " are in two regions"))
            end
        elseif k === OP_STORE
            region[args[1]] == region[args[2]] || verify_bad!(rs, op.idx, "R2", c, str("variables ", args[1], " and ", args[2], " are in two regions"))
            verify_writable(mode, region[args[1]]) || verify_bad!(rs, op.idx, "R3", c, str("a store in the borrowed variable ", args[1]))
        elseif k === OP_WRITE
            verify_writable(mode, region[args[1]]) || verify_bad!(rs, op.idx, "R3", c, str("a write to the borrowed variable ", args[1]))
        elseif k === OP_RELEASE
            for v in args
                mode[region[v]] === MODE_V || verify_bad!(rs, op.idx, "R4", c, str("the release of variable ", v, ", which is borrowed"))
                push!(gone, region[v])
            end
        elseif k === OP_CALL
            verify_call!(rs, L, c, region, mode, op, gone)
        elseif k !== OP_READ
            verify_bad!(rs, op.idx, "S7", c, "unknown operation")
        end
        if !isempty(gone)
            for v = 1:length(region)
                region[v] in gone && delete!(U, v)
            end
            # nothing else makes `U` smaller, so this is the only place where the handler has to be compared again
            handler === nothing || issubset(handler, U) || verify_bad!(rs, op.idx, "R10", c, "a handler uses what is given away here")
        end
        op.dst == 0 || push!(U, op.dst)
    end
    if b.term === TERM_RET && b.retv != 0
        v = b.retv
        v in U || verify_bad!(rs, b.retidx, "R1", c, str("the result, variable ", v, ", is not usable"))
        ok = c.ret == RET_NEW ? mode[region[v]] === MODE_V : c.ret == RET_NONE ? false : region[v] == region[c.params[c.ret]]
        ok || verify_bad!(rs, b.retidx, "R8", c, str("the result, variable ", v, ", is not from where the signature says"))
    end
    for s in b.succs
        issubset(c.blocks[s].usable, U) || verify_bad!(rs, b.retidx, "R9", c, str("block ", s, " uses what is not usable at the end of a block before it"))
    end
    return rs
end

function verify_call!(rs::Vector{Refusal}, L::Ledger, c::CFn, region::Vector{Int}, mode::Vector{UInt8}, op::Op, gone::BitSet)
    f = L.cfns[op.fn]
    args = op.args
    n = length(f.params)
    length(args) == n || return verify_bad!(rs, op.idx, "R5", c, str("the number of arguments for ", f.name))
    for i = 1:n
        args[i] == 0 || f.params[i] != 0 || return verify_bad!(rs, op.idx, "R5", c, str("argument ", i, " of ", f.name, " has to be plain"))
    end
    given = fill(0, n)      # for each group of the callee: the region of its arguments in the caller, or 0
    for i = 1:n
        args[i] == 0 && continue
        g = f.group[i]
        r = region[args[i]]
        if given[g] == 0
            given[g] = r
        elseif given[g] != r
            verify_bad!(rs, op.idx, "R6", c, str("arguments ", g, " and ", i, " of ", f.name, " are in two regions"))
        end
        m = f.mode[i]
        m === MODE_M && !verify_writable(mode, r) && verify_bad!(rs, op.idx, "R3", c, str(f.name, " changes argument ", i, ", which is borrowed"))
        if m === MODE_V
            mode[r] === MODE_V || verify_bad!(rs, op.idx, "R4", c, str(f.name, " takes argument ", i, ", which is borrowed"))
            push!(gone, r)
        end
    end
    for i = 1:n, j = 1:(i - 1)
        args[i] == 0 || args[j] == 0 || f.group[i] == f.group[j] || region[args[i]] != region[args[j]] ||
            (f.mode[i] === MODE_B && f.mode[j] === MODE_B) ||
            verify_bad!(rs, op.idx, "R7", c, str("arguments ", j, " and ", i, " of ", f.name, " are in one region"))
    end
    if op.dst != 0
        if f.ret == RET_NONE
            verify_bad!(rs, op.idx, "R6", c, str(f.name, " returns no reference"))
        elseif f.ret != RET_NEW && given[f.ret] != 0 && given[f.ret] != region[op.dst]
            verify_bad!(rs, op.idx, "R6", c, str("the result of ", f.name, " is not in the region of argument ", f.ret))
        end
    end
    return rs
end

###############################
# The connection (C1 to C6)   #
###############################

# A signature, for as many parameters as a call has operands (or a body arguments)
struct VerifySignature
    group::Vector{Int}
    mode::Vector{UInt8}
    ret::Int
    lost::Bool      # the result is said to be in the region of an argument that has none
end

# Do `L.cfns` belong to the bodies, tickets, rows and signatures of `L`, by the rules C?
function verify_links(L::Ledger)
    rs = Refusal[]
    # the rest relies on C1
    nb = length(L.order)
    nb >= 1 && L.order[1].key === L.entry && nb <= length(L.cfns) || return push!(rs, refusal(0, :solution, "C1 : the bodies do not begin with the entry point"))
    for i = 1:length(L.cfns)
        c = L.cfns[i]
        if i > nb
            c.status === :trusted || verify_bad!(rs, 0, "C1", c, "there is no body")
            continue
        end
        fn = L.order[i]
        fn.number == i && fn.cfn === c && fn.key === c.key && fn.ir !== nothing && c.status !== :trusted && c.row == 0 ||
            verify_bad!(rs, 0, "C1", c, "it does not belong to its body")
    end
    isempty(rs) || return rs
    lost = BitSet()
    for i = (nb + 1):length(L.cfns)
        verify_trusted!(rs, L, L.cfns[i], lost)
    end
    for i = 1:nb
        verify_body!(rs, L.cfns[i], L.order[i].ir::IRCode)
        verify_calls!(rs, L, L.order[i], L.cfns[i], lost)
    end
    return rs
end

# The types of the arguments in the signature of an instance, or `nothing` if they are not known
function verify_types(key::FnKey)
    T = key.mi.specTypes
    T isa DataType && T.name === Tuple.name || return nothing
    ts = Any[]
    for t in T.parameters
        t isa Type || return nothing    # `Vararg`
        push!(ts, t)
    end
    return ts
end

function verify_same(a::Vector{Any}, b::Vector{Any})
    length(a) == length(b) || return false
    for i = 1:length(a)
        a[i] isa Type && b[i] isa Type && a[i] == b[i] || return false
    end
    return true
end

function verify_tracked(ts::Vector{Any})
    r = Bool[]
    for t in ts
        push!(r, kind(t) === K_TRACKED)
    end
    return r
end

verify_expects(c::CFn, sig::VerifySignature) = c.group == sig.group && c.mode == sig.mode && c.ret == sig.ret

# C2
function verify_trusted!(rs::Vector{Refusal}, L::Ledger, c::CFn, lost::BitSet)
    m = c.key.mi.def
    ts = verify_types(c.key)
    m isa Method && ts !== nothing && verify_same(ts, c.argtypes) || return verify_bad!(rs, 0, "C2", c, "the types of the arguments are not known")
    tracked = verify_tracked(ts)
    length(c.params) == length(ts) || return verify_bad!(rs, 0, "C2", c, "the number of parameters")
    for i = 1:length(ts)
        (c.params[i] != 0) == tracked[i] && c.origin[i] == i || return verify_bad!(rs, 0, "C2", c, str("parameter ", i, " does not fit its type"))
    end
    if c.row != 0
        r = verify_row(L.table, c.row)
        r !== nothing && (r.lowering === L_CALL || r.lowering === L_MOVE) && r.method === m && c.key.mi.specTypes <: r.types ||
            return verify_bad!(rs, 0, "C2", c, "the row does not fit")
        sig = verify_row_signature(r, tracked)
    else
        meta = own_meta(m)
        meta !== nothing && meta.trusted !== nothing || return verify_bad!(rs, 0, "C2", c, "nothing says that it is trusted")
        sig = verify_own_signature(meta, m, tracked, true)
        verify_modes(meta, m) || return verify_bad!(rs, 0, "C2", c, "a mode for an argument that never has a reference")
    end
    sig isa String && return verify_bad!(rs, 0, "C2", c, sig)
    verify_expects(c, sig) || return verify_bad!(rs, 0, "C2", c, "the signature is not the one that was written")
    sig.lost && push!(lost, c.number)
    return rs
end

function verify_row(table::RowTable, id::Int)
    for r in table.rows
        r.id == id && return r
    end
    return nothing
end

function verify_row_signature(r::Row, tracked::Vector{Bool})
    n = length(tracked)
    group, mode = fill(0, n), fill(MODE_VALUE, n)
    ret = Int(r.ret)
    result = ret == RET_NEW || ret > 0 ? RET_NEW : RET_NONE
    for i = 1:n
        tracked[i] || continue
        mode[i] = row_mode(r, i)
        g = row_group(r, i)
        (mode[i] === MODE_VALUE || g <= 0) && return "the row does not allow a reference here"
        j = 1
        while !(tracked[j] && row_group(r, j) == g)
            j += 1      # ends at `i`
        end
        group[i] = j
        ret == g && (result = j)
    end
    return VerifySignature(group, mode, result, false)
end

# The signature that `@own` states, or what is wrong with it. `tracked` has an entry for each operand of a call of a trusted method, so that several can
# belong to the last slot. For a body it has one for each slot. The result of a body that returns no reference is up to the caller of this.
function verify_own_signature(meta::OwnMeta, m::Method, tracked::Vector{Bool}, trusted::Bool)
    n, ns = length(tracked), length(meta.slots)
    ns >= 1 && length(meta.names) == length(meta.modes) || return "the signature cannot be read"
    (trusted && m.isva ? n >= ns - 1 : n == ns) || return "the number of arguments does not fit"
    has = fill(false, ns)       # does an operand of this slot have a region?
    for i = 1:n
        tracked[i] && (has[min(i, ns)] = true)
    end
    class = Int[i for i = 1:ns] # slots that are one group have the same number
    strong = fill(MODE_B, ns)   # what the signature says about this slot alone
    origin = :fresh
    seen = BitSet()             # slots with a mode. 0 is the result
    joins = Tuple{Int,Int}[]
    for k = 1:length(meta.names)
        name, mode = meta.names[k], meta.modes[k]
        s = name === :ret ? 0 : verify_slot(meta, name)
        s >= 0 || return str("`", name, "` is not the name of exactly one argument")
        s in seen && return str("`", name, "` is there twice")
        push!(seen, s)
        if s == 0
            origin = mode
        elseif mode === :mut
            strong[s] = MODE_M
        elseif mode === :move
            strong[s] = MODE_V
        elseif mode !== :borrow
            text = str(mode)
            Base.startswith(text, "into ") || return str("unknown mode `", mode, "`")
            t = verify_slot(meta, Base.Symbol(Base.SubString(text, 6)))
            t >= 1 || return str("unknown mode `", mode, "`")
            push!(joins, (s, t))
        end
    end
    for (s, t) in joins
        has[s] || continue
        has[t] || return str("`", meta.slots[s], "` goes into an argument without a reference")
        strong[s] = max(strong[s], MODE_M)
        a, b = class[s], class[t]
        for i = 1:ns
            class[i] == b && (class[i] = a)
        end
    end
    group, mode = fill(0, n), fill(MODE_VALUE, n)
    for i = 1:n
        tracked[i] || continue
        a = class[min(i, ns)]
        for s = 1:ns
            has[s] && class[s] == a && (mode[i] = max(mode[i], strong[s]))
        end
        j = 1
        while !(tracked[j] && class[min(j, ns)] == a)
            j += 1      # ends at `i`
        end
        group[i] = j
    end
    if origin === :fresh
        return VerifySignature(group, mode, RET_NEW, false)
    elseif origin === :static
        return VerifySignature(group, mode, RET_NONE, false)
    end
    s = verify_slot(meta, origin)
    s >= 1 || return str("unknown origin `", origin, "`")
    for i = 1:n
        tracked[i] && min(i, ns) == s && return VerifySignature(group, mode, group[i], false)
    end
    return VerifySignature(group, mode, RET_NEW, true)
end

# Is there no mode for an argument whose declared type says that it never has a reference?
function verify_modes(meta::OwnMeta, m::Method)
    sig = unwrap_unionall(m.sig)::DataType
    for s = 1:min(length(meta.slots), length(sig.parameters))
        meta.slots[s] in meta.names && meta.slots[s] !== :ret || continue
        p = Base.unwrapva(sig.parameters[s])
        kind(p isa TypeVar ? p.ub : p) === K_TRACKED || return false
    end
    return true
end

# The only argument with this name, or -1
function verify_slot(meta::OwnMeta, name::Symbol)
    r = -1
    for i = 1:length(meta.slots)
        meta.slots[i] === name || continue
        r == -1 || return -1
        r = i
    end
    return r
end

verify_returns(@nospecialize(stmt)) = stmt isa ReturnNode && Base.isdefined(stmt, :val)

# C4 and C5, and the results for C6
function verify_body!(rs::Vector{Refusal}, c::CFn, ir::IRCode)
    m = c.key.mi.def
    m isa Method || return verify_bad!(rs, 0, "C4", c, "there is no method")
    ts = Any[widenconst(t) for t in ir.argtypes]
    na = length(ts)
    verify_same(ts, c.argtypes) && length(c.params) >= na || return verify_bad!(rs, 0, "C4", c, "the arguments are not those of the body")
    tracked = verify_tracked(ts)
    parts = fill(false, na)
    for p = 1:length(c.params)
        o = c.origin[p]
        if p <= na
            o == p || return verify_bad!(rs, 0, "C4", c, str("parameter ", p, " is not argument ", p))
        else
            1 <= o <= na && tracked[o] && c.params[o] == 0 && isconcretetype(ts[o]) && !ismutabletype(ts[o]) ||
                return verify_bad!(rs, 0, "C4", c, str("parameter ", p, " is not a part of an argument"))
            c.params[p] != 0 && (parts[o] = true)
        end
    end
    for i = 1:na
        (c.params[i] != 0) == (tracked[i] && !parts[i]) || return verify_bad!(rs, 0, "C4", c, str("argument ", i, " has a variable, or none, against its type"))
    end
    # results
    returns = false
    ends = BitSet()
    for b in c.blocks
        b.term === TERM_RET || continue
        if !(1 <= b.retidx <= length(ir.stmts) && verify_returns(ir.stmts[b.retidx][:stmt]))
            verify_bad!(rs, b.retidx, "C6", c, "the end of a block is not a return")
            continue
        end
        push!(ends, b.retidx)
        t = kind(argextype((ir.stmts[b.retidx][:stmt]::ReturnNode).val, ir)) === K_TRACKED
        t == (b.retv != 0) || verify_bad!(rs, b.retidx, "C6", c, "the variable of the result does not fit its type")
    end
    for idx = 1:length(ir.stmts)
        stmt = ir.stmts[idx][:stmt]
        verify_returns(stmt) || continue
        idx in ends || verify_bad!(rs, idx, "C6", c, "a return is missing")
        returns |= kind(argextype((stmt::ReturnNode).val, ir)) === K_TRACKED
    end
    # signature
    meta = own_meta(m)
    c.annotated == (meta !== nothing) || return verify_bad!(rs, 0, "C5", c, "written and inferred signatures are mixed up")
    if meta === nothing
        (c.ret == RET_NONE) == !returns || verify_bad!(rs, 0, "C4", c, "the origin of the result does not fit the body")
        return rs
    end
    length(c.params) == na || return verify_bad!(rs, 0, "C5", c, "an argument is given by its parts")
    verify_modes(meta, m) || return verify_bad!(rs, 0, "C5", c, "a mode for an argument that never has a reference")
    sig = verify_own_signature(meta, m, tracked, false)
    sig isa String && return verify_bad!(rs, 0, "C5", c, sig)
    returns && (sig.ret == RET_NONE || sig.lost) && return verify_bad!(rs, 0, "C5", c, "the result is not from where the signature says")
    returns || (sig = VerifySignature(sig.group, sig.mode, RET_NONE, false))
    verify_expects(c, sig) || verify_bad!(rs, 0, "C5", c, "the signature is not the one that was written")
    return rs
end

# C3, and the arguments for C6
function verify_calls!(rs::Vector{Refusal}, L::Ledger, fn::KFn, c::CFn, lost::BitSet)
    left = IdDict{Tuple{Int,Int},Ticket}()
    for t in fn.tickets
        k = t.kind
        if k === T_ROW
            r = verify_row(L.table, Int(t.id))
            r === nothing && (verify_bad!(rs, Int(t.idx), "C3", c, "the row does not exist"); continue)
            (r.lowering === L_READ || r.lowering === L_RELEASE) && continue
        elseif k === T_FORM || k === T_BUILTIN || k === T_INTRINSIC || k === T_MAKER
            continue
        end     # any other kind needs a call
        at = (Int(t.idx), Int(t.n))
        haskey(left, at) && verify_bad!(rs, at[1], "C3", c, "two tickets for one case")
        left[at] = t
    end
    for b in c.blocks, op in b.ops
        op.kind === OP_CALL || continue
        at = (op.idx, op.n)
        t = get(left, at, nothing)
        t === nothing && (verify_bad!(rs, op.idx, "C3", c, "a call without a ticket"); continue)
        delete!(left, at)
        f = L.cfns[op.fn]
        body = t.kind === T_BODY
        (body || t.kind === T_ROW || t.kind === T_TRUSTED) && f.key === t.callee && f.row == Int(t.id) && body == (f.number <= length(L.order)) &&
            (t.kind === T_ROW) == (f.row != 0) || (verify_bad!(rs, op.idx, "C3", c, "the ticket is for another function"); continue)
        op.dst != 0 && f.number in lost && verify_bad!(rs, op.idx, "C2", f, "the result is said to be in the region of an argument that has none")
        verify_operands!(rs, c, fn.ir::IRCode, op, f)
    end
    for (at, _) in left
        verify_bad!(rs, at[1], "C3", c, "a ticket without a call")
    end
    return rs
end

# C6: an operand that stands as 0 in a call is really a plain or shared value
function verify_operands!(rs::Vector{Refusal}, c::CFn, ir::IRCode, op::Op, f::CFn)
    bad = "the arguments are not those of the statement"
    1 <= op.idx <= length(ir.stmts) || return verify_bad!(rs, op.idx, "C6", c, bad)
    stmt = ir.stmts[op.idx][:stmt]
    isexpr(stmt, :call) || return verify_bad!(rs, op.idx, "C6", c, bad)
    operands = call_operands(ir, stmt::Expr)
    operands === nothing && return verify_bad!(rs, op.idx, "C6", c, bad)
    ts = Any[]
    for o in operands
        push!(ts, dispatch_type(o.type))
    end
    cases = split_cases(ts)
    cases !== nothing && 1 <= op.n <= length(cases) || return verify_bad!(rs, op.idx, "C6", c, bad)
    case = cases[op.n]
    # the operands from here on are one argument, a tuple
    na = length(f.argtypes)
    rest = f.status !== :trusted && (f.key.mi.def::Method).isva
    length(op.args) == length(f.params) && (rest ? length(case) >= na - 1 : length(case) == na) || return verify_bad!(rs, op.idx, "C6", c, bad)
    given = fill(false, na)
    for p = 1:length(op.args)
        o = f.origin[p]     # C2 and C4 test it
        op.args[p] != 0 && 1 <= o <= na && (given[o] = true)
        # there are only parameters for parts that refer to something in each value of the type
        p <= na || f.params[p] == 0 || op.args[p] != 0 || verify_bad!(rs, op.idx, "C6", c, str("the call does not say what parameter ", p, " refers to"))
    end
    for i = 1:length(case)
        kind(case[i]) !== K_TRACKED || given[min(i, na)] || verify_bad!(rs, op.idx, "C6", c, str("operand ", i, " refers to something, but the call does not say so"))
    end
    return rs
end

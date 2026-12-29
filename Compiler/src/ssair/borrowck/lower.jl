# From tickets to operations: gives each body of the ledger a `CFn`, and one to each row and trusted method that is called.
#
# This file does not decide what is allowed. It has a closed list of what each statement becomes, the table "What each statement becomes"
# in interface.md. If the kernel allows something that is not in this list, there is a violation `unsupported`.

using ..Compiler: compute_trycatch, gethandler, instanceof_tfunc, userefs

##########
# Values #
##########

# A value is represented by a variable, by 0 if it cannot refer to tracked objects, or by its parts: an immutable object whose type is known,
# with at least two fields that are tracked, stands for the values of these fields. So `(a, b) = (b, a)` does not link `a` and `b`.
struct Parts
    type::DataType
    fields::Vector{Any}     # for each field: a variable, 0, or `Parts`
end

const MAX_PARTS = 16

# In how many tracked values can an object of this type be split?
function count_parts(@nospecialize(t), depth::Int=0)
    t isa DataType && isconcretetype(t) && !ismutabletype(t) && !isprimitivetype(t) || return 1
    depth <= 4 || return MAX_PARTS + 1      # too deep, or a type that contains itself: no parts at all
    n = 0
    for i = 1:fieldcount(t)
        f = fieldtype(t, i)
        kind(f) === K_TRACKED && (n += count_parts(f, depth + 1))
        n > MAX_PARTS && return n
    end
    return max(n, 1)
end
has_parts(@nospecialize t) = 2 <= count_parts(t) <= MAX_PARTS

function newvar!(c::CFn, ssa::Int, @nospecialize type)
    push!(c.vars, Var(length(c.vars) + 1, ssa, type))
    return length(c.vars)
end

# What a value of this type is represented by, with new variables
function newvalue!(c::CFn, ssa::Int, @nospecialize type)
    kind(type) === K_TRACKED || return 0
    has_parts(type) || return newvar!(c, ssa, type)
    fields = Any[]
    for i = 1:fieldcount(type)
        push!(fields, newvalue!(c, ssa, fieldtype(type, i)))
    end
    return Parts(type, fields)
end

# Add all variables of a value to `vs`
function leaves!(vs::Vector{Int}, @nospecialize x)
    if x isa Parts
        for f in x.fields
            leaves!(vs, f)
        end
    elseif x::Int != 0
        push!(vs, x::Int)
    end
    return vs
end
leaves(@nospecialize x) = leaves!(Int[], x)

##############
# Signatures #
##############

# What an `@own` says about the arguments and the result
struct Signature
    group::Vector{Int}
    mode::Vector{UInt8}
    ret::Int                    # RET_NEW, RET_STATIC or a group
    retname::Int                # the slot that `ret` names if it has no region, or 0
    errors::Vector{String}
end

function find_slot(meta::OwnMeta, name::Symbol)
    found = 0
    for i = 1:length(meta.slots)
        meta.slots[i] === name || continue
        found == 0 || return 0
        found = i
    end
    return found
end

function into_slot(meta::OwnMeta, mode::Symbol)
    s = Base.String(mode)
    return Base.startswith(s, "into ") ? find_slot(meta, Base.Symbol(Base.chop(s; head=5, tail=0))) : 0
end

# `tracked[i]`: is the argument `i` tracked? If there are more arguments than slots, those at the end belong to the last slot.
function own_signature(meta::OwnMeta, tracked::Vector{Bool})
    n, ns = length(tracked), length(meta.slots)
    errors = String[]
    modes = fill(MODE_B, ns)
    root = Int[i for i = 1:ns]
    first_ = zeros(Int, ns)             # of each slot: the first argument that is tracked
    for i = n:-1:1
        tracked[i] && (first_[min(i, ns)] = i)
    end
    seen = Symbol[]
    ret, retname = RET_NEW, 0
    intos = Tuple{Int,Int}[]
    for k = 1:length(meta.names)
        name, mode = meta.names[k], meta.modes[k]
        twice = false
        for s in seen
            s === name && (twice = true)
        end
        if twice
            push!(errors, str("the signature says two things about `", name, "`"))
            continue
        end
        push!(seen, name)
        if name === :ret
            if mode === :static
                ret = RET_STATIC
            elseif mode !== :fresh
                s = find_slot(meta, mode)
                if s == 0
                    push!(errors, str("`ret=:", mode, "`: this is not the name of one argument"))
                elseif first_[s] == 0
                    retname = s
                else
                    ret = s             # the group follows below
                end
            end
            continue
        end
        i = find_slot(meta, name)
        if i == 0
            push!(errors, str("the signature has a mode for `", name, "`, which is not the name of one argument"))
        elseif mode === :borrow || mode === :mut || mode === :move
            modes[i] = mode === :borrow ? MODE_B : mode === :mut ? MODE_M : MODE_V
        else
            j = into_slot(meta, mode)
            if j == 0
                push!(errors, str("`", mode, "` is not a mode for `", name, "`"))
            elseif first_[i] != 0 && first_[j] == 0
                push!(errors, str("`", name, "=into(", meta.slots[j], ")`: `", meta.slots[j], "` cannot refer to anything"))
            elseif first_[i] != 0
                push!(intos, (i, j))
            end
        end
    end
    for (i, j) in intos
        a, b = root[i], root[j]
        mode = max(modes[a], modes[b], MODE_M)
        for q = 1:ns
            root[q] == b && (root[q] = a)
        end
        modes[a] = mode
    end
    group, mode = zeros(Int, n), fill(MODE_VALUE, n)
    for i = 1:n
        tracked[i] || continue
        r = root[min(i, ns)]
        j = 1
        while !(tracked[j] && root[min(j, ns)] == r)
            j += 1
        end
        group[i] = j
        mode[i] = modes[r]
    end
    ret > 0 && (ret = group[first_[ret]])
    return Signature(group, mode, ret, retname, errors)
end

# A mode for an argument without a reference has no effect, as this can depend on type parameters. But if the declared type already says that it never has one, then something else was
# meant: who writes `x=:move` for a handle that is only a number thinks that it cannot be used again
function needless_modes!(errors::Vector{String}, meta::OwnMeta, m::Method)
    types = (unwrap_unionall(m.sig)::DataType).parameters
    for name in meta.names
        i = name === :ret ? 0 : find_slot(meta, name)
        1 <= i <= length(types) || continue
        t = Base.unwrapva(types[i])
        kind(t isa TypeVar ? t.ub : t) === K_TRACKED || push!(errors, str("`", name, "` never refers to anything that a mode applies to, going by its declared type"))
    end
    return nothing
end

#############
# Functions #
#############

mutable struct Lowering
    const L::Ledger
    const fn::KFn
    const c::CFn
    const ir::IRCode
    const shapes::Vector{Vector{Any}}   # for each body: what its arguments are represented by, in its own variables
    const callees::IdDict{FnKey,Int}    # the functions of rows and trusted methods
    const vals::Vector{Any}             # what each statement is represented by
    const slots::Vector{Vector{Int}}    # for each `UpsilonNode`: variables that it sets. For each `PhiCNode`: the one that it reads
    const used::BitSet                  # the statements whose value is used
    const start::Vector{Int}            # the block that a basic block begins with
    const handlers::Any
    cur::Int                            # the block that operations are added to
    idx::Int
    n::Int
end

emit!(st::Lowering, op::UInt8, dst::Int, args::Vector{Int}; fn::Int=0) =
    (push!(st.c.blocks[st.cur].ops, Op(op, st.idx, dst, args; n=st.n, fn)); nothing)

violation!(st::Lowering, rule::Symbol, text::String) = (push!(st.c.violations, Violation(rule, text, st.idx, 0)); nothing)

# This statement has no meaning in the table. Its result is an unknown value, which does not matter as nothing is accepted any more
function unknown!(st::Lowering, text::String)
    violation!(st, :unsupported, text)
    return alloc!(st, st.vals[st.idx])
end

# `D` gets an unknown value that does not refer to anything
function alloc!(st::Lowering, @nospecialize D)
    for d in leaves(D)
        emit!(st, OP_ALLOC, d, Int[])
    end
    return nothing
end

function reads!(st::Lowering, @nospecialize x)
    for v in leaves(x)
        emit!(st, OP_READ, 0, Int[v])
    end
    return nothing
end

# `D` gets the value of one of `xs`
function assign!(st::Lowering, @nospecialize(D), xs::Vector{Any})
    if D isa Parts
        for i = 1:length(D.fields)
            ys = Any[]
            for x in xs
                push!(ys, x isa Parts && x.type === D.type ? x.fields[i] : x)
            end
            assign!(st, D.fields[i], ys)
        end
    elseif D::Int != 0
        vs = Int[]
        for x in xs
            leaves!(vs, x)
        end
        emit!(st, isempty(vs) ? OP_ALLOC : OP_COPY, D::Int, vs)
    end
    return nothing
end

# One variable for the whole value, or 0
function whole!(st::Lowering, @nospecialize x)
    x isa Parts || return x::Int
    vs = leaves(x)
    length(vs) <= 1 && return isempty(vs) ? 0 : vs[1]
    t = newvar!(st.c, 0, x.type)
    emit!(st, OP_COPY, t, vs)
    return t
end

# The value of an operand
function value!(st::Lowering, @nospecialize x)
    x isa SSAValue && return st.vals[x.id]
    x isa Argument && return st.shapes[st.c.number][x.n]
    kind(argextype(x, st.ir)) === K_TRACKED || return 0
    what = x isa GlobalRef ? str("the global `", x.name, "`") : "a constant in the code"
    violation!(st, :shared_state, str(what, " is an object that can be changed, and that everybody can reach"))
    t = newvar!(st.c, 0, widenconst(argextype(x, st.ir)))
    emit!(st, OP_ALLOC, t, Int[])
    return t
end

# The value of an operand of a call, which may be an element of a tuple
function value!(st::Lowering, o::Operand)
    o.elt == 0 && return value!(st, o.x)
    kind(o.type) === K_TRACKED || return 0
    x = value!(st, o.x)
    x isa Parts && return x.fields[o.elt]
    if x::Int == 0
        violation!(st, :unsupported, "an element of a tuple refers to something that the tuple does not refer to")
        return 0
    end
    t = newvar!(st.c, 0, widenconst(o.type))
    emit!(st, OP_LOAD, t, Int[x::Int])
    return t
end

##########
# Blocks #
##########

function handler_block(st::Lowering, idx::Int)
    h = st.handlers === nothing ? nothing : gethandler(st.handlers, idx)
    h === nothing && return 0
    dest = (st.ir.stmts[h.enter_idx][:stmt]::EnterNode).catch_dest
    return dest == 0 ? 0 : st.start[dest]
end

function newblock!(c::CFn, handler::Int)
    push!(c.blocks, Block(handler))
    return length(c.blocks)
end

# Continue in a new block, to which the current one leads
function next_block!(st::Lowering, handler::Int)
    b = newblock!(st.c, handler)
    push!(st.c.blocks[st.cur].succs, b)
    st.cur = b
    return nothing
end

has_phis(ir::IRCode, bb::Int) = begin
    for idx in ir.cfg.blocks[bb].stmts
        stmt = ir.stmts[idx][:stmt]
        stmt isa PhiNode && return true
        stmt === nothing || return false
    end
    return false
end

# The assignments of the phi nodes of `to`, at the end of the current block. All of them happen at once. `n` of the operations is `from`
function phis!(st::Lowering, from::Int, to::Int)
    idxs, dsts, srcs = Int[], Any[], Any[]
    old = st.idx
    st.n = from
    for idx in st.ir.cfg.blocks[to].stmts
        stmt = st.ir.stmts[idx][:stmt]
        stmt === nothing && continue
        stmt isa PhiNode || break
        D = st.vals[idx]
        D === 0 && continue
        st.idx = idx
        x = 0
        for k = 1:length(stmt.edges)
            Int(stmt.edges[k]) == from && isassigned(stmt.values, k) && (x = value!(st, stmt.values[k]))
        end
        push!(idxs, idx); push!(dsts, D); push!(srcs, x)
    end
    ds = BitSet()
    for D in dsts, d in leaves(D)
        push!(ds, d)
    end
    parallel = false
    for x in srcs, v in leaves(x)
        v in ds && (parallel = true)
    end
    if parallel
        for k = 1:length(srcs)
            srcs[k] = saved!(st, idxs[k], srcs[k])
        end
    end
    for k = 1:length(srcs)
        st.idx = idxs[k]
        assign!(st, dsts[k], Any[srcs[k]])
    end
    st.idx, st.n = old, 0
    return nothing
end

# A copy of the value in new variables
function saved!(st::Lowering, idx::Int, @nospecialize x)
    x === 0 && return 0
    st.idx = idx
    if x isa Parts
        fields = Any[]
        for f in x.fields
            push!(fields, saved!(st, idx, f))
        end
        return Parts(x.type, fields)
    end
    var = st.c.vars[x::Int]
    t = newvar!(st.c, var.ssa, var.type)
    emit!(st, OP_COPY, t, Int[x::Int])
    return t
end

# The end of the basic block `from`
function branch!(st::Lowering, from::Int, tos::Vector{Int})
    src = st.cur
    for to in tos
        if !has_phis(st.ir, to)
            push!(st.c.blocks[src].succs, st.start[to])
        elseif length(tos) == 1
            phis!(st, from, to)
            push!(st.c.blocks[st.cur].succs, st.start[to])
        else
            next_block!(st, st.c.blocks[src].handler)
            phis!(st, from, to)
            push!(st.c.blocks[st.cur].succs, st.start[to])
            st.cur = src
        end
    end
    return nothing
end

function lower_block!(st::Lowering, bb::Int, next::Int)
    range = st.ir.cfg.blocks[bb].stmts
    nb = length(st.ir.cfg.blocks)
    st.cur = st.start[bb]
    isempty(range) || (st.c.blocks[st.cur].handler = handler_block(st, first(range)))
    for idx in range
        st.idx, st.n = idx, 0
        h = handler_block(st, idx)
        h == st.c.blocks[st.cur].handler || next_block!(st, h)
        tickets = Ticket[]
        while next <= length(st.fn.tickets) && Int(st.fn.tickets[next].idx) == idx
            push!(tickets, st.fn.tickets[next])
            next += 1
        end
        stmt = st.ir.stmts[idx][:stmt]
        isempty(tickets) && unknown!(st, "a statement without a ticket")
        if stmt isa GotoNode
            branch!(st, bb, Int[stmt.label])
            return next
        elseif stmt isa GotoIfNot
            value!(st, stmt.cond) === 0 || violation!(st, :unsupported, "a condition is not a `Bool`")
            branch!(st, bb, stmt.dest == bb + 1 ? Int[bb+1] : Int[bb+1, stmt.dest])
            return next
        elseif stmt isa ReturnNode
            v = isdefined(stmt, :val) ? whole!(st, value!(st, stmt.val)) : 0
            b = st.c.blocks[st.cur]
            b.term = isdefined(stmt, :val) ? TERM_RET : TERM_THROW
            b.retv = v
            b.retidx = idx
            return next
        elseif !isempty(tickets)
            statement!(st, stmt, tickets)
        end
    end
    if bb < nb
        branch!(st, bb, Int[bb+1])
    else
        b = st.c.blocks[st.cur]
        b.term = TERM_THROW
        b.retidx = isempty(range) ? 0 : last(range)
    end
    return next
end

##############
# Statements #
##############

function statement!(st::Lowering, @nospecialize(stmt), tickets::Vector{Ticket})
    D = st.vals[st.idx]
    if isexpr(stmt, :call)
        return call!(st, stmt::Expr, tickets)
    end
    k = tickets[1].kind
    length(tickets) == 1 && (k === T_FORM || k === T_MAKER && (isexpr(stmt, :new) || isexpr(stmt, :splatnew))) ||
        return unknown!(st, "a ticket that does not belong to this statement")
    if stmt isa PhiNode || stmt isa EnterNode
        # The first one is done at the end of the blocks before. For the second one, the blocks have a handler
        return nothing
    elseif stmt isa PiNode
        return assign!(st, D, Any[value!(st, stmt.val)])
    elseif stmt isa UpsilonNode
        for slot in st.slots[st.idx]
            assign!(st, slot, Any[isdefined(stmt, :val) ? value!(st, stmt.val) : 0])
        end
        return nothing
    elseif stmt isa PhiCNode
        return D === 0 ? nothing : assign!(st, D, Any[st.slots[st.idx][1]])
    elseif !(stmt isa Expr)
        return assign!(st, D, Any[value!(st, stmt)])
    end
    head = stmt.head
    if head === :new || head === :splatnew
        return new!(st, stmt)
    elseif head === :the_exception || head === :static_parameter || head === :leave || head === :pop_exception ||
            head === :throw_undef_if_not || head === :boundscheck || head === :meta || head === :code_coverage_effect || head === :loopinfo ||
            head === :isdefined && length(stmt.args) == 1 && isexpr(stmt.args[1], :static_parameter)
        return alloc!(st, D)
    end
    return unknown!(st, str("the statement `", head, "` has no meaning for the checker"))
end

# The immutable object `D` of the type `t` with the fields `xs`. Those at the end may be missing.
function build!(st::Lowering, @nospecialize(D), @nospecialize(t), xs::Vector{Any})
    if D === 0
        for x in xs
            reads!(st, x)
        end
    elseif D isa Parts
        D.type === t || return unknown!(st, "the type of a new object is not known")
        for i = 1:length(D.fields)
            assign!(st, D.fields[i], Any[i <= length(xs) ? xs[i] : 0])
        end
    else
        assign!(st, D, xs)
    end
    return nothing
end

function new!(st::Lowering, stmt::Expr)
    D = st.vals[st.idx]
    t = instanceof_tfunc(argextype(stmt.args[1], st.ir))[1]
    t isa DataType && isconcretetype(t) || return unknown!(st, "the type of a new object is not known")
    xs = Any[]
    for i = 2:length(stmt.args)
        push!(xs, value!(st, stmt.args[i]))
    end
    if stmt.head === :splatnew
        length(xs) == 1 || return unknown!(st, "a new object with an unknown number of fields")
        x = xs[1]
        # the fields of the tuple are the fields of the object
        x isa Parts && (xs = copy(x.fields))
        !(x isa Parts) && !ismutabletype(t) && return D === 0 ? reads!(st, x) : assign!(st, D, xs)
    end
    ismutabletype(t) || return build!(st, D, t, xs)
    D === 0 && return build!(st, 0, t, xs)
    vs = Int[]
    for x in xs
        leaves!(vs, x)
    end
    emit!(st, OP_ALLOC, D::Int, vs)
    return nothing
end

function call!(st::Lowering, stmt::Expr, tickets::Vector{Ticket})
    ops = call_operands(st.ir, stmt)
    ops === nothing && return unknown!(st, "the arguments of a call are not known")
    k = tickets[1].kind
    if k === T_ROW || k === T_BODY || k === T_TRUSTED
        xs = Any[]
        for o in ops
            push!(xs, value!(st, o))
        end
        for t in tickets
            st.n = Int(t.n)
            method_call!(st, t, xs)
        end
        return nothing
    end
    f = singleton_type(ops[1].type)
    length(tickets) == 1 && f !== nothing || return unknown!(st, "a ticket that does not belong to this statement")
    if k === T_FORM && f === Base.getproperty
        # `M.x` for a module `M` is the same as a `GlobalRef`
        length(ops) == 3 || return unknown!(st, "a ticket that does not belong to this statement")
        m, x = ops[2].type, ops[3].type
        m isa Const && m.val isa Module && x isa Const && x.val isa Symbol || return unknown!(st, "a ticket that does not belong to this statement")
        return assign!(st, st.vals[st.idx], Any[value!(st, GlobalRef(m.val, x.val))])
    end
    xs = Any[0]
    for i = 2:length(ops)
        push!(xs, value!(st, ops[i]))
    end
    if k === T_INTRINSIC && f isa IntrinsicFunction
        for x in xs
            x === 0 || return unknown!(st, "an intrinsic function gets an object")
        end
        return alloc!(st, st.vals[st.idx])
    elseif k === T_BUILTIN && f isa Builtin && !(f isa IntrinsicFunction) || k === T_FORM && (f === (!==) || f === (>:))
        return builtin!(st, f, ops, xs)
    end
    return unknown!(st, "a ticket that does not belong to this statement")
end

function builtin!(st::Lowering, @nospecialize(f), ops::Vector{Operand}, xs::Vector{Any})
    D = st.vals[st.idx]
    n = length(xs) - 1
    if f === (===) || f === (!==) || f === (<:) || f === (>:) || f === isa || f === typeof || f === nfields || f === Core.isdefined ||
            f === throw || f === Core.donotdelete
        for x in xs
            reads!(st, x)
        end
        return alloc!(st, D)
    elseif f === getfield && n >= 2
        return getfield!(st, D, xs[2], ops[3].type)
    elseif f === setfield! && n == 3
        y = whole!(st, xs[4])
        x = whole!(st, xs[2])
        x == 0 && return unknown!(st, "a field of an unknown object is changed")
        y == 0 ? emit!(st, OP_WRITE, 0, Int[x]) : emit!(st, OP_STORE, 0, Int[x, y])
        return assign!(st, D, Any[xs[4]])
    elseif f === Core.tuple
        return build!(st, D, D isa Parts ? D.type : Any, xs[2:end])
    elseif f === typeassert && n == 2 || f === Core.compilerbarrier && n == 2 || f === Core.ifelse && n == 3
        vs = f === typeassert ? xs[2:2] : f === Core.ifelse ? xs[3:4] : xs[3:3]
        return D === 0 ? build!(st, 0, Any, vs) : assign!(st, D, vs)
    elseif f === Core.apply_type || f === fieldtype || f === Core.sizeof || f === Core.bitsizeof || f === getglobal
        # The results are types and numbers. A global can be anything
        t = st.ir.stmts[st.idx][:type]
        if f === getglobal && t isa Const && kind(t) === K_TRACKED
            violation!(st, :shared_state, "a global is an object that can be changed, and that everybody can reach")
        elseif f === getglobal && D !== 0 && st.idx in st.used
            return unknown!(st, "the value of a global is not known")
        end
        return alloc!(st, D)
    end
    return unknown!(st, str("the function `", f, "` has no meaning for the checker"))
end

function getfield!(st::Lowering, @nospecialize(D), @nospecialize(x), @nospecialize(name))
    if x isa Parts
        i = name isa Const ? field_number(x.type, name.val) : 0
        i == 0 || return assign!(st, D, Any[x.fields[i]])
        x = whole!(st, x)
    end
    D === 0 && return reads!(st, x)
    if x::Int == 0
        # A value without tracked references has none in its fields
        st.idx in st.used && return unknown!(st, "a field refers to something that the object does not refer to")
        return alloc!(st, D)
    end
    d = D isa Parts ? newvar!(st.c, st.idx, D.type) : D::Int
    emit!(st, OP_LOAD, d, Int[x::Int])
    return D isa Parts ? assign!(st, D, Any[d]) : nothing
end

function field_number(t::DataType, @nospecialize name)
    name isa Int && return 1 <= name <= fieldcount(t) ? name : 0
    name isa Symbol || return 0
    for i = 1:fieldcount(t)
        fieldname(t, i) === name && return i
    end
    return 0
end

####################
# Calls of methods #
####################

function find_row(L::Ledger, id::Int)
    for r in L.table.rows
        r.id == id && return r
    end
    return nothing
end

function method_call!(st::Lowering, t::Ticket, xs::Vector{Any})
    D = st.vals[st.idx]
    key = t.callee
    key isa FnKey || return unknown!(st, "a call without a callee")
    used = !(D === 0) && st.idx in st.used
    static = false
    if t.kind === T_ROW
        r = find_row(st.L, Int(t.id))
        r === nothing && return unknown!(st, "a call of an audited method that is not in the table")
        static = Int(r.ret) == RET_STATIC
        if r.lowering === L_READ || r.lowering === L_RELEASE
            static || Int(r.ret) == RET_NONE || return unknown!(st, "the record of an audited method contradicts itself")
            static && used && return unknown!(st, "the type of a result is not known")
            vs = Int[]
            for i = 1:length(xs)
                r.lowering === L_READ ? reads!(st, xs[i]) : row_mode(r, i) === MODE_V && leaves!(vs, xs[i])
            end
            isempty(vs) || emit!(st, OP_RELEASE, 0, vs)
            return used ? alloc!(st, D) : nothing
        end
        r.lowering === L_CALL || r.lowering === L_MOVE || return unknown!(st, "the record of an audited method is not understood")
    end
    f = callee!(st, t)
    f == 0 && return unknown!(st, "a call of something that is not in the ledger")
    c = st.L.cfns[f]
    if t.kind === T_TRUSTED && used
        sig = own_signature(own_meta(key.mi.def::Method)::OwnMeta, Bool[p != 0 for p in c.params])
        static = sig.ret == RET_STATIC
        sig.retname == 0 || violation!(st, :signature, str("the result of `", (key.mi.def::Method).name, "` refers to something, but the argument that its signature names does not"))
    end
    static && used && return unknown!(st, "the type of a result is not known, but the signature of the function says that it is immutable")
    vs = arguments!(st, c, xs, t.kind === T_BODY)
    vs === nothing && return unknown!(st, "the number of arguments of a call is wrong")
    if c.ret == RET_NONE
        # Inference gives the type `Any` to a result that nobody uses, so it says nothing then
        emit!(st, OP_CALL, 0, vs; fn=f)
        return used ? alloc!(st, D) : nothing
    end
    d = D isa Parts ? newvar!(st.c, st.idx, D.type) : D::Int
    emit!(st, OP_CALL, d, vs; fn=f)
    return D isa Parts ? assign!(st, D, Any[d]) : nothing
end

# The variables for the parameters of `c`, or `nothing` if they do not fit
function arguments!(st::Lowering, c::CFn, xs::Vector{Any}, body::Bool)
    vs = zeros(Int, length(c.params))
    n = length(c.argtypes)
    if body && (c.key.mi.def::Method).isva
        length(xs) >= n - 1 || return nothing
        rest = Int[]
        for i = n:length(xs)
            leaves!(rest, xs[i])
        end
        xs = xs[1:n-1]
        if c.params[n] == 0 || isempty(rest)
            push!(xs, 0)
        else
            t = newvar!(st.c, 0, c.argtypes[n])
            emit!(st, OP_COPY, t, rest)
            push!(xs, t)
        end
    end
    length(xs) == n || return nothing
    next = n + 1
    for i = 1:n
        shape = body ? st.shapes[c.number][i] : c.params[i]
        if shape isa Parts
            next = pass_parts!(st, vs, next, shape, xs[i])
        elseif c.params[i] != 0
            vs[i] = whole!(st, xs[i])
        end
    end
    return vs
end

# The parameters from `next` on are the variables of `shape`. Returns the number after the last one
function pass_parts!(st::Lowering, vs::Vector{Int}, next::Int, shape::Parts, @nospecialize x)
    same = x isa Parts && x.type === shape.type
    same || (x = whole!(st, x))
    for i = 1:length(shape.fields)
        s = shape.fields[i]
        y = same ? x.fields[i] : x
        if s isa Parts
            next = pass_parts!(st, vs, next, s, y)
        elseif s::Int != 0
            vs[next] = whole!(st, y)
            next += 1
        end
    end
    return next
end

# The number of the callee of this ticket. Functions of rows and trusted methods are made at the first call
function callee!(st::Lowering, t::Ticket)
    L, key = st.L, t.callee::FnKey
    if t.kind === T_BODY
        fn = get(L.fns, key, nothing)
        return fn === nothing ? 0 : fn.number
    end
    f = get(st.callees, key, 0)
    if f == 0
        c = t.kind === T_ROW ? row_function(L, find_row(L, Int(t.id))::Row, key) : trusted_function(L, key)
        c === nothing && return 0
        push!(L.cfns, c)
        f = st.callees[key] = c.number
    end
    return L.cfns[f].row == Int(t.id) ? f : 0
end

function parameter_types(key::FnKey)
    s = key.mi.specTypes
    ts = Any[]
    for t in (unwrap_unionall(s)::DataType).parameters
        push!(ts, t)
    end
    return ts
end

# One parameter for each argument, each in a region of its own until the groups are known
function whole_parameters!(c::CFn)
    for i = 1:length(c.argtypes)
        t = c.argtypes[i]
        push!(c.params, kind(t) === K_TRACKED ? newvar!(c, -i, t) : 0)
        push!(c.origin, i)
    end
    return c
end

function row_function(L::Ledger, r::Row, key::FnKey)
    n = length(L.cfns) + 1
    c = CFn(n, cfn_name(key, n), :trusted, key; reason="row", row=r.id, argtypes=parameter_types(key))
    whole_parameters!(c)
    for i = 1:length(c.params)
        if c.params[i] == 0
            push!(c.group, 0); push!(c.mode, MODE_VALUE)
            continue
        end
        row_mode(r, i) === MODE_VALUE && push!(c.violations, Violation(:unsupported, "an argument of an audited method is of another kind than in its record", 0, 0))
        j = 1
        while !(c.params[j] != 0 && (j == i || row_group(r, j) == row_group(r, i)))
            j += 1
        end
        push!(c.group, j); push!(c.mode, row_mode(r, i))
    end
    c.ret = Int(r.ret) == RET_STATIC ? RET_NONE : Int(r.ret)
    if c.ret > 0
        g = c.ret
        c.ret = RET_NEW
        for i = length(c.params):-1:1
            c.params[i] != 0 && row_group(r, i) == g && (c.ret = i)
        end
    end
    return c
end

function trusted_function(L::Ledger, key::FnKey)
    meta = own_meta(key.mi.def::Method)
    meta === nothing && return nothing
    trusted = meta.trusted
    trusted === nothing && return nothing
    n = length(L.cfns) + 1
    c = CFn(n, cfn_name(key, n), :trusted, key; reason=str(trusted), annotated=true, argtypes=parameter_types(key))
    whole_parameters!(c)
    signature!(c, meta)
    c.ret == RET_STATIC && (c.ret = RET_NONE)
    return c
end

function signature!(c::CFn, meta::OwnMeta)
    sig = own_signature(meta, Bool[c.params[i] != 0 for i = 1:length(c.argtypes)])
    append!(c.group, sig.group)
    append!(c.mode, sig.mode)
    c.ret = sig.ret
    needless_modes!(sig.errors, meta, c.key.mi.def::Method)
    for e in sig.errors
        push!(c.violations, Violation(:signature, e, 0, 0))
    end
    return sig
end

# The function of a body, with its parameters, but without blocks. Returns what the arguments are represented by
function body_function!(L::Ledger, fn::KFn)
    m = fn.key.mi.def::Method
    ir = fn.ir::IRCode
    meta = own_meta(m)
    argtypes = Any[]
    for t in ir.argtypes
        push!(argtypes, widenconst(t))
    end
    c = CFn(fn.number, cfn_name(fn.key, fn.number), is_julia_method(m) ? :library : :checked, fn.key;
        annotated=meta !== nothing, argtypes)
    returns = false
    for i = 1:length(ir.stmts)
        s = ir.stmts[i][:stmt]
        s isa ReturnNode && isdefined(s, :val) && kind(argextype(s.val, ir)) === K_TRACKED && (returns = true)
    end
    shape = Any[]
    if meta !== nothing
        whole_parameters!(c)
        append!(shape, c.params)
        length(argtypes) == length(meta.slots) || push!(c.violations, Violation(:signature, "the arguments of the method are not known", 0, 0))
        sig = signature!(c, meta)
        if !returns
            c.ret = RET_NONE
        elseif c.ret == RET_STATIC
            push!(c.violations, Violation(:signature, "the signature says that the result is immutable, but its type does not", 0, 0))
            c.ret = RET_NEW
        elseif sig.retname != 0
            push!(c.violations, Violation(:signature, str("the result cannot refer to `", meta.slots[sig.retname], "`, which has no references"), 0, 0))
        end
    else
        n = length(argtypes)
        for i = 1:n
            t = argtypes[i]
            x = kind(t) !== K_TRACKED ? 0 : m.isva && i == n ? newvar!(c, -i, t) : newvalue!(c, -i, t)
            push!(shape, x)
            push!(c.params, x isa Parts ? 0 : x)
            push!(c.origin, i)
        end
        for i = 1:n
            x = shape[i]
            x isa Parts || continue
            for v in leaves(x)
                push!(c.params, v); push!(c.origin, i)
            end
        end
        for i = 1:length(c.params)
            push!(c.group, c.params[i] == 0 ? 0 : i)
            push!(c.mode, c.params[i] == 0 ? MODE_VALUE : MODE_B)
        end
        c.ret = returns ? RET_NEW : RET_NONE
    end
    push!(L.cfns, c)
    fn.cfn = c
    return shape
end

# The blocks and operations of a body, after all bodies got their function
function lower!(L::Ledger, fn::KFn, shapes::Vector{Vector{Any}}, callees::IdDict{FnKey,Int})
    c, ir = fn.cfn::CFn, fn.ir::IRCode
    n, nb = length(ir.stmts), length(ir.cfg.blocks)
    vals = Any[0 for _ = 1:n]
    slots = Vector{Int}[Int[] for _ = 1:n]
    used = BitSet()
    into1 = false                       # does something lead to the first block?
    catches = BitSet()
    for idx = 1:n
        stmt = ir.stmts[idx][:stmt]
        for u in userefs(stmt)
            x = u[]
            x isa SSAValue && push!(used, x.id)
        end
        stmt isa GotoNode && (into1 |= stmt.label == 1)
        stmt isa GotoIfNot && (into1 |= stmt.dest == 1)
        stmt isa EnterNode && stmt.catch_dest != 0 && push!(catches, stmt.catch_dest)
        # Values of these are never used, or they are only names for something else
        stmt === nothing || stmt isa Union{GotoNode,GotoIfNot,ReturnNode,EnterNode,UpsilonNode} && continue
        stmt === nothing || (vals[idx] = newvalue!(c, idx, widenconst(ir.stmts[idx][:type])))
        if stmt isa PhiCNode && !(vals[idx] === 0)
            # The value is read when the handler starts. Upsilon nodes write to a variable of its own, since one of them may
            # come after another handler of the same object started
            slot = newvar!(c, idx, widenconst(ir.stmts[idx][:type]))
            push!(slots[idx], slot)
            for i = 1:length(stmt.values)
                isassigned(stmt.values, i) || continue
                u = stmt.values[i]
                u isa SSAValue && push!(slots[u.id], slot)
            end
        end
    end
    into1 && push!(c.blocks, Block())   # nothing may lead to block 1
    start = Int[]
    for _ = 1:nb
        push!(start, newblock!(c, 0))
    end
    into1 && push!(c.blocks[1].succs, start[1])
    st = Lowering(L, fn, c, ir, shapes, callees, vals, slots, used, start, compute_trycatch(ir), 1, 0, 0)
    for b in catches
        has_phis(ir, b) && (st.idx = first(ir.cfg.blocks[b].stmts); violation!(st, :unsupported, "a handler that is reached in several ways"))
    end
    next = 1
    for bb = 1:nb
        next = lower_block!(st, bb, next)
    end
    next == length(fn.tickets) + 1 || violation!(st, :unsupported, "tickets that do not belong to a statement")
    return c
end

# Fills `L.cfns`: first one function for each of `L.order`, with the same numbers, then rows and trusted methods that they call
function lower_all!(L::Ledger)
    refused(L) && throw(ArgumentError("lower_all!: the program was refused"))
    isempty(L.cfns) || throw(ArgumentError("lower_all!: this ledger has operations already"))
    shapes = Vector{Any}[]
    for fn in L.order
        push!(shapes, body_function!(L, fn))
    end
    callees = IdDict{FnKey,Int}()
    for fn in L.order
        lower!(L, fn, shapes, callees)
    end
    return L
end

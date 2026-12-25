# This file is a part of Julia. License is MIT: https://julialang.org/license

# Hints to the collector, a part of the borrow checker (borrowck.jl). See "Hints to the collector" in doc/src/devdocs/borrowck.md.
#
#   BckReach              which variables may reach the same objects, at one position
#   bck_place_hints!      where objects die, in the inferred code
#   bck_insert_hints!     the calls for them
#   bck_validate_hints    the check of the optimized code

#############################
# What reaches what         #
#############################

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
function bck_has_relatives(R::BckReach, a::Int)
    for i = 1:R.w
        c = R.bits[(a-1)*R.w+i]
        i == ((a - 1) >> 6) + 1 && (c &= ~(UInt64(1) << ((a - 1) & 63)))
        c == 0 || return true
    end
    return false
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
    return isa(T, DataType) && isbitstype(T) && Core.sizeof(T) > 0
end

# Can an object of this type get a reference to a tracked object that it did not have? Not if it is an array of plain data.
function bck_can_refer(@nospecialize t)
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) || return true
    bck_is_array(t) && return bck_kind(t.parameters[1]) === BCK_TRACKED
    (bck_is_memory(t) || bck_is_memoryref(t)) && return bck_kind(t.parameters[2]) === BCK_TRACKED
    (t === Task || t.name.module === Core && t.name !== Tuple.name) && return true
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        bck_kind(ft) === BCK_TRACKED && (ismutabletype(t) || bck_can_refer(ft)) && return true
    end
    return false
end

# May a finalizer for an object of type `t` reach something that a hint could free?
# It may run long after its object died, and in the newest world, where the function may have another method than the one that
# was checked. So only the type counts here, and not what the finalizer does.
bck_finalizer_reaches(@nospecialize t) =
    bck_can_refer(t) || (t = widenconst(t); bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t))

# The fields of a new object of type `t`, and of the objects in them, that hold a buffer which can be released
function bck_buffer_fields(@nospecialize(t), paths::Vector{Vector{Int}}=Vector{Int}[], path::Vector{Int}=Int[])
    t = widenconst(t)
    isa(t, DataType) && isconcretetype(t) && length(path) < 3 || return paths
    (bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t) || t === Task || bck_kind(t) !== BCK_TRACKED) && return paths
    # Types of Base may share their memory in ways that are not known here. These do not.
    n = t.name
    !bck_is_base(n.module) || n === Tuple.name || n === Base.Dict.body.body.name || n === Base.Set.body.name || n === Base.BitArray.body.name || return paths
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

const HINT_FINALIZE = 0x01 # run the finalizers of `var`
const HINT_BUFFER   = 0x02 # free the buffer of `var`
const HINT_FIELD    = 0x03 # free the buffer in the field `path` of `var`
const HINT_GROWN    = 0x04 # free the buffer that `var` had before the call `after`, if it has another one now

# The transfer function for one operation
function bck_reach_op!(R::BckReach, fn::BckFn, op::BckOp)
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
                m === M_BORROW || !any(a -> bck_can_refer(bck_vartype(fn, a)), S) || bck_join!(R, S, S)
                callee.ret == g && (result = S)
            end
        end
        dst > 0 && bck_define!(R, dst, result)
    elseif k === OP_FIN
        bck_finalizer_reaches(bck_vartype(fn, op.args[1])) && bck_join!(R, Int[ext], args)
    end
    return
end

function bck_reach_flow(fn::BckFn)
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
    while !isempty(work)
        i = popfirst!(work)
        b = fn.blocks[i]
        R = bck_copy(ins[i])
        b.handler == 0 || into!(b.handler, R)
        for op in b.ops
            bck_reach_op!(R, fn, op)
            b.handler == 0 || into!(b.handler, R)
        end
        for s in b.succs
            into!(s, R)
        end
    end
    return ins
end

# Could it be that something in the region `r` of `fn` shares the buffer of a `Vector` in the region? Follows what is passed
# to other methods. Arrays that refer to the same `Array` do not matter, they all see its new buffer.
const BCK_SAME_ARRAY = Symbol[:push!, :pushfirst!, :append!, :resize!, :sizehint!, :insert!, :deleteat!, :empty!, :setindex!, :fill!,
    :copyto!, :getindex, :iterate, :first, :last, :view, :pop!, :popfirst!, :reverse!, :sort!]
const BCK_GROWS = Symbol[:push!, :pushfirst!, :append!, :resize!, :sizehint!, :insert!]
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
                # an array that is alone cannot be put anywhere
                length(S) == 1 && callee.ret != g && bck_has_buffer(bck_vartype(fn, S[1])) && continue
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

# May the callee give the array in its parameter `g` another buffer?
function bck_may_grow(fn::BckFn, g::Int, seen::Vector{Tuple{BckFn,Int}}=Tuple{BckFn,Int}[])
    fn.mode[g] === M_MUT || return false
    fn.status === :trusted && return fn.mi !== nothing || contains_is(BCK_GROWS, bck_table_name(fn))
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
            bck_may_grow(callee, h, seen) && return true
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
                (k === OP_COPY && length(op.args) == 1 || t === u || bck_has_buffer(t) && bck_has_buffer(u)) || continue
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

"""
    bck_place_hints!(prog, fn)

Find where objects die that were created in `fn`, and put hints there. Only paths that return are considered. Where a whole
region dies, there is also a `release` in the certificate.
"""
function bck_place_hints!(prog::BckProgram, fn::BckFn)
    (fn.annotated && fn.status === :checked && fn.role === :call && isempty(fn.violations)) || return
    ir = fn.ir::IRCode
    undefined = bck_maybe_undefined(ir)
    bad = BitSet(); fins = BitSet()
    bck_signature!(fn, bad, fins)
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
    # The basic blocks that end in each block of the certificate, to find the predecessors of a block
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
    # The certificate: block => position => region => variables
    inserts = Base.Dict{Tuple{Int,Int,Int},Vector{Int}}()
    placed = Tuple{Tuple{Int,Int,Int},BckHint}[]
    function put!(key::Tuple{Int,Int,Int}, v::Int, certified::Bool, after::Int, before::Int, bb::Int, kind::UInt8, path::Vector{Int})
        if certified
            l = get!(Vector{Int}, inserts, key)
            contains_is(l, v) || push!(l, v)
        end
        push!(placed, (certified ? key : (0, 0, 0), BckHint(0, v, after, before, bb, kind === HINT_FINALIZE, kind, path)))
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
    reach = isempty(cands) ? BckReach[] : bck_reach_flow(fn)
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
    function putbuffers!(i::Int, j::Int, vs::Vector{BckCandidate}, R::BckReach, L::BitSet, near::BitSet, after::Int, before::Int, bb::Int, certify::Bool)
        done = BckCandidate[]
        for first_ in (true, false), c in Base.sort(vs; by = c -> fn.ssa[c.var], rev = true)
            v = c.var
            (v in near) == first_ || continue
            any(d -> d.class == c.class && bck_related(R, d.var, v), done) && continue
            push!(done, c)
            r = bck_region(fn, v)
            ok = certify && fn.pgroup[r] == 0 && !(r in bad) && !islive(L, r)
            isempty(c.paths) && put!((i, j, r), v, ok, after, before, bb, HINT_BUFFER, Int[])
            for p in c.paths
                put!((i, j, r), v, ok, after, before, bb, HINT_FIELD, p)
            end
        end
    end
    # At the end of each block, before the assignments of phi nodes: the candidates that are dead, and what is live
    enddead = Vector{BitSet}(undef, nb)
    for (i, b) in enumerate(fn.blocks)
        isassigned(reach, i) || continue
        c = length(b.ops)
        while c > 0 && b.ops[c].idx > 0 && isa(ir.stmts[b.ops[c].idx][:stmt], PhiNode)
            c -= 1
        end
        R = bck_copy(reach[i])
        U = copy(b.usable)
        for j = 1:c
            bck_reach_op!(R, fn, b.ops[j])
            bck_kill!(fn, b.ops[j], U)
            b.ops[j].dst > 0 && push!(U, b.ops[j].dst)
        end
        L = bck_live_out(fn, b)
        for j = length(b.ops):-1:c+1
            bck_op_uses!(L, b.ops[j])
        end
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
            hasreach && bck_reach_op!(R, fn, op)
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
    # old buffers of arrays that grow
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
                bck_has_buffer(t) && t <: Vector || continue
                Base.count(x -> x == g, callee.group) == 1 || continue
                r = bck_region(fn, v)
                (fn.pgroup[r] != 0 || r in bad) && continue
                bck_may_grow(callee, g) || continue
                callee.ret == g && op.dst > 0 && !(callee.mi === nothing) && continue
                get!(() -> bck_may_share(fn, r), shares, r) && continue
                push!(placed, ((0, 0, 0), BckHint(0, v, op.idx, 0, 0, false, HINT_GROWN, Int[])))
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
        push!(fn.hints, BckHint(haskey(ids, key) ? ids[key] : (id += 1), h.var, h.after, h.before, h.bb, h.fin, h.kind, h.path))
    end
    # The ordinary rules decide whether the certificate is right. If not, then it gets no hints for buffers: another value of
    # a loop may have been released already. Those hints are only checked in the optimized code, like all others that are not in
    # the certificate. If it is still wrong, then finalizers are not run early either.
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
    todo_ = Tuple{BckHint,Any,Any}[] # hint, object, its type
    for h in fn.hints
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
        name = h.fin ? :_finalize_hint : h.kind === HINT_GROWN ? :_growth_hint : h.kind === HINT_FIELD ? :_release_large_hint : :_release_hint
        f = getglobal(Base, name)
        args = Any[h.id, x]
        types = Any[Int, t]
        if h.kind === HINT_GROWN
            m, mt = bck_insert_memory!(ir, h, x, t, true)
            args = Any[h.id, m, x]
            types = Any[Int, mt, t]
        end
        r = findall(Tuple{typeof(f),types...}, method_table(interp); limit=1)
        (r === nothing || length(r) != 1) && continue
        stmt = Expr(:invoke, specialize_method(r[1]), GlobalRef(Base, name), args...)
        n = bck_insert!(ir, h, stmt, Nothing)
        ir[n][:flag] = IR_FLAG_NOTHROW
    end
    ir = compact!(ir)
    todo = Pair{Int,Any}[]
    helpers = IdDict{Any,Any}()
    for idx = 1:length(ir.stmts)
        stmt = ir.stmts[idx][:stmt]
        if bck_invokes(stmt, :_release_hint) || bck_invokes(stmt, :_release_large_hint) || bck_invokes(stmt, :_growth_hint)
            mi = stmt.args[1]::MethodInstance
            hir = get(helpers, mi, nothing)
            if hir === nothing
                hir, _ = typeinf_ircode(interp, mi, nothing)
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
    return isa(m, Method) && m.name === name && m.module === Base
end
function bck_foreign_name(@nospecialize stmt)
    isexpr(stmt, :foreigncall) || return Symbol("")
    n = stmt.args[1]
    isa(n, QuoteNode) && (n = n.value)
    isexpr(n, :tuple) && (n = n.args[1])
    isa(n, QuoteNode) && (n = n.value)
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
    :sort, :cumsum, :zeros, :ones, :permutedims]
# Methods of Base that return their first array
const BCK_FIRST = Symbol[:_cumsum!, :cumsum!, :accumulate!, :_accumulate!, :_accumulate1!, :accumulate_pairwise!, :fill!, :copyto!, :append!, :resize!, :sort!, :reverse!, :push!, :pushfirst!, :empty!,
    :map!, :permutedims!]

# The values that the result of a method of Base can share something with, or `nothing` if that is not known. The result is
# an array of plain data, and all arrays that go in are ones of Base, so nothing that a user wrote makes the result.
function bck_base_result(mi::MethodInstance, @nospecialize(rt), args::Vector{Any}, ir::IRCode)
    m = mi.def
    isa(m, Method) && bck_is_base(m) && bck_is_array(rt) && !bck_can_refer(rt) || return nothing
    fresh = contains_is(BCK_FRESH, m.name)
    fresh || contains_is(BCK_FIRST, m.name) || return nothing
    first = nothing
    for x in args
        t = widenconst(argextype(x, ir))
        t <: AbstractArray || continue
        isa(t, DataType) && (bck_is_array(t) || bck_is_base(t.name.module)) || return nothing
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
    byrole = get(prog.bykey, mi, nothing)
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
    t <: Ptr && return true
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
    n = length(ir.stmts)
    na = length(ir.argtypes)
    isaddr(@nospecialize t) = (t = widenconst(t); t !== Bottom && (bck_kind(t) === BCK_TRACKED || !Base.isempty(uniontypes(t)) &&
        any(u -> isa(u, DataType) && (u <: Ptr || bck_holds_ptr(u)), uniontypes(unwrap_unionall(t)))))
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
    nv = length(stmts)
    # In each block, the relation is only about the variables that occur in it. They have local numbers: `loc` maps a number
    # to the local one and `glob` maps back. After them come what a finalizer may use later, the exceptions that were caught and
    # are still on the stack, where `current_exceptions` finds them, and what is outside of the method.
    loc = zeros_int(nv)
    glob = Int[]
    gid(@nospecialize x) = isa(x, SSAValue) ? num[x.id] : isa(x, Argument) ? num[n+x.n] : 0
    id(@nospecialize x) = (g = gid(x); g == 0 ? 0 : loc[g])
    # Operands that are not variables, but lead to something that others can reach: globals and literals
    outside(@nospecialize x) = !(isa(x, SSAValue) || isa(x, Argument)) && bck_outside(x, ir)
    typeof_(v::Int) = v > length(glob) ? Any : (i = stmts[glob[v]]; widenconst(i > n ? ir.argtypes[i-n] : ir.stmts[i][:type]))
    nb = length(ir.cfg.blocks)
    # Values that may be the same array, because one is a copy of the other: `names` leads from each to one of them
    names = Int[i for i = 1:n+na]
    samearray(i::Int) = (while i != 0 && names[i] != i; names[i] = names[names[i]]; i = names[i]; end; i)
    index(@nospecialize x) = isa(x, SSAValue) ? x.id : isa(x, Argument) ? n + x.n : 0
    for i = 1:n
        stmt = ir.stmts[i][:stmt]
        isa(stmt, Union{PhiNode,PiNode,PhiCNode,UpsilonNode}) || continue
        for u in userefs(stmt)
            k = index(u[])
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
    # A `PhiCNode` is a slot that its upsilon nodes write to. Its handler reads what is there when it is entered.
    slots = IdDict{Int,Vector{Int}}()
    for i = 1:n
        stmt = ir.stmts[i][:stmt]
        isa(stmt, PhiCNode) && num[i] != 0 || continue
        for k = 1:length(stmt.values)
            isassigned(stmt.values, k) && isa(stmt.values[k], SSAValue) && push!(get!(Vector{Int}, slots, (stmt.values[k]::SSAValue).id), num[i])
        end
    end
    livein = bck_live_variables(ir, gid, catchof, slots)
    sum(L -> length(L) * length(L), livein; init=0) > BCK_MAX_PAIRS && return firsthint, "the method is too large"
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
        isa(f, IntrinsicFunction) && !contains_is(BCK_BAD_INTRINSICS, f) && return true
        f === Core.getfield && length(stmt.args) >= 3 || return false
        t = widenconst(argextype(stmt.args[2], ir))
        return bck_is_array(t) || bck_is_memory(t) || bck_is_memoryref(t)
    end
    # Does it load a field? After a buffer was released, objects that refer to it can still be read. What is loaded is followed.
    loads(@nospecialize stmt) = isexpr(stmt, :call) && callee(stmt) === Core.getfield && length(stmt.args) >= 3
    known = IdDict{Int,Any}()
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
        kept = R.n - 2
        exc = R.n - 1
        # In a handler, any function that is called can get what was caught from `current_exceptions`
        incatch = bck_has_relatives(R, exc)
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
        elseif isa(stmt, Union{PiNode,UpsilonNode}) && isdefined(stmt, :val) && outside(stmt.val)
            push!(args, ext)
        end
        result = args
        if isexpr(stmt, :call)
            f = callee(stmt)
            a(k::Int) = k > length(stmt.args) ? Int[] : outside(stmt.args[k]) ? Int[ext] : (v = id(stmt.args[k])) != 0 ? Int[v] : Int[]
            if f === Core.setfield! || f === Core.swapfield! || f === memoryrefset! || f === Core.memoryrefswap!
                bck_join!(R, a(2), a(f === Core.setfield! || f === Core.swapfield! ? 4 : 3))
            elseif f === Intrinsics.pointerset || f === Intrinsics.atomic_pointerset || f === Intrinsics.atomic_pointerswap
                bck_join!(R, a(2), a(3))
            elseif f === getglobal || f === Core.getglobal_partition
                result = Int[ext]
            elseif bck_writes_global(f)
                bck_join!(R, Int[ext], args)
                result = Int[ext]
            elseif f === Core.finalizer
                length(stmt.args) >= 3 && !bck_finalizer_reaches(argextype(stmt.args[3], ir)) || bck_join!(R, Int[kept], args)
            elseif isa(f, IntrinsicFunction) ? !contains_is(BCK_BAD_INTRINSICS, f) || f === Intrinsics.pointerref :
                    f === Core.getfield || f === memoryrefget || f === memoryrefnew || f === typeassert || f === Core.ifelse ||
                    f === Core.tuple || f === compilerbarrier || f === Core.sizeof || f === memoryrefoffset || f === isdefined ||
                    f === memoryref_isassigned || f === (===) || f === isa || f === typeof || f === donotdelete || f === throw ||
                    f === nfields || f === Core.memorynew
                # an address that comes from nowhere, or was stored where others can change it
                t = widenconst(ir.stmts[i][:type])
                isa(f, IntrinsicFunction) && t !== Bottom && t <: Ptr && isempty(args) && (result = Int[ext])
                f === Intrinsics.pointerref && isaddr(t) && (result = Int[args..., ext])
            else
                incatch && push!(args, exc, ext)
                bck_join!(R, args, args)
            end
        elseif isexpr(stmt, :invoke) && !bck_is_finhint(stmt) && ir.stmts[i][:type] !== Bottom
            fn = get!(() -> bck_known_callee(prog, stmt.args[1], widenconst(ir.stmts[i][:type])), known, i)
            if fn !== nothing && length(stmt.args) - 1 == length((fn::BckFn).params)
                fn = fn::BckFn
                result = fn.ret == RET_NEW && fn.created ? Int[] : Int[ext]
                for g = 1:length(fn.group)
                    fn.group[g] == g || continue
                    S = Int[]
                    for q = 1:length(fn.group)
                        fn.group[q] == g && (v = id(stmt.args[q+1])) != 0 && push!(S, v)
                    end
                    isempty(S) && continue
                    fn.mode[g] === M_MOVE && bck_join!(R, Int[ext], S)
                    fn.mode[g] === M_BORROW || !any(v -> bck_can_refer(typeof_(v)), S) || bck_join!(R, S, S)
                    fn.ret == g && (result = S)
                end
                if fn.keeps
                    bck_join!(R, Int[kept], args)
                    result = Int[result..., kept]
                end
                if incatch
                    any(v -> bck_can_refer(typeof_(v)), args) && bck_join!(R, Int[exc], args)
                    result = Int[result..., exc]
                end
            else
                mi = stmt.args[1]
                isa(mi, CodeInstance) && (mi = get_ci_mi(mi))
                closed = isa(mi, MethodInstance) && isa(mi.def, Method) && bck_is_base(mi.def) &&
                    (prog === nothing || bck_not_closed(prog::BckProgram, mi.specTypes, true,
                        bck_own_types(Any[widenconst(argextype(x, ir)) for x in stmt.args[2:end]])) === nothing)
                plain = closed && (mi::MethodInstance).def.name !== :_take! && !any(v -> bck_can_refer(typeof_(v)), args)
                incatch && push!(args, exc, ext)
                plain && !incatch ||
                    bck_join!(R, args, closed ? args : Int[args..., ext])
                isa(mi, MethodInstance) && isa(mi.def, Method) && mi.def.name === :finalizer &&
                    any(v -> v != exc && bck_finalizer_reaches(typeof_(v)), args) && bck_join!(R, Int[kept], args)
                if closed
                    of = bck_base_result(mi, widenconst(ir.stmts[i][:type]), stmt.args[3:end], ir)
                    of === nothing || (result = Int[id(x) for x in of if id(x) != 0])
                end
            end
        elseif isexpr(stmt, :foreigncall)
            name = bck_foreign_name(stmt)
            if bck_is_release(stmt)
                result = Int[]
            elseif contains_is(BCK_FOREIGN, name) || name === :jl_alloc_string
                contains_is(BCK_FOREIGN_NEW, name) && !any(v -> bck_can_refer(typeof_(v)), args) && (result = Int[])
            else
                incatch && push!(args, exc, ext)
                bck_join!(R, args, args)
                # not known where this comes from
                result = name === :malloc || name === :calloc ? Int[] : Int[args..., ext]
            end
        elseif isexpr(stmt, :new) || isexpr(stmt, :gc_preserve_begin) || isa(stmt, Union{PiNode,UpsilonNode,PhiCNode,SSAValue,Argument})
        elseif isa(stmt, Union{GlobalRef,Core.BindingPartition,QuoteNode})
            result = outside(stmt) ? Int[ext] : Int[]
        elseif isexpr(stmt, :the_exception)
            result = Int[exc, ext]
        elseif isexpr(stmt, :(=)) # a global
            bck_join!(R, Int[ext], args)
        elseif isa(stmt, Expr) && !bck_is_finhint(stmt)
            bck_join!(R, args, args)
        end
        d == 0 || bck_define!(R, d, result)
        return
    end
    function thrown(R::BckReach, i::Int, @nospecialize(stmt))
        isa(stmt, Expr) && !has_flag(ir.stmts[i], IR_FLAG_NOTHROW) && !bck_is_release(stmt) || return R
        S = bck_copy(R)
        for u in userefs(stmt)
            v = id(u[])
            v == 0 || bck_eachbit(b -> bck_relate!(S, S.n - 1, b), R.bits, (v - 1) * S.w, S.w)
        end
        return S
    end
    # Does the statement remove the last exception from the stack?
    function pops(@nospecialize stmt)
        isexpr(stmt, :pop_exception) && handlers !== nothing || return false
        t = stmt.args[1]
        return isa(t, SSAValue) && isa(ir.stmts[t.id][:stmt], EnterNode) && handlers.handler_at[t.id][2] == 0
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
        push!(from, R.n - 2, R.n - 1, R.n)
        S = BckReach(m + 3)
        Q = BitSet()
        for k = 1:m+3
            from[k] == 0 && continue
            for l = 1:k
                from[l] != 0 && bck_related(R, from[k], from[l]) && bck_relate!(S, k, l)
            end
            if k <= m && from[k] <= length(glob) && glob[from[k]] in K
                push!(Q, L[k])
                killer[L[k]] = killer[glob[from[k]]]
            end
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
    ins[1] = S1 = BckReach(length(livein[1]) + 3)
    for (k, g) in enumerate(livein[1])
        stmts[g] > n || continue
        bck_relate!(S1, k, S1.n)
        for l = 1:k
            stmts[livein[1][l]] > n && bck_relate!(S1, k, l)
        end
    end
    bck_relate!(S1, S1.n - 1, S1.n - 1)
    bck_relate!(S1, S1.n - 2, S1.n - 2)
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
        R = BckReach(length(glob) + 3)
        exc = R.n - 1
        S = ins[b]
        for k = 1:S.n, l = 1:k
            bck_related(S, k, l) && bck_relate!(R, k > length(L) ? k - S.n + R.n : k, l > length(L) ? l - S.n + R.n : l)
        end
        for i in ir.cfg.blocks[b].stmts
            stmt = ir.stmts[i][:stmt]
            isa(stmt, Union{PhiNode,PhiCNode}) && continue # done at the end of the predecessors, or by upsilon nodes
            if isa(stmt, UpsilonNode)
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
            (bck_invokes(stmt, :_release_hint) || bck_invokes(stmt, :_release_large_hint) || bck_invokes(stmt, :_growth_hint)) && return i, "it was not inlined"
            hint = bck_is_release(stmt) ? stmt.args[6] : bck_is_finhint(stmt) ? stmt.args[4] : nothing
            cells && killed != 0 && hint !== nothing && return killer[killed], bck_str("statement ", i, " may clear it again: ", stmt)
            cells && !bck_is_cell_free(stmt) && (hint = nothing)
            if hint !== nothing
                j = id(hint)
                j == 0 && return i, "it is not known what it clears"
                bck_related(R, j, R.n) && return i, "it clears something that the caller has"
                bck_related(R, j, exc) && return i, "it clears something that a caught exception may refer to"
                bck_is_finhint(stmt) || bck_related(R, j, R.n - 2) && return i, "it clears something that a finalizer may use later"
                growth = bck_is_growth(stmt)
                for v = 1:length(glob)
                    bck_related(R, j, v) || continue
                    # The array has another buffer now. Only what was taken out of it before can still be the old one.
                    # That is also an array which shared the buffer. The one that grew may have several names.
                    growth && !bck_holds_buffer(typeof_(v)) &&
                        !(bck_is_array(typeof_(v)) && samearray(stmts[glob[v]]) != samearray(grown(stmt)) && bck_memory_type(typeof_(v)) === mt(stmt)) && continue
                    glob[v] in K && bck_is_finhint(ir.stmts[killer[glob[v]]][:stmt]) || (killer[glob[v]] = i)
                    push!(K, glob[v])
                end
                transfer!(R, i, stmt)
            else
                killed != 0 && !header(stmt) && !(loads(stmt) && !(cells && bck_is_memory(widenconst(argextype(stmt.args[2], ir)))) && bck_is_release(ir.stmts[killer[killed]][:stmt])) && return killer[killed], bck_str("statement ", i, " may use what it clears: ", stmt)
                pops(stmt) ? (bck_forget!(R, exc); bck_relate!(R, exc, exc)) : transfer!(R, i, stmt)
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

bck_writes_global(@nospecialize f) = f === setglobal! || f === Core.swapglobal! || f === Core.modifyglobal! || f === Core.replaceglobal! ||
    f === Core.setglobalonce! || f === Core.setglobal_partition || f === Core.swapglobal_partition || f === Core.modifyglobal_partition ||
    f === Core.replaceglobal_partition || f === Core.setglobalonce_partition
# The variables that each block, or one after it, may use, but that get their value before it. Those of phi nodes are among
# them, and those that a handler uses are live from the start of each block that can go there. `gid` gives numbers.
function bck_live_variables(ir::IRCode, gid, catchof, slots::IdDict{Int,Vector{Int}})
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
            d == 0 || push!(uses[b], d)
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

# Could a value of this type be a reference to the memory of an array itself, or an address in it?
function bck_holds_buffer(@nospecialize t)
    isa(t, DataType) && isconcretetype(t) || return true
    (bck_is_memory(t) || bck_is_memoryref(t) || bck_kind(t) !== BCK_TRACKED) && return true
    (bck_is_array(t) || ismutabletype(t)) && return false
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        bck_kind(ft) === BCK_PLAIN && !bck_holds_ptr(ft) && continue
        bck_holds_buffer(ft) && return true
    end
    return false
end
bck_holds_ptr(@nospecialize t) = !isa(t, Type) || t !== Bottom

function bck_holds_ptr(t::DataType)
    t <: Ptr && return true
    isconcretetype(t) || return false
    for i = 1:fieldcount(t)
        ft = fieldtype(t, i)
        isa(ft, DataType) && (ft <: Ptr || bck_holds_ptr(ft)) && return true
    end
    return false
end

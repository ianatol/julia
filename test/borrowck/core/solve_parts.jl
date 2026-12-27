# The functions of solve.jl, compared with a second way to find the solution, and what the messages say.
#
#     julia test/borrowck/core/solve_parts.jl [random=N]
using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    load_core()
end

module SolveParts
using Test
using ..BorrowCoreTest
using Random: Xoshiro
const BC = BorrowCoreTest.CORE[]
const C = BorrowCoreTest.C
const N_RANDOM = (i = findfirst(startswith("random="), ARGS); i === nothing ? 3000 : parse(Int, ARGS[i][8:end]))

#####################
# The second solver #
#####################

# A function as plain data. `reg[v]` is the number of the region of `v`. All sets are found by going over everything until nothing changes
mutable struct Fn
    fixed::Bool
    nargs::Int
    params::Vector{Int}
    origin::Vector{Int}
    mode::Vector{Int}
    group::Vector{Int}
    ret::Int
    blocks::Vector{Any}
    reg::Vector{Int}
    missing_::Vector{BitSet}        # for each block: the variables that may not be used on some way. Also ways from blocks that cannot be reached count (R9)
end
Fn(c) = Fn(c.annotated || c.status === :trusted, length(c.argtypes), copy(c.params), copy(c.origin), Int.(c.mode), copy(c.group), c.ret,
    Any[(; ops=[(; kind=op.kind, idx=op.idx, dst=op.dst, args=copy(op.args), fn=op.fn) for op in b.ops], succs=copy(b.succs), handler=b.handler, ret=b.term === BC.TERM_RET, retv=b.retv, retidx=b.retidx) for b in c.blocks],
    collect(1:length(c.vars)), BitSet[])

in_region(f::Fn, v::Int) = Int[i for i in eachindex(f.params) if f.params[i] != 0 && f.reg[f.params[i]] == f.reg[v]]
region_mode(f::Fn, v::Int) = maximum(f.mode[in_region(f, v)]; init=0)

# Returns (functions, is there a contradiction between two arguments with a signature)
function second_solution(L)
    fs = Fn[Fn(c) for c in L.cfns]
    conflict, changed = false, true
    function same!(f, a, b)
        (a == 0 || b == 0 || f.reg[a] == f.reg[b]) && return
        if f.fixed && !isempty(in_region(f, a)) && !isempty(in_region(f, b))
            conflict = true
        else
            replace!(f.reg, f.reg[a] => f.reg[b])
            changed = true
        end
    end
    function atleast!(f, v, mode)
        f.fixed && return
        for i in in_region(f, v)
            f.mode[i] < mode && (f.mode[i] = mode; changed = true)
        end
    end
    for f in fs, i in eachindex(f.params), j in 1:i-1
        # what the signature says already
        f.params[i] != 0 && f.group[i] == f.group[j] && replace!(f.reg, f.reg[f.params[i]] => f.reg[f.params[j]])
    end
    while changed
        changed = false
        for f in fs
            for b in f.blocks, op in b.ops
                if op.kind in (BC.OP_ALLOC, BC.OP_COPY, BC.OP_LOAD)
                    foreach(a -> same!(f, op.dst, a), op.args)
                elseif op.kind === BC.OP_STORE
                    same!(f, op.args...)
                end
                op.kind in (BC.OP_STORE, BC.OP_WRITE) && atleast!(f, op.args[1], Int(BC.MODE_M))
                op.kind === BC.OP_RELEASE && foreach(a -> atleast!(f, a, Int(BC.MODE_V)), op.args)
                op.kind === BC.OP_CALL || continue
                g = fs[op.fn]
                for i in eachindex(op.args)
                    a = op.args[i]
                    a == 0 && continue
                    region_mode(g, g.params[i]) >= Int(BC.MODE_M) && atleast!(f, a, region_mode(g, g.params[i]))
                    g.ret > 0 && g.reg[g.params[g.ret]] == g.reg[g.params[i]] && same!(f, op.dst, a)
                    for j in 1:i-1
                        c = op.args[j]
                        c == 0 && continue
                        if g.reg[g.params[i]] == g.reg[g.params[j]]
                            same!(f, a, c)
                        elseif !g.fixed && j > g.nargs && g.origin[i] == g.origin[j] && f.reg[a] == f.reg[c] && max(region_mode(g, g.params[i]), region_mode(g, g.params[j])) > Int(BC.MODE_B)
                            same!(g, g.params[i], g.params[j])
                        end
                    end
                end
            end
            results = Int[b.retv for b in f.blocks if b.ret && b.retv != 0]
            if f.ret != BC.RET_NONE && !isempty(results)
                foreach(v -> same!(f, f.fixed ? (f.ret > 0 ? f.params[f.ret] : 0) : results[1], v), results)
                if !f.fixed
                    ret = first([in_region(f, results[1]); BC.RET_NEW])
                    ret == f.ret || (f.ret = ret; changed = true)
                end
            end
            # all parameters of a region have the same mode
            for i in eachindex(f.params)
                !f.fixed && f.params[i] != 0 && atleast!(f, f.params[i], region_mode(f, f.params[i]))
            end
        end
    end
    foreach(f -> missing!(fs, f), fs)
    return fs, conflict
end

# The regions that an operation gives up
given_up(fs, f, op) = op.kind === BC.OP_RELEASE ? Int[f.reg[a] for a in op.args] :
    op.kind === BC.OP_CALL ? Int[f.reg[a] for (i, a) in enumerate(op.args) if a != 0 && region_mode(fs[op.fn], fs[op.fn].params[i]) == Int(BC.MODE_V)] : Int[]

function missing!(fs, f::Fn)
    isempty(f.blocks) && return
    append!(f.missing_, [BitSet() for _ in f.blocks])
    union!(f.missing_[1], setdiff(eachindex(f.reg), f.params))
    before = nothing
    while before != (before = sum(length, f.missing_))
        for (i, b) in enumerate(f.blocks)
            M = copy(f.missing_[i])
            to(j) = union!(f.missing_[j], M)
            b.handler == 0 || to(b.handler)
            for op in b.ops
                union!(M, findall(in(given_up(fs, f, op)), f.reg))
                b.handler == 0 || to(b.handler)
                delete!(M, op.dst)
            end
            foreach(to, b.succs)
        end
    end
end

# The rules R of interface.md, as pairs of the kind of violation and the statement
function second_violations(fs, f::Fn)
    out = Set{Tuple{Symbol,Int}}()
    for (i, b) in enumerate(f.blocks)
        M = copy(f.missing_[i])
        for op in b.ops
            bad(rule) = push!(out, (rule, op.idx))
            changeable(a, mode) = isempty(in_region(f, a)) || region_mode(f, a) >= mode
            any(in(M), op.args) && bad(:use_after_move)
            op.kind in (BC.OP_STORE, BC.OP_WRITE) && !changeable(op.args[1], Int(BC.MODE_M)) && bad(:read_only)
            op.kind === BC.OP_RELEASE && !all(a -> changeable(a, Int(BC.MODE_V)), op.args) && bad(:not_owned)
            if op.kind === BC.OP_CALL
                g = fs[op.fn]
                g.ret == BC.RET_NONE && op.dst != 0 && bad(:unsupported)
                for (x, a) in enumerate(op.args)
                    a == 0 && continue
                    m = region_mode(g, g.params[x])
                    m >= Int(BC.MODE_M) && !changeable(a, m) && bad(m == Int(BC.MODE_M) ? :read_only : :not_owned)
                    for (y, c) in enumerate(op.args[1:x-1])
                        c != 0 && f.reg[a] == f.reg[c] && g.reg[g.params[x]] != g.reg[g.params[y]] && max(m, region_mode(g, g.params[y])) > Int(BC.MODE_B) && bad(:aliased_arguments)
                    end
                end
            end
            union!(M, findall(in(given_up(fs, f, op)), f.reg))
            delete!(M, op.dst)
        end
        if b.ret && b.retv != 0
            b.retv in M && push!(out, (:use_after_move, b.retidx))
            r = in_region(f, b.retv)
            f.ret == BC.RET_NONE || f.ret == BC.RET_NEW && !isempty(r) && region_mode(f, b.retv) != Int(BC.MODE_V) || f.ret > 0 && first([r; 0]) != f.ret ? push!(out, (:signature, b.retidx)) : nothing
        end
    end
    return out
end

# The first difference, or ""
function difference(L)
    fs, conflict = second_solution(L)
    invokelatest(BC.solve!, L)
    conflict && return any(v -> v.rule === :signature, (v for c in L.cfns for v in c.violations)) ? "" : "no contradiction"
    for (c, f) in zip(L.cfns, fs)
        n = eachindex(c.vars)
        all(v -> c.vars[c.vars[v].parent].parent == c.vars[v].parent, n) || return "function $(c.number): a region without a root"
        all(((v, w),) -> (BC.region(c, v) == BC.region(c, w)) == (f.reg[v] == f.reg[w]), Iterators.product(n, n)) || return "function $(c.number): regions"
        tracked = findall(!=(0), f.params)
        c.group == [i in tracked ? first(in_region(f, f.params[i])) : 0 for i in eachindex(f.params)] || return "function $(c.number): groups $(c.group)"
        all(i -> c.mode[i] == region_mode(f, f.params[i]), tracked) && all(i -> i in tracked || c.mode[i] === BC.MODE_VALUE, eachindex(c.mode)) || return "function $(c.number): modes $(c.mode)"
        c.ret == f.ret || return "function $(c.number): result $(c.ret), not $(f.ret)"
        for (i, b) in enumerate(c.blocks)
            b.usable == setdiff(BitSet(n), f.missing_[i]) || return "function $(c.number): usable in block $i"
        end
        got, want = Set((v.rule, v.idx) for v in c.violations), second_violations(fs, f)
        got == want || return "function $(c.number): violations $got, not $want"
        allunique((v.rule, v.idx, v.text) for v in c.violations) || return "function $(c.number): a violation twice"
    end
    return ""
end

##################
# Random ledgers #
##################

const KEY = Ref{Any}()
function new_ledger()
    mi = C.specialize_method(C._findsup(Tuple{typeof(BorrowCoreTest._dummy)}, nothing, Base.get_world_counter())[1])
    return BC.Ledger(Base.get_world_counter(), BC.FnKey(mi), BC.RowTable())
end

function add_fn!(L, nv::Int; params::Vector{Int}=Int[], nargs::Int=length(params), origin::Vector{Int}=collect(eachindex(params)), mode::Vector{UInt8}=fill(BC.MODE_B, length(params)), group::Vector{Int}=collect(eachindex(params)),
                 ret::Int=BC.RET_NONE, annotated::Bool=false, status::Symbol=:checked, key=L.entry, ssa::Vector{Int}=zeros(Int, nv))
    c = BC.CFn(length(L.cfns) + 1, "f$(length(L.cfns) + 1)", status, key; annotated, argtypes=Any[Any for _ in 1:nargs])
    foreach(v -> push!(c.vars, BC.Var(v, ssa[v], Any)), 1:nv)
    append!(c.params, params); append!(c.origin, origin)
    append!(c.group, Int[params[i] == 0 ? 0 : group[i] for i in eachindex(params)])
    append!(c.mode, UInt8[params[i] == 0 ? BC.MODE_VALUE : mode[group[i]] for i in eachindex(params)])
    c.ret = ret
    push!(L.cfns, c)
    return c
end
function add_block!(c, ops::Vector; succs::Vector{Int}=Int[], handler::Int=0, term=isempty(succs) ? BC.TERM_RET : BC.TERM_GOTO, retv::Int=0, retidx::Int=0)
    b = BC.Block(handler)
    append!(b.ops, ops); append!(b.succs, succs)
    b.term, b.retv, b.retidx = term, retv, retidx
    push!(c.blocks, b)
    return b
end
alloc(i, d, vs...) = BC.Op(BC.OP_ALLOC, i, d, Int[vs...])
copy_(i, d, vs...) = BC.Op(BC.OP_COPY, i, d, Int[vs...])
load(i, d, v) = BC.Op(BC.OP_LOAD, i, d, Int[v])
store(i, v, w) = BC.Op(BC.OP_STORE, i, 0, Int[v, w])
read_(i, v) = BC.Op(BC.OP_READ, i, 0, Int[v])
write_(i, v) = BC.Op(BC.OP_WRITE, i, 0, Int[v])
release(i, vs...) = BC.Op(BC.OP_RELEASE, i, 0, Int[vs...])
call(i, fn, d, vs...) = BC.Op(BC.OP_CALL, i, d, Int[vs...]; fn)

function random_fn!(L, rng)
    nargs, nparts = rand(rng, 0:3), rand(rng) < 0.3 ? rand(rng, 1:3) : 0
    np = nargs + nparts
    nv = np + rand(rng, 1:4)
    annotated, trusted = nparts == 0 && rand(rng) < 0.3, nparts == 0 && !isempty(L.cfns) && rand(rng) < 0.2
    params = Int[i <= nargs && (rand(rng) < 0.15 || nparts > 0 && i == 1) ? 0 : i for i in 1:np]
    group = collect(1:np)
    fixed = annotated || trusted
    for i in 2:np
        j = rand(rng, 1:i-1)
        fixed && params[i] != 0 && params[j] != 0 && rand(rng) < 0.3 && (group[i] = group[j])
    end
    groups = Int[g for (i, g) in enumerate(group) if g == i && params[i] != 0]
    ret = !fixed ? rand(rng, [BC.RET_NONE, BC.RET_NEW, BC.RET_NEW]) : isempty(groups) || rand(rng, Bool) ? rand(rng, [BC.RET_NONE, BC.RET_NEW]) : rand(rng, groups)
    return add_fn!(L, trusted ? np : nv; params, nargs, origin=Int[i <= nargs ? i : rand(rng, 1:2) for i in 1:np], mode=rand(rng, fixed ? [BC.MODE_B, BC.MODE_M, BC.MODE_V] : [BC.MODE_B], np), group, ret, annotated, status=trusted ? :trusted : :checked)
end
function random_body!(L, c, rng)
    c.status === :trusted && return
    nv, nb = length(c.vars), rand(rng, 1:5)
    # most operands have a value, so that not everything is a violation
    defined = Int[p for p in c.params if p != 0]
    var() = isempty(defined) || rand(rng) < 0.05 ? rand(rng, 1:nv) : rand(rng, defined)
    new() = (d = rand(rng, 1:nv); push!(defined, d); d)
    for b in 1:nb
        ops = Any[]
        for j in 1:rand(rng, 0:4)
            i, k = 10b + j, rand(rng, 1:12)
            if k >= 9
                f = rand(rng, eachindex(L.cfns))
                g = L.cfns[f]
                push!(ops, call(i, f, g.ret == BC.RET_NONE ? (rand(rng) < 0.02 ? var() : 0) : rand(rng, Bool) ? new() : 0, Int[p == 0 || rand(rng) < 0.1 ? 0 : var() for p in g.params]...))
            else
                push!(ops, k <= 2 ? alloc(i, new(), (rand(rng, Bool) ? [var()] : Int[])...) : k == 3 ? copy_(i, new(), var(), var()) : k == 4 ? load(i, new(), var()) : k == 5 ? store(i, var(), var()) : k == 6 ? read_(i, var()) :
                    k == 7 ? write_(i, var()) : (x = rand(rng, Bool) ? [var()] : [var(), var()]; rand(rng) < 0.6 && setdiff!(defined, x); release(i, x...)))
            end
        end
        succs = nb == 1 || b == nb || rand(rng) < 0.2 ? Int[] : unique(rand(rng, 2:nb, rand(rng, 1:2)))
        term = !isempty(succs) ? BC.TERM_GOTO : rand(rng) < 0.8 ? BC.TERM_RET : BC.TERM_THROW
        retv = term === BC.TERM_RET && (c.ret != BC.RET_NONE || rand(rng) < 0.05) && rand(rng) < 0.8 ? var() : 0
        add_block!(c, ops; succs, term, retv, retidx=10b + 9, handler=nb > 1 && rand(rng) < 0.3 ? rand(rng, 2:nb) : 0)
    end
end

# What messages say. The arguments have the names of the slots of a method, and `f` is the first function
module Names
target(v, w, n::Int, rest...) = 1
unnamed(::Vector{Int}, w) = 1
callee(x, y) = 1
named(v, w) = 1
end
key(f, types...) = BC.FnKey(C.specialize_method(C._findsup(Tuple{typeof(f),types...}, nothing, Base.get_world_counter())[1]))
const VI = Vector{Int}
const B, M, V, Z = BC.MODE_B, BC.MODE_M, BC.MODE_V, BC.MODE_VALUE
function texts(build)
    L = new_ledger()
    build(L)
    invokelatest(BC.solve!, L)
    return [(v.rule, v.idx, v.other, v.text) for c in L.cfns for v in c.violations]
end
# `f(self, v, w, n)` with two variables more, and `callee(self, x, y)`
target!(L; f=Names.target, mode=[Z, B, B, Z], annotated=true, args...) =
    add_fn!(L, 6; params=[0, 2, 3, 0], mode, annotated, key=key(f, (f === Names.target ? (VI, VI, Int) : (VI, VI))...), ssa=[0, -2, -3, 0, 7, 0], args...)
callee!(L, m1, m2; args...) = add_fn!(L, 3; params=[0, 2, 3], mode=[Z, m1, m2], annotated=true, status=:trusted, key=key(Names.callee, VI, VI), ssa=[0, -2, -3], args...)

@testset "the parts of the solver" begin

@testset "random" begin
    rng = Xoshiro(7)
    differences, clean = String[], 0
    for i in 1:N_RANDOM
        L = new_ledger()
        foreach(_ -> random_fn!(L, rng), 1:rand(rng, 1:4))
        foreach(c -> random_body!(L, c, rng), L.cfns)
        d = invokelatest(difference, L)
        isempty(d) || push!(differences, "$i: $d")
        clean += !invokelatest(BC.violated, L)
        length(differences) > 3 && break
    end
    @test differences == []
    @test clean > N_RANDOM ÷ 20 || length(differences) > 0
end

@testset "messages" begin
    one(ops...; args...) = texts(L -> add_block!(target!(L; args...), Any[ops...]))
    calls(m1, m2, ops...; to=(;), args...) = texts(L -> (c = target!(L; args...); callee!(L, m1, m2; to...); add_block!(c, Any[ops...])))
    result(v; args...) = texts(L -> add_block!(target!(L; args...), Any[alloc(1, 5)]; retv=v, retidx=9))
    borrowed(what, x="v") = "$what something that `$x` may refer to, which is only borrowed. Declare `$x=:mut`"
    owned(what, x="v") = "$what something that `$x` may refer to, which belongs to the caller. Declare `$x=:move`"
    @test one(read_(1, 2), read_(2, 3)) == []
    @test one(write_(1, 2)) == one(alloc(0, 5), store(1, 2, 5)) == [(:read_only, 1, 0, borrowed("this changes"))]
    @test one(write_(1, 3)) == [(:read_only, 1, 0, borrowed("this changes", "w"))]
    @test one(release(1, 2)) == one(release(1, 2); mode=[Z, M, B, Z]) == [(:not_owned, 1, 0, owned("this drops"))]
    # every violation is there once for a statement
    @test one(write_(1, 2), write_(1, 2), write_(2, 2)) == [(:read_only, 1, 0, borrowed("this changes")), (:read_only, 2, 0, borrowed("this changes"))]
    @test one(write_(1, 2), write_(1, 3)) == [(:read_only, 1, 0, borrowed("this changes")), (:read_only, 1, 0, borrowed("this changes", "w"))]
    @test one(read_(1, 5), release(2, 2)) == [(:use_after_move, 1, 0, "a value may not have a value here"), (:not_owned, 2, 0, owned("this drops"))]
    @test one(write_(1, 3), read_(1, 5), release(1, 2)) == [(:read_only, 1, 0, borrowed("this changes", "w")), (:use_after_move, 1, 0, "a value may not have a value here"), (:not_owned, 1, 0, owned("this drops"))]
    @test calls(M, B, call(1, 2, 0, 0, 2, 3)) == [(:read_only, 1, 0, borrowed("the call of `callee` may change"))]
    @test calls(V, B, call(1, 2, 0, 0, 2, 3)) == [(:not_owned, 1, 0, owned("the call of `callee` takes"))]
    @test calls(B, V, call(1, 2, 0, 0, 2, 3)) == [(:not_owned, 1, 0, owned("the call of `callee` takes", "w"))]
    @test one(BC.Op(0x63, 1, 0, Int[])) == [(:unsupported, 1, 0, "an unknown operation")]
    @test calls(B, B, call(1, 2, 0, 0, 2)) == [(:unsupported, 1, 0, "the number of arguments of `callee` is wrong")]
    @test calls(B, B, call(1, 2, 0, 3, 2, 0)) == [(:unsupported, 1, 0, "an argument of `callee` refers to an object, but the parameter does not")]
    @test calls(B, B, call(1, 2, 5, 0, 2, 3)) == [(:unsupported, 1, 0, "the result of `callee` is not known")]
    # two arguments in one region
    alias(x) = "the arguments `x` and `y` of `callee` may refer to the same object, but `$x` is changed or given away"
    @test calls(B, B, alloc(1, 5), call(2, 2, 0, 0, 5, 5)) == [] && calls(M, B, alloc(1, 5), call(2, 2, 0, 0, 5, 5)) == [(:aliased_arguments, 2, 0, alias("x"))]
    @test calls(B, M, alloc(1, 5), call(2, 2, 0, 0, 5, 5)) == calls(M, M, alloc(1, 5), call(2, 2, 0, 0, 5, 5)) == calls(B, V, alloc(1, 5), call(2, 2, 0, 0, 5, 5)) == [(:aliased_arguments, 2, 0, alias("y"))]
    # two arguments of the function that become one
    link(a, b) = "this may link `$a` and `$b`, but the signature does not say so. Declare `$b=into($a)`"
    @test one(alloc(1, 5, 2, 3)) == one(alloc(1, 5, 3, 2)) == [(:signature, 1, 0, link("v", "w"))]
    @test one(store(1, 3, 2); mode=[Z, M, M, Z]) == one(store(1, 2, 3); mode=[Z, M, M, Z]) == [(:signature, 1, 0, link("v", "w"))]
    @test one(store(1, 3, 2); mode=[Z, M, M, Z], group=[1, 2, 2, 4]) == [] && one(store(1, 3, 2); annotated=false) == []
    @test calls(B, B, call(1, 2, 0, 0, 2, 3); to=(; group=[1, 2, 2])) == [(:signature, 1, 0, link("v", "w"))]
    @test calls(B, B, copy_(1, 5, 2), call(2, 2, 5, 0, 0, 3); to=(; ret=3)) == [(:signature, 2, 0, link("v", "w"))] && calls(B, B, copy_(1, 5, 2), call(2, 2, 5, 0, 2, 3); to=(; ret=2)) == []
    # the result
    @test result(5; ret=BC.RET_NEW) == [] && result(5) == [(:signature, 9, 0, "the function returns something that refers to an object")]
    @test result(2; ret=BC.RET_NEW) == [(:signature, 9, 0, "the result may refer to `v`, but the signature promises a new object. Declare `ret=:v`, or return a copy")] && result(2; ret=BC.RET_NEW, mode=[Z, V, B, Z]) == []
    @test result(3; ret=2) == [(:signature, 9, 0, "the result may not be in the region of `v`, as the signature says")] && result(2; ret=2) == result(5; ret=2) == []
    @test result(6; ret=BC.RET_NEW) == [(:use_after_move, 9, 0, "a value may not have a value here")]
    # names of arguments
    @test one(write_(1, 2); f=Names.unnamed) == [(:read_only, 1, 0, borrowed("this changes", "argument 1"))]
    @test texts(L -> add_block!(add_fn!(L, 1; params=[1], annotated=true, ssa=[-1], key=key(Names.callee, VI, VI)), Any[write_(1, 1)])) == [(:read_only, 1, 0, borrowed("this changes", "the called object"))]
    # an argument without a slot
    @test texts(L -> add_block!(add_fn!(L, 5; params=[1, 2, 3, 4, 5], annotated=true, ssa=[0, 0, 0, 0, -5], key=key(Names.callee, VI, VI)), Any[write_(1, 5)])) == [(:read_only, 1, 0, borrowed("this changes", "?"))]
    @test texts(L -> add_block!(add_fn!(L, 4; params=[0, 2, 3, 4], nargs=3, origin=[1, 2, 3, 3], annotated=true, ssa=[0, -2, -3, -3], key=key(Names.callee, VI, VI)), Any[write_(1, 4)])) == [(:read_only, 1, 0, borrowed("this changes", "y"))]
end

# Why a variable is not usable: the operation that gave it up, on some way to here
@testset "what gave it up" begin
    dropped(x="`v`", with="") = "$x is used after it was dropped$with"
    moved(x="`v`", with="") = "$x is used after it was moved to `callee`$with"
    together(x) = ", together with $x, which may refer to it"
    # blocks: (operations, successors, handler)
    function blocks(bs...; mode=[Z, V, V, Z], args...)
        r = texts() do L
            c = target!(L; mode, args...)
            callee!(L, V, B)
            foreach(((ops, succs, handler),) -> add_block!(c, Any[ops...]; succs=Int[succs...], handler, term=isempty(succs) ? BC.TERM_THROW : BC.TERM_GOTO), bs)
        end
        return [x[2:4] for x in r if x[1] === :use_after_move]
    end
    b(ops...; to=(), handler=0) = (ops, to, handler)
    @test blocks(b(release(1, 2), read_(2, 2))) == [(2, 1, dropped())] && blocks(b(release(1, 2), read_(2, 3))) == []
    @test blocks(b(call(1, 2, 0, 0, 2, 3), read_(2, 2))) == [(2, 1, moved())] && blocks(b(call(1, 2, 0, 0, 2, 3), read_(2, 3))) == [] && blocks(b(call(1, 2, 0, 0, 0, 3), read_(2, 3), read_(3, 2))) == []
    # the last one, and only after the last definition
    @test blocks(b(release(1, 2), alloc(2, 2), release(3, 2), read_(4, 2))) == [(4, 3, dropped())] && blocks(b(release(1, 2), alloc(2, 2), read_(4, 2))) == []
    @test blocks(b(release(1, 2), release(2, 2))) == [(2, 1, dropped())]
    # through another variable
    @test blocks(b(copy_(1, 5, 2), release(2, 5), read_(3, 2))) == [(3, 2, dropped())] && blocks(b(copy_(1, 5, 2), release(2, 2), read_(3, 5))) == [(3, 2, dropped("a value", together("`v`")))]
    @test blocks(b(copy_(1, 5, 2, 3), release(2, 3), read_(3, 2)); group=[1, 2, 2, 4]) == [(3, 2, dropped("`v`", together("`w`")))]
    @test blocks(b(release(1, 3, 2), read_(2, 2))) == [(2, 1, dropped())] && blocks(b(call(1, 2, 0, 0, 3, 2), read_(2, 3)); group=[1, 2, 2, 4]) |> x -> x[1][1:2] == (2, 1)
    @test blocks(b(alloc(1, 5, 3), call(2, 2, 0, 0, 3, 0), read_(3, 5))) == [(3, 2, moved("a value", together("`w`")))]
    # in blocks before, also on one way only, and in a loop
    @test blocks(b(release(1, 2); to=2), b(read_(2, 2))) == [(2, 1, dropped())]
    @test blocks(b(; to=(2, 3)), b(release(1, 2); to=3), b(read_(2, 2))) == blocks(b(; to=(3, 2)), b(release(1, 2); to=3), b(read_(2, 2))) == [(2, 1, dropped())]
    @test blocks(b(; to=2), b(read_(1, 2), release(2, 2); to=(2, 3)), b()) == [(1, 2, dropped()), (2, 2, dropped())]
    @test blocks(b(release(1, 2); to=2), b(; to=(2, 3)), b(read_(2, 3); to=4), b(read_(4, 2))) == [(4, 1, dropped())]
    @test blocks(b(alloc(1, 5); to=2), b(release(2, 5); to=(3, 4)), b(alloc(3, 5); to=4), b(read_(4, 5))) == [(4, 2, dropped("a value"))]
    # what was before a definition does not matter, also if it is found first
    @test blocks(b(release(1, 2), alloc(2, 2); to=(2, 3)), b(release(3, 2); to=3), b(read_(4, 2))) == [(4, 3, dropped())]
    @test blocks(b(release(1, 2); to=2), b(alloc(2, 2); to=(3, 4)), b(release(3, 2); to=5), b(read_(4, 2)), b(; to=4)) == [(4, 3, dropped())]
    # another name for the same region is only told if it is another one
    @test blocks(b(release(1, 2, 3), read_(2, 2)); group=[1, 2, 2, 4]) == [(2, 1, dropped("`v`", together("`w`")))] && blocks(b(release(1, 2, 3), read_(2, 2)); group=[1, 2, 2, 4], ssa=[0, -2, -2, 0, 0, 0]) == [(2, 1, dropped())]
    # by way of a handler
    @test blocks(b(alloc(1, 5), release(2, 2); to=3, handler=2), b(read_(3, 2)), b()) == [(3, 2, dropped())]
    @test blocks(b(alloc(1, 5), read_(2, 2); to=3, handler=2), b(read_(3, 5)), b()) == [(3, 0, "a value may not have a value here")]
    # at the end of a block
    ended = texts(L -> add_block!(target!(L; mode=[Z, V, V, Z], ret=BC.RET_NEW), Any[release(1, 2)]; retv=2, retidx=2))
    @test ended == [(:use_after_move, 2, 1, dropped())]
end

# The name of the variable that gets the value of a statement, from the source of the method
@testset "variables" begin
    k = key(Names.named, VI, VI)
    m = k.mi.def
    src = copy(Base.uncompressed_ir(m))
    SL, SS = Core.SlotNumber, Core.SSAValue
    set(x, y) = Expr(:(=), x, y)
    g = GlobalRef(Main, :g)
    src.slotnames = [:f, :v, :w, :a, :b, :c, Symbol("#d")]
    src.code = Any[set(SL(4), Expr(:call, g, 1)), Expr(:call, g), set(SL(5), SS(2)), Expr(:call, g), set(SL(4), SS(2)), Expr(:call, SL(6), SS(4)), set(SL(5), SS(4)), Expr(:call, g), set(g, SS(8)), nothing, nothing, set(SL(4), SS(8)),
        Expr(:call, g), set(SL(7), SS(13)), Expr(:call, g)]
    m.source = src
    lines(pcs) = (i = C.InstructionStream(length(pcs)); foreach(j -> (i.line[3j-2] = pcs[j]), eachindex(pcs)); i)
    ir(pcs) = (i = lines(pcs); C.IRCode(i, C.CFG(C.BasicBlock[C.BasicBlock(C.StmtRange(1, length(pcs)))], Int[]), C.DebugInfoStream(i.line), Any[], Expr[], C.VarState[]))
    L = new_ledger()
    c = add_fn!(L, 5; params=[1, 2, 3], ssa=[-1, -2, -3, 2, 0], key=k)
    x = ir([1, 2, 4, 8, 13, 15, 0, 16, 7])
    @test [BC.assigned_name(c, x, i) for i in 1:10] == ["a", "b", "b", "", "", "", "", "", "b", ""]
    @test BC.variable_name(L, c, 4) == BC.variable_name(L, c, 5) == "a value" && BC.variable_name(L, c, 2) == "`v`"
    push!(L.order, BC.KFn(k, 1, x))
    @test BC.variable_name(L, c, 4) == "`b`" && BC.variable_name(L, c, 5) == "a value"
    for bad in (nothing, ir([2]), ir([2, 13]))
        L.order[1] = BC.KFn(k, 1, bad)
        @test BC.variable_name(L, c, 4) == "a value"
    end
    # an argument that the function does not have
    d = add_fn!(L, 3; params=[1, 2, 3], nargs=2, key=k)
    @test BC.argument_name(d, 2) == "v" && BC.argument_name(d, 3) == "?"
end

end # testset
end # module

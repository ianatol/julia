# This file is a part of Julia. License is MIT: https://julialang.org/license

# The ceiling for small objects and small arrays, which no hint frees at present. There is no function to release them by
# hand, so this keeps free lists in Julia code: a dead object goes to a list, and the next allocation takes it from there.
# That is about what an early free of a pool cell would do. Both versions run the same algorithm.
#
#     julia -t1 small.jl

mutable struct MTree
    left::Union{Nothing,MTree}
    right::Union{Nothing,MTree}
end

struct FreeList{T}
    items::Vector{T}
end

build(d) = d == 0 ? MTree(nothing, nothing) : MTree(build(d - 1), build(d - 1))
function check(t)
    l, r = t.left, t.right
    return l === nothing || r === nothing ? 1 : 1 + check(l) + check(r)
end
@inline function node(f, l, r)
    isempty(f.items) && return MTree(l, r)
    t = pop!(f.items)
    t.left = l; t.right = r
    return t
end
build(f, d) = d == 0 ? node(f, nothing, nothing) : node(f, build(f, d - 1), build(f, d - 1))
function free!(f, t)
    l, r = t.left, t.right
    push!(f.items, t)
    l === nothing || free!(f, l)
    r === nothing || free!(f, r)
    return nothing
end
function trees(depth, count)
    keep = build(20)
    s = 0
    for _ in 1:count; s += check(build(depth)); end
    return s + check(keep)
end
function trees_reused(depth, count)
    keep = build(20)
    f = FreeList(MTree[])
    s = 0
    for _ in 1:count
        t = build(f, depth)
        s += check(t)
        free!(f, t)
    end
    return s + check(keep)
end

mutable struct Cell
    head::Int
    tail::Union{Nothing,Cell}
end
function list(n)
    l = nothing
    for i in 1:n; l = Cell(i, l); end
    return l
end
function list(f, n)
    l = nothing
    for i in 1:n
        if isempty(f.items)
            l = Cell(i, l)
        else
            c = pop!(f.items)
            c.head = i; c.tail = l
            l = c
        end
    end
    return l
end
function total(l)
    s = 0
    while l !== nothing; s += l.head; l = l.tail; end
    return s
end
lists(n, count) = (s = 0; for _ in 1:count; s += total(list(n)); end; s)
function lists_reused(n, count)
    f = FreeList(Cell[])
    s = 0
    for _ in 1:count
        l = list(f, n)
        s += total(l)
        while l !== nothing; push!(f.items, l); l = l.tail; end
    end
    return s
end

# vectors of `n` numbers, one alive and one new at a time
@noinline function next!(v, u)
    @inbounds @simd for i in eachindex(u, v); v[i] = 0.5 * u[i] + 1.0; end
    return v
end
function vectors(n, count)
    u = zeros(n)
    for _ in 1:count; u = next!(Vector{Float64}(undef, n), u); end
    return sum(u)
end
function vectors_reused(n, count)
    u = zeros(n)
    f = FreeList(Vector{Float64}[])
    for _ in 1:count
        v = next!(isempty(f.items) ? Vector{Float64}(undef, n) : pop!(f.items), u)
        push!(f.items, u)
        u = v
    end
    return sum(u)
end

function compare(name, f, g, args, warm)
    f(warm...) == g(warm...) || error("different results")
    a, b, gc = Float64[], Float64[], Float64[]
    for _ in 1:5
        GC.gc(); s = @timed f(args...); push!(a, s.time); push!(gc, s.gctime / s.time)
        GC.gc(); push!(b, @elapsed g(args...))
    end
    med(x) = sort(x)[3]
    r(x) = lpad(round(x; digits=3), 7)
    println(rpad(name, 28), r(med(a)), " s (", r(minimum(a)), " -", r(maximum(a)), "), GC", lpad(round(100med(gc); digits=1), 5), " %;  reused ", r(med(b)), " s (", r(minimum(b)), " -", r(maximum(b)), ");  ratio ", round(med(b) / med(a); digits=2))
end
compare("trees, depth 6", trees, trees_reused, (6, 200_000), (4, 10))
compare("trees, depth 14", trees, trees_reused, (14, 800), (4, 10))
compare("lists of 100", lists, lists_reused, (100, 300_000), (10, 10))
compare("lists of 10000", lists, lists_reused, (10_000, 3_000), (10, 10))
for n in (4, 32, 100, 200)
    compare("vectors of $n", vectors, vectors_reused, (n, 300_000_000 ÷ (100 + 2n)), (n, 10))
end

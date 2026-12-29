# This file is a part of Julia. License is MIT: https://julialang.org/license

# Methods that are checked while the system image is built, so that the borrow checker is stored as native code. They are
# never run, and are deleted afterwards. See `Compiler.precompile_borrowck!`.
#
# What inference finds out about functions of Base that they call stays in the system image. So the element types are
# unusual ones: common code should not depend on what is used here, and tests assume that it is not in the image.

using Base: @own, @borrowck, move, drop!, Locked, Owned, with_lock

mutable struct Handle
    p::Ptr{Cvoid}
    const n::Int
end
@own trusted=:allocates open_handle(n::Int) = Handle(Base.Libc.malloc(n), n)
@own trusted=:frees close_handle(h::Handle) = (Base.Libc.free(h.p); h.p = C_NULL; nothing)
mutable struct Cell
    x::Int
end
@noinline clear(c::Cell) = (c.x = 0; nothing)
mutable struct Tree
    l::Union{Nothing,Tree}
    r::Union{Nothing,Tree}
    v::Int
end
struct Sums
    a::Vector{Float16}
    b::Vector{Float16}
end

@borrowck function loops(n::Int)
    v = zeros(Float16, n)
    for i in eachindex(v)
        v[i] = i
    end
    w = Vector{Int16}(undef, n)
    fill!(w, 1)
    s = Float16(0)
    for x in v
        s += x
    end
    return s + sum(w) + length(copy(v))
end

@borrowck function broadcasts(x::Vector{Float16}, k::Int)
    y = copy(x)
    for i = 1:k
        z = y .* Float16(2) .+ x
        y = z .- Float16(1)
        y .+= x
    end
    return sum(y)
end

@borrowck function matrices(A::Matrix{Float16}, n::Int)
    B = zeros(Float16, n, n)
    for i = 1:n, j = 1:n
        B[i, j] = A[j, i]
    end
    c = B[:, 1]
    return maximum(c) + sum(view(B, :, 1))
end

@borrowck function growth(n::Int)
    v = Int16[]
    for i = 1:n
        push!(v, i % Int16)
    end
    s = 0
    while !isempty(v)
        s += pop!(v)
    end
    u = [i % Int16 for i = 1:n]
    append!(u, v)
    sort!(u)
    return s + sum(x -> x + Int16(1), u) + sum(map(x -> x + x, u))
end

@borrowck function containers(n::Int)
    d = Dict{Int16,Vector{Int16}}()
    for i = 1:n
        d[i % Int16] = [i % Int16, n % Int16]
    end
    t = 0
    for (k, v) in d
        t += k + length(v)
    end
    haskey(d, Int16(1)) && delete!(d, Int16(1))
    return t + length(get(d, Int16(2), Int16[]))
end

@borrowck function strings(n::Int)
    parts = String[]
    for i = 1:n
        push!(parts, string(i, "x"))
    end
    s = join(parts, ",")
    return length(split(s, ',')) + (startswith(s, "1") ? 1 : 0)
end

@own s=:move function consume(s::Sums)
    return sum(s.a) + sum(s.b)
end
@own s=:mut function change!(s::Sums, x::Float16)
    s.a[1] = x
    return nothing
end
@own ret=v function identity_(v::Vector{Float16})
    return v
end
@borrowck function objects(n::Int)
    s = Sums(rand(Float16, n), zeros(Float16, n))
    change!(s, Float16(1))
    a = identity_(s.a)
    t = a[1]
    m = move(s)
    return t + consume(m)
end

@own t=:mut function insert!_(t::Tree, v::Int)
    if v < t.v
        l = t.l
        l === nothing ? (t.l = Tree(nothing, nothing, v)) : insert!_(l, v)
    else
        r = t.r
        r === nothing ? (t.r = Tree(nothing, nothing, v)) : insert!_(r, v)
    end
    return nothing
end

@borrowck function exceptions(v::Vector{Int16}, i::Int)
    w = zeros(Int16, length(v))
    r = try
        w[i] = v[i]
        w[i] + 1
    catch e
        e isa BoundsError || rethrow()
        0
    finally
        w[1] = 0
    end
    i < 0 && throw(ArgumentError("negative"))
    return r
end

@borrowck function new_handle(n::Int)
    h = open_handle(n)
    finalizer(close_handle, h)
    return h
end
@borrowck function handles(n::Int)
    s = 0
    for i = 1:n
        h = new_handle(8)
        s += h.n
    end
    return s
end
# Here the finalizer is called directly, which needs the analysis of escapes
@borrowck function finalizers(n::Int)
    s = 0
    for i = 1:n
        c = Cell(i)
        finalizer(clear, c)
        c.x += 1
        s += c.x
    end
    return s
end

@borrowck function tasks(n::Int)
    c = Channel{Vector{Int16}}(1)
    t = Threads.@spawn begin
        v = zeros(Int16, n)
        put!(c, v)
        nothing
    end
    w = take!(c)
    wait(t)
    l = Locked(Int16[1])
    with_lock(x -> push!(x, Int16(1)), l)
    return length(w)
end

@borrowck function pointers(n::Int)
    v = zeros(Int16, n)
    x = GC.@preserve v unsafe_load(pointer(v), 1)
    o = Owned{Int16}(n)
    fill!(o, x)
    y = o[1]
    drop!(o)
    return x + y
end

@borrowck function violation(n::Int)
    v = zeros(Float16, n)
    w = move(v)
    return length(v) + length(w)
end

# The programs above are refused by the second half of the checker before all of it has run. These are accepted
@borrowck function mean_(v::Vector{Float16}, w::Vector{Int16})
    s = 0
    for i in 1:length(w)
        s += w[i] > 3 ? 1 : 2
    end
    return length(v) == 0 ? 0 : div(s, length(v))
end
@noinline @borrowck smaller(a::Int16, b::Int16) = a < b ? a : b
@borrowck function least(v::Vector{Int16})
    m = v[1]
    i = 2
    while i <= length(v)
        m = smaller(m, v[i])
        i += 1
    end
    return m
end
@own t=:mut function set_!(t::Tree, n::Int)
    n > 0 || throw(ArgumentError("not positive"))
    t.v = n
    l = t.l
    l === nothing || set_!(l, n - 1)
    return nothing
end
@borrowck function trees(n::Int)
    t = Tree(Tree(nothing, nothing, 1), nothing, 2)
    set_!(t, n)
    u = move(t)
    return u.v
end
@borrowck function moved(n::Int)
    t = Tree(nothing, nothing, n)
    move(t)
    return t.v
end
# and these have errors of the second half
@noinline @borrowck unknown(x) = 1
@borrowck function refusals(v::Vector{Any}, n::Int)
    if n > 1
        x = n
    end
    println(n)
    return unknown(v[1]) + (n > 2 ? x : 0)
end

const WORKLOAD = Any[
    (mean_, Tuple{Vector{Float16},Vector{Int16}}),
    (least, Tuple{Vector{Int16}}),
    (trees, Tuple{Int}),
    (moved, Tuple{Int}),
    (refusals, Tuple{Vector{Any},Int}),
    (loops, Tuple{Int}),
    (broadcasts, Tuple{Vector{Float16},Int}),
    (matrices, Tuple{Matrix{Float16},Int}),
    (growth, Tuple{Int}),
    (containers, Tuple{Int}),
    (strings, Tuple{Int}),
    (objects, Tuple{Int}),
    (change!, Tuple{Sums,Float16}),
    (insert!_, Tuple{Tree,Int}),
    (exceptions, Tuple{Vector{Int16},Int}),
    (new_handle, Tuple{Int}),
    (handles, Tuple{Int}),
    (finalizers, Tuple{Int}),
    (tasks, Tuple{Int}),
    (pointers, Tuple{Int}),
    (violation, Tuple{Int}),
]

# Safe programs in which types of the user occur as elements, functions, indices, iterators, keys and exceptions. The overload fuzzer defines more specific methods
# for what they call. `why` says which kind of call the program is about. The stage is an expectation, as in progs.jl: the first core refuses the later ones.

seed(id, stage, call, why, source) = Case(id, :accepted, stage, call, Symbol[], why, source)

const SEEDS = Case[
    seed("elt_index", 1, "f, (Vector{U},)", "element type, indexing", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = (s = 0; for i in 1:length(v); s += v[i].x; end; s)
        """),
    seed("elt_iterate", 1, "f, (Vector{U},)", "element type, iteration", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = (s = 0; for x in v; s += x.x; end; s)
        """),
    seed("elt_store", 1, "f, (Vector{U}, U)", "element type, stores", raw"""
        struct U; x::Int; end
        @own v=:mut f(v::Vector{U}, u::U) = (for i in eachindex(v); v[i] = u; end; nothing)
        """),
    seed("elt_convert", 1, "f, (Int,)", "a store that converts", raw"""
        struct U; x::Int; end
        struct W; x::Int; end
        @borrowck Base.convert(::Type{U}, w::W) = U(w.x)
        @borrowck f(n::Int) = (v = [U(1), U(n)]; v[1] = W(n); v[1].x)
        """),
    seed("elt_mutable", 1, "f, (Int,)", "elements with an identity", raw"""
        mutable struct U; x::Int; end
        @borrowck f(n::Int) = (v = [U(1), U(n)]; for u in v; u.x += 1; end; v[2].x)
        """),
    seed("elt_fill", 1, "f, (Int,)", "`fill`, `fill!`", raw"""
        struct U; x::Int; end
        @borrowck f(n::Int) = (v = fill(U(n), 3); fill!(v, U(1)); v[1].x + length(v))
        """),
    seed("elt_undef", 1, "f, (Int,)", "`undef` and stores", raw"""
        struct U; x::Int; end
        @borrowck f(n::Int) = (v = Vector{U}(undef, 3); for i in 1:3; v[i] = U(n + i); end; v[2].x)
        """),
    seed("elt_matrix", 1, "f, (Matrix{U},)", "a matrix", raw"""
        struct U; x::Int; end
        @borrowck f(a::Matrix{U}) = (s = 0; for j in 1:size(a, 2), i in 1:size(a, 1); s += a[i, j].x; end; s)
        """),
    seed("elt_ends", 1, "f, (Vector{U},)", "`isempty`, `first`, `last`, `end`", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = isempty(v) ? 0 : first(v).x + last(v).x + v[end].x
        """),
    seed("elt_pairs", 1, "f, (Vector{U},)", "`enumerate`, `pairs`, `zip`", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = (s = 0; for (i, u) in enumerate(v); s += i * u.x; end; for (a, b) in zip(v, v); s += a.x; end; for (i, u) in pairs(v); s += u.x; end; s)
        """),
    seed("tuple", 1, "f, (Int,)", "a tuple with a value of the user", raw"""
        struct U; v::Vector{Int}; end
        @borrowck f(n::Int) = (t = (U([n]), [n, 2]); w = t[2]; (a, b) = t; w[1] + b[2] + a.v[1])
        """),
    seed("tuple_loop", 1, "f, (Tuple{U,U},)", "a loop over a tuple", raw"""
        struct U; x::Int; end
        @borrowck f(t::Tuple{U,U}) = (s = 0; for u in t; s += u.x; end; s + length(t))
        """),
    seed("named", 1, "f, (Int,)", "a named tuple, a pair", raw"""
        struct U; x::Int; end
        @borrowck f(n::Int) = (t = (a = U(n), b = 2); p = U(1) => t.a; t.a.x + p.first.x + p.second.x + t.b)
        """),
    seed("fields", 1, "f, (U,)", "`getproperty`, `setproperty!`", raw"""
        mutable struct U; x::Int; v::Vector{Int}; end
        @own u=:mut f(u::U) = (u.x += 1; u.v[1] = u.x; u.x)
        """),
    seed("functor", 1, "f, (Vector{Int}, Int)", "a function of the user", raw"""
        struct U; k::Int; end
        @borrowck (u::U)(x::Int) = u.k * x
        @borrowck g(h, v::Vector{Int}) = (s = 0; for x in v; s += h(x); end; s)
        @borrowck f(v::Vector{Int}, n::Int) = g(U(n), v)
        """),
    seed("closure", 1, "f, (Vector{Int}, Int)", "a closure, `foreach`", raw"""
        struct U; k::Int; end
        @borrowck f(v::Vector{Int}, n::Int) = (r = Ref(0); u = U(n); foreach(x -> (r[] += u.k * x; nothing), v); r[])
        """),
    seed("ref", 1, "f, (Int,)", "`Ref`", raw"""
        struct U; x::Int; end
        @borrowck f(n::Int) = (r = Ref(U(n)); r[] = U(n + 1); r[].x)
        """),
    seed("equal", 1, "f, (U, U)", "`==`, `!=`, `===`, `!==`, `isequal`", raw"""
        struct U; x::Int; end
        @borrowck f(a::U, b::U) = (a == b) + (a != b) + (a === b) + (a !== b)
        """),
    seed("equal_mutable", 1, "f, (U, U)", "the same for objects", raw"""
        mutable struct U; x::Int; end
        @borrowck f(a::U, b::U) = (a !== b) + (a != b)
        """),
    seed("types", 1, "f, (U,)", "`>:`, `<:`, `isa`", raw"""
        abstract type A end
        struct U <: A; x::Int; end
        @borrowck f(u::U) = (A >: typeof(u)) + (typeof(u) <: A) + (u isa A)
        """),
    seed("nothing", 1, "f, (Vector{Union{Nothing,U}},)", "a union", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{Union{Nothing,U}}) = (s = 0; for u in v; u === nothing || (s += u.x); end; s)
        """),
    seed("iterator", 1, "f, (Int,)", "an iterator of the user", raw"""
        struct U; n::Int; end
        @borrowck Base.iterate(u::U) = u.n < 1 ? nothing : (1, 1)
        @borrowck Base.iterate(u::U, i::Int) = i >= u.n ? nothing : (i + 1, i + 1)
        @borrowck f(n::Int) = (s = 0; for x in U(n); s += x; end; s)
        """),
    seed("array", 1, "f, (Int,)", "an array type of the user", raw"""
        struct U <: AbstractVector{Int}; v::Vector{Int}; end
        @borrowck Base.size(u::U) = (length(u.v),)
        @own ret=:u Base.getindex(u::U, i::Int) = u.v[i]
        @borrowck f(n::Int) = (u = U([n, 2]); u[1] + length(u))
        """),
    seed("index", 1, "f, (Vector{Int}, Int)", "an index type of the user", raw"""
        struct U; i::Int; end
        @own ret=:v Base.getindex(v::Vector{Int}, u::U) = v[u.i]
        @borrowck f(v::Vector{Int}, n::Int) = v[U(1)] + n
        """),
    seed("number", 1, "f, (Vector{U},)", "a number type of the user", raw"""
        struct U <: Number; x::Int; end
        @borrowck Base.:+(a::U, b::U) = U(a.x + b.x)
        @borrowck Base.zero(::Type{U}) = U(0)
        @borrowck f(v::Vector{U}) = (s = zero(U); for x in v; s += x; end; s.x)
        """),
    seed("handler", 1, "f, (Vector{U}, Int)", "an exception", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}, i::Int) = try; v[i + 100].x; catch e; e isa BoundsError ? -1 : -2; end
        """),
    seed("exception", 1, "f, (Int,)", "an exception of the user", raw"""
        struct U <: Exception; x::Int; end
        @borrowck f(n::Int) = try; n < 100 && throw(U(n)); n; catch e; e isa U ? -1 : -2; end
        """),
    seed("drop", 1, "f, (Int,)", "`drop!`, `move`, `borrow`", raw"""
        mutable struct U; v::Vector{Int}; end
        @borrowck f(n::Int) = (u = U([n]); w = move(u); x = borrow(w).v[1]; drop!(w); x)
        """),
    seed("constant", 1, "f, (Int,)", "calls with constants, which inference could evaluate", raw"""
        struct U; x::Int; end
        const ONE = U(1)
        @noinline @borrowck twice(u::U) = 2 * u.x
        @borrowck f(n::Int) = n + twice(ONE) + (ONE == U(1)) + (ONE, 2)[2]
        """),
    seed("unused", 1, "f, (Vector{U},)", "calls whose result is not used", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = (length(v); size(v); isempty(v); axes(v); 1)
        """),
    seed("small_ints", 1, "f, (Vector{Int16}, Int16)", "no type of the user: `Int16` is the element type that nothing else uses", raw"""
        @own v=:mut f(v::Vector{Int16}, x::Int16) = (for i in eachindex(v); v[i] = v[i] + x; end; s = 0; for y in v; s += y; end; s)
        """),
    seed("half_floats", 1, "f, (Int,)", "the same with `Float16`", raw"""
        @borrowck f(n::Int) = (v = zeros(Float16, 4); v[1] = Float16(2); w = fill(Float16(1), 2); v[1] * w[2] > v[2])
        """),

    # What only later stages accept
    seed("generator", 3, "f, (Int,)", "a generator over a function of the user", raw"""
        struct U; k::Int; end
        @borrowck (u::U)(x) = u.k * x
        @borrowck f(n::Int) = (s = 0; for x in Base.Generator(U(n), [1, 2]); s += x; end; s)
        """),
    seed("generator_object", 3, "f, (Int,)", "the same, where the function has an array", raw"""
        struct U; a::Vector{Int}; end
        @borrowck (u::U)(x) = x + u.a[1]
        @borrowck f(n::Int) = (s = 0; for x in Base.Generator(U([n]), [1, 2]); s += x; end; s)
        """),
    seed("filter_object", 3, "f, (Int,)", "the same with `Iterators.Filter`", raw"""
        struct U; a::Vector{Int}; end
        @borrowck (u::U)(x) = x > u.a[1]
        @borrowck f(n::Int) = (s = 0; for x in Base.Iterators.Filter(U([n]), [1, 2, 30]); s += x; end; s)
        """),
    seed("functor_object", 1, "f, (Vector{Int}, Int)", "a function of the user that has an array", raw"""
        struct U; a::Vector{Int}; end
        @borrowck (u::U)(x::Int) = u.a[1] * x
        @borrowck f(v::Vector{Int}, n::Int) = (r = Ref(0); u = U([n]); foreach(x -> (r[] += u(x); nothing), v); t = (u, v); r[] + t[1].a[1] + t[2][1])
        """),
    seed("filter_iterator", 3, "f, (Int,)", "`Iterators.filter`", raw"""
        struct U; k::Int; end
        @borrowck (u::U)(x) = x > u.k
        @borrowck f(n::Int) = (s = 0; for x in Iterators.filter(U(n), [1, 2, 30]); s += x; end; s)
        """),
    seed("comprehension", 3, "f, (Vector{U},)", "a comprehension, `map`", raw"""
        struct U; x::Int; end
        @borrowck f(v::Vector{U}) = (w = [u.x for u in v]; z = map(u -> U(u.x + 1), v); length(w) + length(z))
        """),
    seed("push", 2, "f, (Int,)", "a vector that grows", raw"""
        struct U; v::Vector{Int}; end
        @borrowck f(n::Int) = (a = U[]; push!(a, U([n])); append!(a, [U([2])]); a[2].v[1])
        """),
    seed("dict", 2, "f, (Int,)", "a dictionary with values of the user", raw"""
        struct U; v::Vector{Int}; end
        @borrowck f(n::Int) = (d = Dict{Int,U}(); d[n] = U([n]); haskey(d, n) ? d[n].v[1] : 0)
        """),
    seed("sort", 3, "f, (Vector{Int},)", "`sum`, `sort!`, `any`, `filter` with a function of the user", raw"""
        struct U; k::Int; end
        @borrowck (u::U)(x::Int) = x - u.k
        @own v=:mut f(v::Vector{Int}) = (sort!(v; by=U(1)); sum(U(2), v))
        """),
    seed("pointer", 5, "f, (Int,)", "a pointer", raw"""
        struct U; a::Int; end
        @borrowck f(n::Int) = (v = fill(1.0, 10); GC.@preserve v begin; q = convert(Ptr{U}, pointer(v)); end; n)
        """),
    seed("print", 5, "f, (U,)", "text", raw"""
        struct U; x::Int; end
        @borrowck f(u::U) = length(string(u.x, "a"))
        """),
    seed("task", 4, "f, (Int,)", "a task", raw"""
        struct U; x::Int; end
        @borrowck work(u::U) = u.x + 1
        @borrowck f(n::Int) = (u = U(n); t = Threads.@spawn work(u); fetch(t)::Int)
        """),
]

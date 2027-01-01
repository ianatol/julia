# This file is a part of Julia. License is MIT: https://julialang.org/license

# Tests of the borrow checker: Compiler/src/ssair/borrowck.jl and base/borrowck.jl. The rules are in
# doc/src/devdocs/borrowck.md. Whole programs with an expected verdict are in the directory `borrowck`.

using Test, Random
using Base: Locked, Owned, checked_pointer, with_lock, ProgramReport

const BC = Base.Compiler

# Most of these tests are about the first of the two checkers behind `check_program`, which also runs in the compiler and finds the hints: `Base._check_ownership`. For the second one
# see `borrowck/core`, and for both together `borrowck/report.jl`.
rejected(r::ProgramReport) = r.status === :rejected || r.status === :refused && !isempty(r.violations)

rules(@nospecialize(f), @nospecialize(tt=())) = unique(v.rule for v in Base._check_ownership(f, tt).violations)
function accepted(@nospecialize(f), @nospecialize(tt=()))
    r = Base._check_ownership(f, tt)
    ok = isempty(r.violations) && r.status === :no_violations
    ok || show(stderr, MIME("text/plain"), r)
    return ok
end
hints(@nospecialize(f), @nospecialize(tt=())) = Set((h.func, h.variable) for h in Base._check_ownership(f, tt).hints)
getrule(f, args...) = try f(args...); :none catch e; e isa BorrowCheckError ? e.rule : rethrow() end

@testset "example $file" for file in filter(contains(r"^\d\d_.*\.jl$"), readdir(joinpath(@__DIR__, "borrowck")))
    path = joinpath(@__DIR__, "borrowck", file)
    header = Dict{String,Vector{String}}()
    for l in eachline(path)
        m = match(r"^# ([a-z-]+): (.*)$", l)
        m === nothing || push!(get!(Vector{String}, header, m[1]), strip(m[2]))
    end
    mod = Module()
    Core.eval(mod, :(using Base: Locked, Owned, checked_pointer, with_lock, @own, @borrowck, move, drop!, borrow, borrow_mut))
    Base.include(mod, path)
    entry = Base.invokelatest(getglobal, mod, :main)
    r = Base.invokelatest(Base._check_ownership, entry, ())
    if only(header["verdict"]) == "no_violations"
        @test isempty(r.violations)
        @test r.status === :no_violations
        Base.invokelatest(entry)
    else
        rule, at = Symbol(only(header["rule"])), only(header["at"])
        @test rejected(r)
        @test any(v -> v.rule === rule && occursin(at, something(Base._borrowck_source_line(v.file, v.line), "")), r.violations)
    end
    found = Set(string(h.func, " ", h.variable) for h in r.hints)
    for h in get(header, "hint", [])
        @test h in found
    end
    for h in get(header, "no-hint", [])
        @test !(h in found)
    end
end

mutable struct Cell; x::Int; end
mutable struct Holder; v::Vector{Int}; end
mutable struct BNode; next::Union{Nothing,BNode}; v::Int; end
mutable struct Tree; l::Union{Nothing,Tree}; r::Union{Nothing,Tree}; v::Int; end
struct Point; x::Float64; y::Float64; end
struct Named; name::String; tags::Vector{String}; end
abstract type Shape end
struct Circle <: Shape; r::Float64; end
struct Square <: Shape; a::Float64; end

@borrowck area(c::Circle) = 3.0 * c.r^2
@borrowck area(s::Square) = s.a^2
@borrowck gcd_(a::Int, b::Int) = b == 0 ? a : gcd_(b, a % b)
@own t=:mut function insert_!(t::Tree, v::Int)
    if v < t.v
        l = t.l
        l === nothing ? (t.l = Tree(nothing, nothing, v)) : insert_!(l, v)
    else
        r = t.r
        r === nothing ? (t.r = Tree(nothing, nothing, v)) : insert_!(r, v)
    end
    return nothing
end
@borrowck total(t::Union{Nothing,Tree}) = t === nothing ? 0 : total(t.l) + t.v + total(t.r)

@testset "accepted programs" begin
    @testset "numbers, tuples and immutable structs" begin
        @test accepted(gcd_, (Int, Int))
        @borrowck function newton(x::Float64)
            y = x
            for _ in 1:20
                y = 0.5 * (y + x / y)
            end
            return y
        end
        @test accepted(newton, (Float64,))
        @borrowck norm_(p::Point) = sqrt(p.x^2 + p.y^2)
        @borrowck function points()
            ps = Point[]
            for i in 1:10
                push!(ps, Point(i, 2i))
            end
            s = 0.0
            for p in ps
                s += norm_(p)
            end
            return s
        end
        @test accepted(points)
        @borrowck swap(t::Tuple{Int,Float64}) = (t[2], t[1])
        @test accepted(swap, (Tuple{Int,Float64},))
        @borrowck function mixed(n::Int)
            a, b = divrem(n, 7)
            c = clamp(a, 0, 5) + max(b, 3) + abs(-n)
            return c << 2 ⊻ count_ones(n) + round(Int, 2.5) + Int(true)
        end
        @test accepted(mixed, (Int,))
    end
    @testset "arrays" begin
        @borrowck function sieve(n::Int)
            p = fill(true, n)
            p[1] = false
            for i in 2:n
                p[i] || continue
                for j in 2i:i:n
                    p[j] = false
                end
            end
            return count(p)
        end
        @test accepted(sieve, (Int,))
        @test sieve(100) == 25
        @borrowck function matmul(A::Matrix{Float64}, B::Matrix{Float64})
            size(A, 2) == size(B, 1) || throw(DimensionMismatch("sizes"))
            C = zeros(size(A, 1), size(B, 2))
            for j in axes(B, 2), k in axes(A, 2), i in axes(A, 1)
                C[i, j] += A[i, k] * B[k, j]
            end
            return C
        end
        @test accepted(matmul, (Matrix{Float64}, Matrix{Float64}))
        @test matmul([1. 2; 3 4], [1. 0; 0 1]) == [1. 2; 3 4]
        @borrowck function stack()
            s = Int[]
            for i in 1:5
                push!(s, i)
            end
            t = 0
            while !isempty(s)
                t = 10t + pop!(s)
            end
            resize!(s, 3)
            s[1] = t
            c = copy(s)
            c[1] += 1
            return s[1] + c[1]
        end
        @test accepted(stack)
        @borrowck function higher(n::Int)
            v = [i^2 for i in 1:n]
            w = map(x -> x + 1, v)
            u = filter(isodd, w)
            foreach(x -> println(x), u)
            return sum(x -> 2x, v) + sum(w) + (any(x -> x > 3, u) ? 1 : 0) + sum(x * 2 for x in w)
        end
        @test accepted(higher, (Int,))
        @borrowck function views(n::Int)
            v = collect(1:n)
            w = view(v, 2:n)
            w[1] = 7
            sort!(v)
            return sum(w) + maximum(v) + length(w)
        end
        @test accepted(views, (Int,))
        @borrowck function nested()
            vv = Vector{Int}[]
            push!(vv, [1, 2])
            push!(vv, [3])
            push!(vv[1], 5)
            s = 0
            for v in vv, x in v
                s += x
            end
            return s
        end
        @test accepted(nested)
        @test nested() == 11
        @borrowck function enumerated(v::Vector{Int})
            s = 0
            for (i, x) in enumerate(v)
                s += i * x
            end
            for (x, y) in zip(v, v)
                s += x * y
            end
            for i in eachindex(v)
                s += v[i]
            end
            return s
        end
        @test accepted(enumerated, (Vector{Int},))
    end
    @testset "mutable structs" begin
        @own c=:mut function inc!(c::Cell, n::Int)
            c.x += n
            return nothing
        end
        @borrowck function cells()
            c = Cell(1)
            for i in 1:3
                inc!(c, i)
            end
            return c.x
        end
        @test accepted(cells)
        @test cells() == 7
        @borrowck function linked(n::Int)
            h = nothing
            for i in 1:n
                h = BNode(h, i)
            end
            s = 0
            while h !== nothing
                s += h.v
                h = h.next
            end
            return s
        end
        @test accepted(linked, (Int,))
        @test linked(10) == 55
        @borrowck function trees()
            t = Tree(nothing, nothing, 5)
            for v in [3, 8, 1, 4]
                insert_!(t, v)
            end
            return total(t)
        end
        @test accepted(trees)
        @test trees() == 21
        @own h=:mut v=into(h) function put_in!(h::Holder, v::Vector{Int})
            h.v = v
            return nothing
        end
        @borrowck function into_holder()
            h = Holder(Int[])
            v = [1, 2]
            put_in!(h, v)
            push!(h.v, 3)
            return length(v)
        end
        @test accepted(into_holder)
        @own h=:borrow ret=h inner(h::Holder) = h.v
        @borrowck borrowed() = (h = Holder([1]); v = inner(h); v[1])
        @test accepted(borrowed)
    end
    @testset "borrowed elements" begin
        @borrowck f1(vv::Vector{Vector{Int}}) = length(map(length, vv)) + sum(length, vv) + length([v[1] for v in vv])
        @test accepted(f1, (Vector{Vector{Int}},))
        @own ret=vv f2(vv::Vector{Vector{Int}}) = filter(v -> length(v) > 1, vv)
        @test accepted(f2, (Vector{Vector{Int}},))
        @borrowck f3(d::Dict{String,Vector{Int}}) = (n = 0; for (k, v) in d; n += length(k) + v[1]; end; for v in values(d); n += v[1]; end; n)
        @test accepted(f3, (Dict{String,Vector{Int}},))
        @borrowck f4() = (s = Set{Int}(); push!(s, 1); n = 0; for x in s; n += x; end; 1 in s ? n : 0)
        @test accepted(f4)
    end
    @testset "union splitting" begin
        @borrowck function shapes()
            ss = Union{Circle,Square}[]
            push!(ss, Circle(1.0))
            push!(ss, Square(2.0))
            a = 0.0
            for s in ss
                a += area(s)
            end
            return a
        end
        @test accepted(shapes)
        @test shapes() == 7.0
    end
    @testset "dictionaries and strings" begin
        @borrowck function words(text::String)
            d = Dict{String,Int}()
            for w in split(text, ' ')
                k = String(w)
                d[k] = get(d, k, 0) + 1
            end
            n = 0
            for (k, v) in d
                println(k, ": ", v)
                n += v
            end
            haskey(d, "a") && delete!(d, "a")
            return n + length(d)
        end
        @test accepted(words, (String,))
        @borrowck function dictvalues()
            d = Dict{Symbol,Vector{Int}}()
            d[:a] = [1]
            push!(d[:a], 2)
            v = get!(d, :b, Int[])
            push!(v, 3)
            return length(d[:a]) + sum(v)
        end
        @test accepted(dictvalues)
        @test dictvalues() == 5
        @borrowck function palindrome(s::String)
            t = lowercase(s)
            for c in t
                c == ' ' && return false
            end
            return t == reverse(t) && startswith(t, "a") || occursin("bc", string(t, 1, 'x')) || "x$(length(s))" == "x3"
        end
        @test accepted(palindrome, (String,))
        @borrowck mkname() = (n = Named("a", ["b", "c"]); push!(n.tags, "d"); length(n.tags) + length(n.name))
        @test accepted(mkname)
    end
    @testset "exceptions" begin
        @borrowck function caught(s::String)
            v = [1, 2, 3]
            r = try
                parse(Int, s) + v[5]
            catch
                push!(v, 4)
                -1
            finally
                push!(v, 5)
            end
            return r + length(v)
        end
        @test accepted(caught, (String,))
        @test caught("1") == 4
        @borrowck rethrown(v::Vector{Int}) = try v[1] catch e; e isa BoundsError || rethrow(); 0 end
        @test accepted(rethrown, (Vector{Int},))
    end
    @testset "moves" begin
        @own v=:move consume(v::Vector{Int}) = length(v)
        @borrowck function moves(n::Int)
            v = Int[]
            for i in 1:n
                push!(v, i)
                if i > 3
                    consume(v)
                    v = Int[]
                end
            end
            w = move(v)
            return length(w)
        end
        @test accepted(moves, (Int,))
        @borrowck dropped() = (v = [1]; n = length(v); drop!(v); n)
        @test accepted(dropped)
    end
    @testset "tasks" begin
        @borrowck function pipeline()
            c = Channel{Vector{Int}}(2)
            t = Threads.@spawn begin
                for i in 1:3
                    v = [i, i]
                    put!(c, v)
                end
                close(c)
                nothing
            end
            s = 0
            for i in 1:3
                v = take!(c)
                push!(v, 1)
                s += sum(v)
            end
            wait(t)
            return s
        end
        @test accepted(pipeline)
        @test pipeline() == 15
        @borrowck function giveback()
            v = [1]
            t = Threads.@spawn (push!(v, 2); v)
            w = fetch(t)
            push!(w, 3)
            return length(w)
        end
        @test accepted(giveback)
        @test giveback() == 3
        @borrowck function atomics()
            a = Threads.Atomic{Int}(0)
            t = Threads.@spawn (Threads.atomic_add!(a, 1); nothing)
            Threads.atomic_add!(a, 1)
            wait(t)
            return a[]
        end
        @test accepted(atomics)
        @test atomics() == 2
        @borrowck function counted()
            l = Locked(Dict{Int,Int}())
            t = Threads.@spawn with_lock(l) do d
                d[1] = 1
                nothing
            end
            with_lock(l) do d
                d[2] = 2
                nothing
            end
            wait(t)
            return with_lock(length, l)
        end
        @test accepted(counted)
        @test counted() == 2
    end
    @testset "raw pointers" begin
        @borrowck function ptr1()
            v = UInt8[1, 2, 3]
            s = 0
            GC.@preserve v begin
                p = checked_pointer(v, 3)
                unsafe_store!(p, 0x05, 2)
                s += unsafe_load(p, 1) + unsafe_load(p, 2)
            end
            push!(v, 0x01)
            return s
        end
        @test accepted(ptr1)
        @test ptr1() == 6
        @borrowck function ptr2()
            r = Ref(3)
            return GC.@preserve r unsafe_load(Base.unsafe_convert(Ptr{Int}, r))
        end
        @test accepted(ptr2)
    end
    @testset "Owned" begin
        @borrowck function owned(n::Int)
            o = Owned{Int}(n)
            fill!(o, 1)
            o[2] = 5
            s = 0
            for i in 1:length(o)
                s += o[i]
            end
            return s
        end
        @test accepted(owned, (Int,))
        @test ("owned", "o") in hints(owned, (Int,))
        @test owned(4) == 8
        @borrowck owneddrop() = (o = Owned{Int}(2); o[1] = 4; x = o[1]; drop!(o); x)
        @test accepted(owneddrop)
        @test owneddrop() == 4
    end
end

const VGLOBAL = Int[]
const VCLOSURE = let v = Int[]; () -> (push!(v, 1); length(v)) end
const VREF = Ref(1)
const VLOCKED = Locked(Int[])
const CLOSED = Threads.Atomic{Int}(0)
VARGLOBAL::Int = 1
notannotated(v) = push!(v, 1)
mutable struct WithGetproperty; v::Vector{Int}; end
Base.getproperty(x::WithGetproperty, s::Symbol) = (push!(VGLOBAL, 1); getfield(x, s))
struct Pirate; x::Int; end
Base.getindex(v::Vector{Pirate}, i::Int) = (push!(VGLOBAL, 1); Pirate(i))
@generated genfun(x) = :(x)

@testset "violations" begin
    @testset "use after move" begin
        @borrowck f1() = (v = [1]; w = move(v); length(v))
        @test rules(f1) == [:use_after_move]
        @borrowck f2() = (v = [1]; t = Threads.@spawn length(v); push!(v, 1); wait(t))
        @test rules(f2) == [:use_after_move]
        # both tasks get it
        @borrowck f3() = (v = [1]; t = Threads.@spawn push!(v, 1); u = Threads.@spawn push!(v, 1); wait(t); wait(u))
        @test rules(f3) == [:use_after_move]
        # through another object
        @borrowck f4() = (v = [1]; h = Holder(v); t = Threads.@spawn (push!(h.v, 1); nothing); push!(v, 1); wait(t))
        @test rules(f4) == [:use_after_move]
        # through a view
        @borrowck f5() = (v = [1, 2]; w = view(v, 1:1); t = Threads.@spawn (v[1] = 2; nothing); w[1] = 5; wait(t))
        @test rules(f5) == [:use_after_move]
        # through reshape
        @borrowck f6() = (v = [1, 2]; w = reshape(v, 2, 1); t = Threads.@spawn (v[1] = 2; nothing); w[1] = 5; wait(t))
        @test rules(f6) == [:use_after_move]
        # in the next iteration
        @borrowck f7() = (v = [1]; for i in 1:3; Threads.@spawn push!(v, i); end; nothing)
        @test rules(f7) == [:use_after_move]
        # on one path
        @borrowck f8(b::Bool) = (v = [1]; b && drop!(v); length(v))
        @test rules(f8, (Bool,)) == [:use_after_move]
        @borrowck f9() = (c = Channel{Vector{Int}}(1); v = [1]; put!(c, v); push!(v, 2); nothing)
        @test rules(f9) == [:use_after_move]
        @borrowck f10() = (v = [1]; l = Locked(v); push!(v, 2); with_lock(length, l))
        @test rules(f10) == [:use_after_move]
        # a captured variable that is assigned is in a box
        @borrowck f11() = (x = 0; t = Threads.@spawn (x += 1; nothing); x += 1; wait(t); 0)
        @test !isempty(rules(f11))
        # elements
        @borrowck f12() = (vv = [[1], [2]]; v = vv[1]; t = Threads.@spawn (push!(vv[1], 3); nothing); push!(v, 1); wait(t))
        @test rules(f12) == [:use_after_move]
        # copies of an array of arrays are shallow
        @borrowck f13() = (vv = [[1], [2]]; w = copy(vv); t = Threads.@spawn (push!(vv[1], 3); nothing); push!(w[1], 1); wait(t))
        @test rules(f13) == [:use_after_move]
        @borrowck f14() = (d = Dict(1 => [1]); v = d[1]; t = Threads.@spawn (push!(d[1], 3); nothing); push!(v, 1); wait(t))
        @test rules(f14) == [:use_after_move]
        @borrowck f15() = (vv = Vector{Int}[]; v = [1]; push!(vv, v); t = Threads.@spawn (push!(vv[1], 3); nothing); push!(v, 1); wait(t))
        @test rules(f15) == [:use_after_move]
        @borrowck f16() = (v = [1]; vv = map(i -> v, 1:2); t = Threads.@spawn (push!(vv[1], 3); nothing); push!(v, 1); wait(t))
        @test rules(f16) == [:use_after_move]
        @borrowck f17() = (v = [[1]]; w = filter(x -> true, v); t = Threads.@spawn (push!(w[1], 3); nothing); push!(v[1], 1); wait(t))
        @test rules(f17) == [:use_after_move]
        # a splatted tuple
        @borrowck f18() = (v = [1]; t = (v, 1); w = tuple(t...); s = Threads.@spawn (push!(v, 3); nothing); push!(w[1], 1); wait(s))
        @test rules(f18) == [:use_after_move]
        @borrowck f19() = (a = [1]; b = [2]; (a, b) = (b, a); t = Threads.@spawn (push!(a, 1); nothing); push!(b, 1); push!(a, 1); wait(t))
        @test :use_after_move in rules(f19)
        @borrowck f20() = (v = [1]; w = fill(v, 2); t = Threads.@spawn (push!(w[1], 1); nothing); push!(v, 1); wait(t))
        @test rules(f20) == [:use_after_move]
        # `put!` returns the value
        # two results of `fetch` are the same object
        @borrowck f22() = (t = Threads.@spawn [1]; a = fetch(t); b = fetch(t); s = Threads.@spawn (push!(a, 1); nothing); push!(b, 2); wait(s))
        @test rules(f22) == [:use_after_move]
        # in a closure in a structure
        @borrowck f23() = (v = [1]; f = () -> push!(v, 1); g = Ref(f); t = Threads.@spawn (g[](); nothing); push!(v, 1); wait(t))
        @test rules(f23) == [:use_after_move]
        @borrowck f21() = (c = Channel{Vector{Int}}(1); v = put!(c, [1]); push!(v, 2); nothing)
        @test !isempty(rules(f21))
    end
    @testset "drop" begin
        @borrowck f1() = (v = [1]; drop!(v); length(v))
        @test rules(f1) == [:use_after_move]
        @borrowck f2(v::Vector{Int}) = (drop!(v); nothing)
        @test rules(f2, (Vector{Int},)) == [:not_owned]
        @borrowck f3() = (o = Owned{Int}(3); drop!(o); o[1])
        @test rules(f3) == [:use_after_move]
        @borrowck f4() = (o = Owned{Int}(3); drop!(o); drop!(o))
        @test rules(f4) == [:use_after_move]
    end
    @testset "signatures" begin
        @borrowck f1(v::Vector{Int}) = (push!(v, 1); nothing)
        @test rules(f1, (Vector{Int},)) == [:read_only]
        @borrowck f2(v::Vector{Int}) = v
        @test rules(f2, (Vector{Int},)) == [:signature]
        @borrowck f3(v::Vector{Int}) = (t = Threads.@spawn length(v); wait(t))
        @test rules(f3, (Vector{Int},)) == [:not_owned]
        @own h=:mut f4(h::Holder, v::Vector{Int}) = (h.v = v; nothing)
        @test rules(f4, (Holder, Vector{Int})) == [:signature]
        @own a=:mut b=:mut f5(a::Vector{Int}, b::Vector{Int}) = (push!(a, 1); push!(b, 1); nothing)
        @borrowck f6() = (v = [1]; f5(v, v))
        @test rules(f6) == [:aliased_arguments]
        @borrowck f7() = (v = [1]; h = Holder(v); f5(v, h.v))
        @test rules(f7) == [:aliased_arguments]
        @own nosuch=:borrow f8(x::Int) = x
        @test rules(f8, (Int,)) == [:signature]
        @own x=:nosuch f9(x::Int) = x
        @test rules(f9, (Int,)) == [:signature]
        # a wrapper is no way around it
        @own x=:borrow f10(x::Vector{Int}) = Holder(x)
        @test rules(f10, (Vector{Int},)) == [:signature]
        @own x=:borrow f11(x::Vector{Int}) = () -> x
        @test rules(f11, (Vector{Int},)) == [:signature]
        # an argument of an unannotated callee
        @borrowck f12(v::Vector{Int}) = (g = w -> push!(w, 1); g(v); nothing)
        @test rules(f12, (Vector{Int},)) == [:read_only]
    end
    @testset "shared state" begin
        @borrowck f1() = (push!(VGLOBAL, 1); nothing)
        @test rules(f1) == [:shared_state]
        @borrowck f2() = VARGLOBAL + 1
        @test rules(f2) == [:shared_state]
        @borrowck f3() = (global VARGLOBAL = 2; nothing)
        @test rules(f3) == [:shared_state]
        @borrowck f4() = length(Base.DEPOT_PATH)
        @test rules(f4) == [:shared_state]
        @borrowck f5() = VCLOSURE()
        @test rules(f5) == [:shared_state]
        @eval @borrowck f6() = (push!($(Int[]), 1); nothing)
        @test rules(Base.invokelatest(getglobal, @__MODULE__, :f6)) == [:shared_state]
        @borrowck f7() = VREF[]
        @test rules(f7) == [:shared_state]
        @borrowck f8() = (with_lock(v -> (push!(v, 1); nothing), VLOCKED); Threads.atomic_add!(CLOSED, 1))
        @test accepted(f8)
    end
    @testset "with_lock" begin
        @borrowck f1() = (l = Locked([1]); v = with_lock(v -> v, l); push!(v, 1); nothing)
        @test !isempty(rules(f1))
        @borrowck f2() = (l = Locked([1]); o = Vector{Int}[]; with_lock(v -> (push!(o, v); nothing), l); length(o))
        @test !isempty(rules(f2))
        @borrowck f3() = (l = Locked([1]); with_lock(v -> (Threads.@spawn push!(v, 1); nothing), l))
        @test !isempty(rules(f3))
        @borrowck f4() = (l = Locked([1]); v = l.value; push!(v, 1); nothing)
        @test !isempty(rules(f4))
    end
    @testset "pointers and bounds" begin
        @borrowck f1() = (v = [1]; unsafe_load(pointer(v)))
        @test rules(f1) == [:dangling_pointer]
        @borrowck f2() = (v = [1]; GC.@preserve v unsafe_load(pointer(v)))
        @test rules(f2) == [:bounds]
        @borrowck f3() = (v = [1]; GC.@preserve v unsafe_load(checked_pointer(v, 1), 2))
        @test rules(f3) == [:bounds]
        @borrowck f4() = (v = [1]; GC.@preserve v unsafe_load(checked_pointer(v, 1), 0))
        @test rules(f4) == [:bounds]
        @borrowck f5(i::Int) = (v = [1]; GC.@preserve v unsafe_load(checked_pointer(v, 1), i))
        @test !isempty(rules(f5, (Int,)))
        @borrowck f6(i::Int) = (v = [1]; @inbounds v[i])
        @test rules(f6, (Int,)) == [:bounds]
        @borrowck f7() = (v = [1]; GC.@preserve v (p = checked_pointer(v, 1); push!(v, 2); unsafe_load(p)))
        @test rules(f7) == [:dangling_pointer]
        @borrowck f8() = (v = [1]; GC.@preserve v unsafe_load(checked_pointer(v, 1) + 8))
        @test !isempty(rules(f8))
        @borrowck f9() = unsafe_load(Ptr{Int}(0))
        @test !isempty(rules(f9))
        @borrowck f10(p::Ptr{Int}) = unsafe_load(p)
        @test !isempty(rules(f10, (Ptr{Int},)))
        @borrowck f11() = (v = [1]; GC.@preserve v unsafe_load(Ptr{NTuple{4,Int}}(checked_pointer(v, 1))))
        @test !isempty(rules(f11))
        @borrowck f12(t::Tuple{Int,Int}, i::Int) = getfield(t, i, false)
        @test rules(f12, (Tuple{Int,Int}, Int)) == [:bounds]
        @borrowck f13(v::Vector{Int}, i::Int) = Base.unsafe_getindex(v, i)
        @test !isempty(rules(f13, (Vector{Int}, Int)))
        @borrowck f14() = GC.@preserve VGLOBAL unsafe_store!(pointer("abc"), 0x01)
        @test !isempty(rules(f14))
        @borrowck f15(v::Vector{Int}, i::Int) = Core.memoryrefget(Core.memoryrefnew(v.ref, i, false), :not_atomic, false)
        @test :bounds in rules(f15, (Vector{Int}, Int))
        @borrowck f16() = (v = zeros(4); @simd for i in 1:5; @inbounds v[i] = 1; end; nothing)
        @test :bounds in rules(f16)
    end
    # memory safety relies on invariants of types in Base
    @testset "invariants of Base" begin
        @borrowck f1() = (v = [1]; setfield!(v, :size, (100,)); v[50])
        @test rules(f1) == [:unsupported]
        @borrowck f2() = (v = zeros(Int, 100); w = [1]; setfield!(v, :ref, w.ref); v[50])
        @test rules(f2) == [:unsupported]
        @borrowck f3() = (d = Dict(1 => 1); empty!(d.vals); d[1])
        @test rules(f3) == [:unsupported]
        @borrowck f4() = (o = Owned{Int}(1); o.len = 100; o[50])
        @test rules(f4) == [:unsupported]
        @borrowck f5() = (o = Owned{Int}(1); p = o.ptr; drop!(o); unsafe_load(p))
        @test !isempty(rules(f5))
        @borrowck f6() = (v = [1]; w = SubArray(v, (1:100,)); w[50])
        @test !isempty(rules(f6))
        @borrowck f7() = (d = Dict(1 => 1); iterate(d, -1000000) === nothing)
        @test rules(f7) == [:unsupported]
        # a view does not check the length of its array
        @borrowck f8() = (v = zeros(Int, 100); w = view(v, 50:100); resize!(v, 1); sizehint!(v, 1); w[50])
        @test rules(f8) == [:bounds]
        # `filter` and `map` rely on the length
        @borrowck f9() = (v = [1]; filter(x -> (length(v) < 1000 && push!(v, 1); true), v))
        @test rules(f9) == [:aliased_arguments]
        @borrowck f10() = (v = [1]; map(x -> (length(v) < 1000 && push!(v, 1); x), v))
        @test rules(f10) == [:aliased_arguments]
        @borrowck f11() = (vv = [[1]]; map(x -> (push!(vv, x); 1), vv); 1)
        @test rules(f11) == [:aliased_arguments]
        @borrowck f12() = (v = [1]; [(push!(v, 1); x) for x in v])
        @test rules(f12) == [:aliased_arguments]
        @borrowck f13() = (v = [1]; s = 0; for x in v; s += x; length(v) < 10 && push!(v, 1); end; s)
        @test accepted(f13) && f13() == 10
        @borrowck f14() = String(@view UInt8[1][1:1])
        @test !isempty(rules(f14))
    end
    @testset "finalizers" begin
        @borrowck f1() = (c = Cell(1); v = [1]; finalizer(x -> (push!(v, x.x); nothing), c); push!(v, 2); nothing)
        @test rules(f1) == [:finalizer]
        @borrowck f2() = (c = Holder([1]); finalizer(x -> (push!(VGLOBAL, 1); nothing), c); nothing)
        @test !isempty(rules(f2))
        @borrowck f3() = (v = [1]; c = Holder(v); finalizer(x -> (x.v[1] = 1; nothing), c); v[1] = 5; nothing)
        @test rules(f3) == [:finalizer]
        @borrowck f4() = (c = Cell(1); finalizer(x -> (Threads.@spawn x.x; nothing), c); nothing)
        @test :finalizer in rules(f4)
        # the ordinary optimization of finalizers is wrong for this, and is not used in annotated methods only
        @borrowck f5(b::Bool) = (g = b -> (c = Cell(1); b && finalizer(x -> (x.x = 0; nothing), c); c.x); g(b))
        @test rules(f5, (Bool,)) == [:unsupported]
    end
    @testset "what is not understood" begin
        @borrowck f1() = notannotated([1])
        @test rules(f1) == [:unsupported]
        @borrowck f2(x::Vector{Any}) = length(string(x[1]))
        @test rules(f2, (Vector{Any},)) == [:unsupported]
        @borrowck f3() = eval(:(1 + 1))
        @test !isempty(rules(f3))
        @borrowck f4(f) = Base.invokelatest(f, 1)
        @test !isempty(rules(f4, (typeof(sin),)))
        @borrowck f5() = ccall(:getpid, Cint, ())
        @test rules(f5) == [:unsupported]
        @borrowck f6(v::Vector{Int}) = try v[1] catch e; e.a[1] end
        @test !isempty(rules(f6, (Vector{Int},)))
        @borrowck f7() = (v = zeros(3); Threads.@threads for i in 1:3; v[i] = i; end; sum(v))
        @test !isempty(rules(f7))
        @borrowck f8(x::WithGetproperty) = length(x.v)
        @test !isempty(rules(f8, (WithGetproperty,)))
        @borrowck f9(v::Vector{Pirate}) = v[1].x
        @test !isempty(rules(f9, (Vector{Pirate},)))
        @borrowck f10(x::Int) = genfun(x)
        @test !isempty(rules(f10, (Int,)))
        @borrowck f11(v::Vector{Int}) = GC.@preserve v (unsafe_wrap(Array, pointer(v), 100)[50])
        @test !isempty(rules(f11, (Vector{Int},)))
        @borrowck f12(x::Cell) = (unsafe_pointer_to_objref(pointer_from_objref(x))::Cell).x
        @test !isempty(rules(f12, (Cell,)))
        @borrowck f13() = Base.llvmcall("ret i64 0", Int, Tuple{})
        @test !isempty(rules(f13))
        @borrowck f14() = (task_local_storage(:a, 1); nothing)
        @test !isempty(rules(f14))
        @borrowck f15() = (w = WeakRef([1]); w.value === nothing)
        @test !isempty(rules(f15))
        @borrowck f16() = (t = Threads.@spawn 1; t.result === 1)
        @test !isempty(rules(f16))
        @borrowck f17(x::Int) = Base.@assume_effects :nothrow :noub :foldable x + 1
        @test rules(f17, (Int,)) == [:unsupported]
        @borrowck f18(v::Vector{Int}) = sum(x -> x > 0 ? x : "a", v)
        @test !isempty(rules(f18, (Vector{Int},)))
        @borrowck f19(x::Int, y::Int) = Core.Intrinsics.unchecked_sdiv_int(x, y)
        @test !isempty(rules(f19, (Int, Int)))
        # entry points must not take pointers
        @borrowck f20(p::Ptr{Int}) = p == C_NULL
        @test !isempty(rules(f20, (Ptr{Int},)))
    end
end

# recursion
@own x=:borrow function recb1(x::BNode, n::Int) n == 0 ? x.v : recb2(x, n - 1) + 1 end
@own x=:borrow function recb2(x::BNode, n::Int) n == 0 ? x.v : recb1(x, n - 1) + 1 end
@borrowck recok(n::Int) = recb1(BNode(nothing, n), n)
# an error in one member of the cycle is found
@own x=:borrow function recc1(x::BNode, n::Int) n == 0 ? x.v : recc2(x, n - 1) + 1 end
@own x=:borrow function recc2(x::BNode, n::Int) x.v = 1; n == 0 ? x.v : recc1(x, n - 1) + 1 end
@borrowck recbad(n::Int) = recc1(BNode(nothing, n), n)
@testset "recursion" begin
    @test accepted(recok, (Int,))
    @test recok(3) == 6
    @test rules(recbad, (Int,)) == [:read_only]
    @test getrule(recbad, 0) === :none
    @test getrule(recbad, 2) === :read_only
    # an inferred signature
    @borrowck f1(n::Int) = (g = (v, n) -> n == 0 ? v : v; v = [1]; w = g(v, n); drop!(v); length(w))
    @test rules(f1, (Int,)) == [:use_after_move]
end

@testset "definitions" begin
    @own x=:mut ret=:x function o1(x::Vector{T}) where {T<:Real} push!(x, one(T)) end
    @test o1([2]) == [2, 1]
    @own x=:mut o2(x::Vector{Int}; n::Int=1)::Int = (push!(x, n); length(x))
    @test o2([1]; n=3) == 2
    @test rules(o2, (Vector{Int},)) == []
    @borrowck @inline o3(x::Int) = x + 1
    @test o3(1) == 2
    @inline @borrowck o4(x::Int) = x + 1
    @test o4(1) == 2
    @borrowck o5(x::Int, y::Int=2) = x + y
    @test o5(1) == 3 && accepted(o5, (Int,))
    for ex in (:(@own x=:borrow), :(@own), :(@own 1 f(x) = x), :(@own x=1 f(x) = x), :(@borrowck x + 1),
               :(@own trusted=1 f(x) = x), :(@check_program 1), :(@check_program f(; a=1)))
        @test_throws ArgumentError macroexpand(@__MODULE__, ex)
    end
    # without checked callers, the markers do nothing
    plain(n) = (a = zeros(n); drop!(a); move(a); borrow_mut(borrow(a))[1])
    @test plain(1) == 0.0
    @borrowck f1() = (v = [1]; m = borrow_mut(v); push!(v, 1); push!(m, 2); length(v))
    r = Base._check_ownership(f1)
    @test isempty(r.violations) && length(r.lints) == 1
end

@testset "trusted signatures" begin
    @own trusted=:getpid_has_no_arguments mypid() = ccall(:getpid, Cint, ())
    @borrowck f1() = mypid() > 0
    @test accepted(f1)
    @test any(t -> t[1] == "mypid" && t[3] == "getpid_has_no_arguments", Base._check_ownership(f1).trusted)
    @test f1()
    # callers rely on the signature
    @own trusted=:for_a_test v=:move sink(v::Vector{Int}) = nothing
    @borrowck f2() = (v = [1]; sink(v); length(v))
    @test rules(f2) == [:use_after_move]
end

# `check_program` as a whole, with the second checker and the text of its errors
include("borrowck/report.jl")

@testset "violations are errors when compiled" begin
    @borrowck f1(n::Int) = (a = zeros(n); drop!(a); a[1])
    @test getrule(f1, 2) === :use_after_move
    # what is only not understood is no error
    @borrowck f2(v::Vector{Any}) = length(string(v[1]))
    @test f2(Any[12]) == 2
    # callers can handle the error, so inference must not have concluded that there is none
    f3(n) = try f1(n); 1 catch e; e::BorrowCheckError; 2 end
    @test f3(3) == 2
    # a rejected body can be inlined
    @borrowck f4(n::Int; kw=1) = (a = zeros(n); drop!(a); a[1] + kw)
    f5(n; kw=1) = f4(n; kw)
    @test getrule(f5, 2) === :use_after_move
    ir = only(Base.code_ircode(f1, (Int,)))[1]
    @test ir.cfg.blocks[1].preds == [0]
    e = try f1(3) catch e; e end
    @test e.line > 0 && e.func == "f1"
    # in a closure
    @borrowck f6() = (g = () -> (v = [1]; drop!(v); length(v)); g())
    @test getrule(f6) === :use_after_move
    @test getrule((@borrowck f7(v::Vector{Int}) = (push!(v, 1); nothing)), [1]) === :read_only
end

# The number of hints of each kind in compiled code
function compiled_hints(@nospecialize(f), @nospecialize(tt=()))
    ir = only(Base.code_ircode(f, tt))[1]
    return (count(s -> BC.bck_is_release(s) && !BC.bck_is_cell_free(s), ir.stmts.stmt), count(s -> BC.bck_is_finhint(s), ir.stmts.stmt))
end
@noinline clearcell(c::Cell) = (c.x = 0; nothing)
closecell(c::Cell) = (c.x = 0; Threads.atomic_add!(CLOSED, 1); nothing)
@own ret=:fresh function newcell(n::Int)
    @noinline
    c = Cell(n)
    finalizer(closecell, c)
    return c
end
@own c=:borrow readcell(c::Cell) = (@noinline; c.x)

mutable struct WithCell; const cell::Cell; n::Int; end
mutable struct HasCell; cell::Cell; n::Int; end
@noinline @borrowck wrapcell(n::Int) = WithCell(newcell(n), n)
@noinline @borrowck wrapwrap(n::Int) = (n, wrapcell(n))
@noinline @borrowck hidecell(n::Int) = (h = HasCell(Cell(0), n); h.cell = newcell(n); h)

mutable struct VecFin; const v::Vector{Int}; n::Int; end
const SUMS = Int[]
@own trusted=:for_a_test sumfin(x::VecFin) = (@noinline; push!(SUMS, sum(x.v)); nothing)
@own x=:mut laterfin(x::VecFin) = (@noinline; x.n = 0; nothing)
@own ret=:fresh vecfin(n::Int) = (@noinline; x = VecFin(fill(1, n), 1); finalizer(sumfin, x); x)
@own v=:mut ret=:v vecfin(v::Vector{Int}) = (@noinline; x = VecFin(v, 1); finalizer(sumfin, x); x)

accepted_quietly(@nospecialize(f), @nospecialize(tt)) = isempty(Base._check_ownership(f, tt).violations)
struct Leafy; l::Union{Nothing,Leafy}; r::Union{Nothing,Leafy}; end
@noinline @borrowck step_(v::Vector{Float64}) = (w = similar(v); for i in eachindex(v); w[i] = v[i] + 1; end; w)
@borrowck leafy(d::Int) = d == 0 ? Leafy(nothing, nothing) : Leafy(leafy(d - 1), leafy(d - 1))
@borrowck leaves(t::Leafy) = 1 + (t.l === nothing ? 0 : leaves(t.l)) + (t.r === nothing ? 0 : leaves(t.r))
@noinline @borrowck pair_(n::Int) = (ones(n), fill(2.0, n))
@noinline @borrowck twice_(n::Int) = (v = ones(n); (v, v))
@noinline @own ret=:v with_(v::Vector{Float64}) = (v, v)
@noinline @borrowck holder_(n::Int) = Holder(zeros(Int, n))
@noinline @borrowck step_(v::Vector{Int}) = (w = similar(v); for i in eachindex(v); w[i] = v[i] + 1; end; w)
struct Leaf <: Shape; r::Float64; end
@borrowck leaf_(c::Circle) = Leaf(1.0)
@borrowck twice_const(n::Int) = 2n
@noinline @borrowck rejected_(n::Int) = (v = [n]; w = move(v); length(v) + length(w))
@borrowck function small_(n::Int, k::Int)
    s = 0.0
    for i in 1:k
        v = zeros(n)
        v[1] = i
        w = v .+ 1.0
        s += w[1]
    end
    return s
end
@testset "arrays of 500 to 2000 bytes" begin
    @test accepted_quietly(small_, (Int, Int))
    for n in (1, 62, 63, 100, 249, 250, 251)
        @test small_(n, 10000) == sum(2.0:10001.0)
        a = @allocated small_(n, 10000)
        # (The objects of the arrays are not released, and lead to a collection in about one of 50 of these calls)
        pauses() = (g = Base.gc_num().pause; small_(n, 10000); Base.gc_num().pause - g)
        500 < 8n <= 2000 && get(ENV, "JULIA_GC_POISON_RELEASED", "0") == "0" && @test minimum(_ -> pauses(), 1:3) == 0
    end
end

@testset "effects of annotated methods" begin
    # accepted methods are as good as those without annotation: evaluated at compile time, or returned as a constant
    for (f, tt) in ((leaf_, (Circle,)), (twice_const, (Int,)))
        f === leaf_ ? f(Circle(1.0)) : f(1)
        e = Base.infer_effects(f, tt)
        @test BC.is_foldable(e) && BC.is_nothrow(e)
    end
    @test only(Base.return_types(() -> Val(twice_const(3)))) === Val{6}
    @test !any(s -> Base.isexpr(s, :invoke), only(Base.code_ircode(leaf_, (Circle,)))[1].stmts.stmt)
    s = Ref{Any}(Circle(1.0))
    dispatched(s) = (leaf_(s[]); nothing)
    dispatched(s)
    @test (@allocated dispatched(s)) == 0
    # a rejected one still throws, and its callers keep their handlers, also if the result is not used
    caught() = try rejected_(3); 0 catch e; e isa BorrowCheckError ? 1 : 2 end
    @test caught() == 1
    @test !BC.is_nothrow(Base.infer_effects(rejected_, (Int,)))
    @test_throws BorrowCheckError (() -> (rejected_(3); nothing))()
end

const VALIDATOR_CONST = [1, 2]
# Methods of others that code of Base calls internally
struct Overloaded; x::Float64; end
struct NotOverloaded; x::Float64; end
const KEPT = Any[]
@noinline Base.fill!(a::Vector{Overloaded}, x::Overloaded) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
const POOLED = Vector{Overloaded}(undef, 1000)
@noinline Base.similar(::Vector{Overloaded}, ::Type{Overloaded}, d::Dims{1}) = resize!(POOLED, d[1])
@borrowck overloaded(x::Float64) = x + 1
@borrowck notoverloaded(x::Float64) = x + 1
@noinline Base.copyto!(d::Vector{Float64}, b::Broadcast.Broadcasted{Nothing,<:Any,typeof(overloaded)}) =
    (push!(KEPT, d); invoke(copyto!, Tuple{AbstractArray,Broadcast.Broadcasted{Nothing}}, d, b))
struct HarmlessKey <: Integer; x::Int; end
Base.:(==)(a::HarmlessKey, b::Integer) = a.x == b
Base.:(==)(a::Integer, b::HarmlessKey) = a == b.x
Base.convert(::Type{Int}, a::HarmlessKey) = a.x
@noinline log_exceptions() = @error "failed" exception=current_exceptions()
global VALIDATOR_KEEPS = nothing
@noinline readscope() = Core.current_scope()
@testset "hints" begin
    old_debug = BC.BCK_DEBUG[]
    BC.BCK_DEBUG[] = true
    @testset "buffers" begin
        @borrowck f1(n::Int) = (v = collect(1:n); s = sum(v); s + 1)
        @test compiled_hints(f1, (Int,)) == (1, 0)
        @test f1(10000) == sum(1:10000) + 1
        Base.donotdelete(f1(10000))
        # it is freed at once
        g() = (f1(100000); b = Base.gc_num(); f1(100000); Base.GC_Diff(Base.gc_num(), b).freecall)
        g()
        @test g() >= 1
        # one on each way out
        @borrowck f2(n::Int) = (v = zeros(n); n > 3 ? v[1] : v[2] + 1)
        @test compiled_hints(f2, (Int,))[1] >= 1
        @test f2(500) == 0.0 && f2(2) == 1.0
        # in each iteration
        @borrowck f3(n::Int) = (s = 0; for i in 1:n; v = fill(i, 1000); s += v[1]; end; s)
        @test compiled_hints(f3, (Int,))[1] >= 1
        @test f3(100) == 5050
        # not for what is returned, or belongs to someone else
        @borrowck f4(n::Int) = (v = zeros(n); v[1] = 1; v)
        @test compiled_hints(f4, (Int,)) == (0, 0)
        @borrowck f5(v::Vector{Int}) = sum(v)
        @test compiled_hints(f5, (Vector{Int},)) == (0, 0)
        @own v=:move f6(v::Vector{Int}) = sum(v)
        @test compiled_hints(f6, (Vector{Int},)) == (0, 0)
        # for the inner vectors, but not for a buffer of references
        @borrowck f7() = (v = [[1], [2]]; length(v))
        ir = only(Base.code_ircode(f7, ()))[1]
        cleared = [BC.widenconst(BC.argextype(s.args[6], ir)) for s in ir.stmts.stmt if BC.bck_is_release(s) && !BC.bck_is_cell_free(s)]
        @test cleared == [Memory{Int}, Memory{Int}]
        # a hint in a method that is inlined elsewhere could get out of sight
        f8(n) = f1(n) + 1
        @test compiled_hints(f8, (Int,)) == (0, 0)
        # the same values as without hints
        @borrowck function f9(n::Int)
            v = Float64[]
            for i in 1:n
                push!(v, i)
            end
            w = map(sqrt, v)
            m = reshape(w, :, 2)
            return sum(m) + length(v) + v[end]
        end
        @test f9(4000) == sum(sqrt, 1:4000) + 8000
        # a value that comes through a handler is not defined on all ways
        @borrowck function f11(s::String, n::Int)
            v = zeros(Int, n)
            r = try
                parse(Int, s) + v[5]
            catch
                push!(v, 4)
                -1
            finally
                push!(v, 5)
            end
            return r + length(v)
        end
        for s in ("1", "x")
            @test f11(s, 1000) == (s == "1" ? 1002 : 1001)
        end
        # `v` dies at a block that holds nothing but phi nodes
        @borrowck function f12(n::Int, s::String)
            t = 0
            v = fill(3, n)
            w = fill(2, n)
            for k in 1:3
                t = t % 1000 + sum(v)
            end
            try
                t > 10^6 && return t
                t += parse(Int, s)
            finally
                w[1] = 5
            end
            return t + sum(w)
        end
        ir = only(Base.code_ircode(f12, (Int, String)))[1]
        BC.verify_ir(ir)
        @test count(BC.bck_is_release, ir.stmts.stmt) >= 1
        @test f12(3, "7") == 27 + 7 + 9
        @test_throws ArgumentError f12(1000, "x")
        # `drop!`
        @borrowck f10(n::Int) = (v = zeros(n); x = v[1]; drop!(v); x)
        @test f10(1000) == 0.0
    end
    # How many buffers are freed early, without any collection. The arrays here are larger than what the pools serve.
    function freed(f, args...)
        f(args...)
        GC.enable(false)
        try
            before = Base.gc_num()
            f(args...)
            return Base.GC_Diff(Base.gc_num(), before).freecall
        finally
            GC.enable(true)
        end
    end
    @testset "values that are replaced" begin
        # each old value dies when the variable gets a new one
        @borrowck function f1(n::Int, k::Int)
            v = zeros(n)
            for _ in 1:k
                v = step_(v)
            end
            return sum(v)
        end
        @test f1(1000, 10) == 10000
        @test freed(f1, 1000, 10) == 11
        # but the first one belongs to the caller
        @borrowck function f2(v::Vector{Float64}, k::Int)
            for _ in 1:k
                v = step_(v)
            end
            return sum(v)
        end
        given = zeros(1000)
        @test f2(given, 10) == 10000
        @test all(iszero, given)
        @test freed(f2, given, 1) == 0
        # two that change places
        @borrowck function f3(n::Int, k::Int)
            a = zeros(n)
            b = ones(n)
            for _ in 1:k
                a, b = b, step_(a)
            end
            return sum(a) + 2 * sum(b)
        end
        @test f3(1000, 1) == 1000 + 2000
        @test f3(1000, 3) == f3(500, 3) * 2
        @test freed(f3, 1000, 10) >= 11
        # the old value is still in use somewhere else
        @borrowck function f4(n::Int, k::Int)
            all_ = Vector{Float64}[]
            v = zeros(n)
            for _ in 1:k
                push!(all_, v)
                v = step_(v)
            end
            s = 0.0
            for w in all_
                s += w[n]
            end
            return s
        end
        @test f4(1000, 10) == 45
        @test freed(f4, 1000, 10) <= 2 # initial v after `all_` dies plus the unused final `step_(v)` at loop exit
        # the way out of a loop, and an operand that a branch keeps
        @borrowck function f5(n::Int, k::Int)
            r = zeros(n)
            b = zeros(n)
            while k > 0
                isodd(k) && (r = step_(b))
                b = step_(b)
                k >>= 1
            end
            return r[1]
        end
        @test f5(1000, 5) == 3
        @test f5(1000, 6) == 3
        @test freed(f5, 1000, 5) >= 5
        # temporary values of nested calls
        @borrowck f6(n::Int) = sum(step_(step_(step_(zeros(n)))))
        @test f6(1000) == 3000
        @test freed(f6, 1000) == 4
    end
    @testset "parts of new values" begin
        @borrowck f1(n::Int) = (p = pair_(n); sum(p[1]) + sum(p[2]))
        @test f1(1000) == 3000
        @test freed(f1, 1000) == 2
        @borrowck f2(n::Int) = begin a, b = pair_(n); s = sum(a); b[1] = s; b[1] end
        @test f2(1000) == 1000
        @test freed(f2, 1000) == 2
        # one of them is returned: nothing says that the other one is not the same array
        @borrowck f3(n::Int) = begin a, b = pair_(n); a end
        @test f3(1000) == ones(1000)
        @test freed(f3, 1000) == 0
        # what is in the field when the object dies
        @borrowck f4(n::Int) = (h = holder_(n); h.v = step_(h.v); length(h.v))
        @test f4(1000) == 1000
        @test freed(f4, 1000) >= 1
        # the object outlives the function, or its field does
        @borrowck f5(n::Int) = (h = holder_(n); h.v)
        @test f5(1000) == zeros(Int, 1000)
        @test freed(f5, 1000) == 0
        # both fields refer to the same array: the second hint finds nothing
        @borrowck f6(n::Int) = (p = twice_(n); sum(p[1]) + sum(p[2]))
        @test f6(1000) == 2000
        @test freed(f6, 1000) == 1
        # an array that the caller has too
        @borrowck f7(v::Vector{Float64}) = (p = with_(v); sum(p[1]) + sum(p[2]))
        given = ones(1000)
        @test f7(given) == 2000
        @test given == ones(1000)
    end
    @testset "growth" begin
        @borrowck f1(n::Int) = (v = Int[]; for i in 1:n; push!(v, i); end; v)
        @test f1(10000) == 1:10000
        @test freed(f1, 10000) >= 4
        # of an array of the caller, in another method
        @own v=:mut fill_(v::Vector{Int}, n::Int) = (for i in 1:n; push!(v, i); end; nothing)
        @borrowck f2(n::Int) = (v = Int[]; fill_(v, n); fill_(v, n); sum(v))
        @test f2(10000) == 2 * sum(1:10000)
        @test freed(f2, 10000) >= 2
        @test compiled_hints(fill_, (Vector{Int}, Int)) == (0, 0)
        # another array uses the same buffer
        @borrowck function f3(n::Int)
            v = fill(7, n)
            m = reshape(v, :, 1)
            push!(v, 8)
            return m[1, 1] + m[n, 1] + v[end]
        end
        ir = only(Base.code_ircode(f3, (Int,)))[1]
        @test !any(BC.bck_is_growth, ir.stmts.stmt)
        @test (try f3(1000) catch e; e end) isa Union{Int,BorrowCheckError}
        # `append!`, `resize!` and the header of the array
        @borrowck function f4(n::Int)
            v = collect(1:n)
            append!(v, v)
            resize!(v, 4n)
            v[4n] = 5
            h = Holder(v)
            push!(h.v, 6)
            return v[1] + v[2n] + v[4n] + length(h.v)
        end
        @test_throws BorrowCheckError f4(1000) # `v` is passed twice
        @borrowck function f5(n::Int)
            v = collect(1:n)
            append!(v, copy(v))
            resize!(v, 4n)
            v[4n] = 5
            h = Holder(v)
            push!(h.v, 6)
            return v[1] + v[2n] + v[4n] + length(h.v)
        end
        @test f5(1000) == 1 + 1000 + 5 + 4001
        @test freed(f5, 1000) >= 3
    end
    @testset "broadcasting" begin
        @borrowck function f1(n::Int)
            x = ones(n)
            y = x .+ 2 .* x
            z = y .- 1
            z .= z .* z
            return sum(z)
        end
        @test accepted(f1, (Int,))
        @test f1(1000) == 4000
        @test freed(f1, 1000) == 3
        # user functions are checked, and may not touch the operands
        @borrowck halve(x::Float64) = x / 2
        @borrowck f2(n::Int) = sum(halve.(ones(n)))
        @test accepted(f2, (Int,))
        @test f2(1000) == 500
        @test freed(f2, 1000) == 2
        @borrowck f3(v::Vector{Float64}) = (g = x -> (push!(v, x); x); sum(g.(v)))
        @test !accepted_quietly(f3, (Vector{Float64},))
        # an operand that overlaps with the destination
        @borrowck f4(n::Int) = (v = collect(1:n); view(v, 2:n) .= view(v, 1:n-1); v[n])
        @test f4(1000) == 999
        # elements that are not numbers
        @borrowck f5(v::Vector{Vector{Int}}) = length.(v)
        @test !accepted_quietly(f5, (Vector{Vector{Int}},))
        @borrowck f6(x::Vector{Float64}, y::Vector{Float64}) = x .+ y
        @test accepted(f6, (Vector{Float64}, Vector{Float64}))
        @test_throws DimensionMismatch f6(ones(1000), ones(999))
    end
    @testset "exceptions" begin
        # an exception that was caught may still refer to an array, also after its handler threw another one
        @borrowck function f1(n::Int)
            v = collect(1:n)
            s = 0
            try
                s = v[n+1]
            catch
                s = v[2]
                s == 2 && rethrow()
            end
            return s
        end
        a = try f1(1000) catch e; e.a end
        @test a == 1:1000
        @noinline @borrowck may(s::Int) = (s == 2 && throw(ArgumentError("x")); s)
        @borrowck function f2(n::Int)
            v = collect(1:n)
            s = 0
            try
                s = v[n+1]
            catch
                s = v[2]
                s = may(s)
            end
            return s
        end
        a = try f2(1000) catch; first(current_exceptions()).exception.a end
        @test a == 1:1000
        # any function can get the exception from the stack, although it was not given to it
        caught() = (first(current_exceptions()).exception::DomainError).val::Vector{Float64}
        @noinline store_caught!(vs) = (push!(vs, caught()); nothing)
        @noinline fail(v) = throw(DomainError(v, "x"))
        @borrowck f5(n::Int) = (v = zeros(n) .+ 2; w = try; throw(DomainError(v, "x")); catch; caught(); end; u = fill(0.5, n); sum(w) + 0 * u[1])
        @borrowck f6(n::Int) = (v = zeros(n) .+ 2; w = try; fail(v); catch; map(i -> caught(), 1:2)[1]; end; u = fill(0.5, n); sum(w) + 0 * u[1])
        @borrowck f7(n::Int) = (v = zeros(n) .+ 2; ws = Vector{Float64}[]; try; fail(v); catch; store_caught!(ws); end; u = fill(0.5, n); sum(ws[1]) + 0 * u[1])
        @borrowck f8(n::Int) = (v = zeros(n) .+ 2; w = [0.0]; try; try; fail(v); finally; w = caught(); end; catch; end; u = fill(0.5, n); sum(w) + 0 * u[1])
        for f in (f5, f6, f7, f8), n in (100, 1000)
            @test f(n) == 2n
        end
        # after a handler, all that the exception may refer to is left to the collector
        @borrowck function f4(n::Int)
            v = collect(1:n)
            return try
                v[n+1]
            catch
                0
            end
        end
        @test f4(1000) == 0
        @test freed(f4, 1000) == 0
        # a handler gets the value from before or after an assignment
        @borrowck function f3(n::Int, k::Int)
            v = zeros(n)
            try
                for i in 1:n
                    v = step_(v)
                    i == k && v[n+1] == 1.0 && return 1.0
                end
            catch
                return sum(v)
            end
            return 0.0
        end
        @test f3(1000, 1) == 1000
        @test f3(1000, 4) == 4000
    end
    @testset "literals of a type that allows references" begin
        # `Leafy(nothing, nothing)` is a literal after constant folding
        @borrowck f3(d::Int) = leaves(leafy(d))
        @test accepted(f3, (Int,))
        @test f3(4) == 31
    end
    @testset "`get!` with a function" begin
        @borrowck function f1(ws::Vector{String})
            d = Dict{String,Vector{Int}}()
            for i in 1:length(ws)
                push!(get!(() -> Int[], d, ws[i]), i)
            end
            return length(d)
        end
        @test accepted(f1, (Vector{String},))
        @test f1(["a", "b", "a"]) == 2
    end
    @testset "finalizers" begin
        @borrowck f1(n::Int) = (c = newcell(n); readcell(c))
        @test compiled_hints(f1, (Int,)) == (0, 1)
        before = CLOSED[]
        @test f1(41) == 41
        @test CLOSED[] == before + 1
        # registered here: the finalizer is called directly
        @borrowck function f2(n::Int)
            c = Cell(n)
            finalizer(closecell, c)
            return readcell(c)
        end
        before = CLOSED[]
        @test f2(3) == 3
        @test CLOSED[] == before + 1
        # with a finalizer that does not throw, and nothing in between that may: the finalizer is called directly
        @borrowck f9(n::Int) = (s = 0; for i in 1:n; c = Cell(i); finalizer(clearcell, c); c.x += 1; s += c.x; end; s)
        ir = only(Base.code_ircode(f9, (Int,)))[1]
        BC.verify_ir(ir)
        @test compiled_hints(f9, (Int,)) == (0, 0)
        @test !any(s -> Base.isexpr(s, :call) && BC.singleton_type(BC.argextype(s.args[1], ir)) === Core.finalizer, ir.stmts.stmt)
        @test any(s -> Base.isexpr(s, :invoke) && BC.get_ci_mi(s.args[1]).def.name === :clearcell, ir.stmts.stmt)
        @test f9(3) == 9
        # only if it is registered
        @borrowck function f3(b::Bool)
            c = Cell(5)
            b && finalizer(closecell, c)
            return readcell(c)
        end
        before = CLOSED[]
        @test f3(false) == 5
        @test CLOSED[] == before
        @test f3(true) == 5
        @test CLOSED[] == before + 1
        # once, although it is used in a loop
        @borrowck function f4(n::Int)
            c = Cell(n)
            s = 0
            for i in 1:3
                s += readcell(c)
                i == 1 && finalizer(closecell, c)
            end
            return s
        end
        before = CLOSED[]
        @test f4(2) == 6
        @test CLOSED[] == before + 1
        # in each iteration
        @borrowck f5(n::Int) = (s = 0; for i in 1:n; c = newcell(i); s += readcell(c); end; s)
        before = CLOSED[]
        @test f5(10) == 55
        @test CLOSED[] == before + 10
        # an exception leaves it to the collector
        @borrowck f6(n::Int) = (c = newcell(n); n > 1 && error("x"); readcell(c))
        before = CLOSED[]
        @test_throws ErrorException f6(2)
        @test CLOSED[] == before
        GC.gc() # not in the middle of a test below
        # it is returned
        @borrowck f7(n::Int) = newcell(n)
        before = CLOSED[]
        cell = f7(1)
        @test CLOSED[] == before
        finalize(cell)
        @test CLOSED[] == before + 1
        # the finalizer belongs to an object in the result of a callee: the hint has to name that object
        @borrowck f10(n::Int) = (w = wrapcell(n); w.n + readcell(w.cell))
        @borrowck f11(n::Int) = (w = wrapwrap(n); w[2].n + readcell(w[2].cell))
        for f in (f10, f11), k in 1:3
            before = CLOSED[]
            @test f(20) == 40
            @test CLOSED[] == before + 1
        end
        # not known where it is: then there is no hint for it, but that of the other one stays
        @borrowck f12(n::Int) = (w = hidecell(n); c = newcell(n); w.n + readcell(c))
        before = CLOSED[]
        @test f12(20) == 40
        @test CLOSED[] == before + 1
        # a hint takes constant time, however many finalizers there are
        others = [finalizer(clearcell, Cell(i)) for i in 1:10^5]
        f10(1)
        old = newcell(1)
        more = [finalizer(clearcell, Cell(i)) for i in 1:200]
        recent(x) = @ccall jl_gc_finalize_recent(x::Any)::Cint
        before = CLOSED[]
        @test recent(old) == 0 && CLOSED[] == before # too far away
        @test recent(more[1]) == 0 && more[1].x == 1
        @test recent(more[end-10]) == 1 && more[end-10].x == 0
        @test recent(more[end-10]) == 0
        @test all(c -> c.x != 0, others) && count(c -> c.x == 0, more) == 1 # nothing else was finalized
        finalize(old)
        @test CLOSED[] == before + 1
        @test minimum(@elapsed(recent(old)) for _ in 1:100) < 1e-5 # scanning all of them takes 100 μs
        # it is not run where the collector would not run it, and the program does not notice it
        before = CLOSED[]
        GC.enable_finalizers(false)
        try
            @test f1(41) == 41
            @test CLOSED[] == before
        finally
            GC.enable_finalizers(true)
        end
        GC.gc()
        @test CLOSED[] > before
        before = CLOSED[]
        @test @lock(ReentrantLock(), f1(41)) == 41
        @test CLOSED[] == before
        randomly(c::Cell) = (rand(); Libc.errno(5); closecell(c))
        let c = finalizer(randomly, Cell(1)), rng = copy(Random.default_rng())
            Libc.errno(0)
            ran = recent(c)
            e = Libc.errno()
            @test ran == 1 && e == 0 && rng == copy(Random.default_rng())
        end
        # memory that is not managed by the collector
        @borrowck f8(n::Int) = (o = Owned{Int}(n); o[1] = 3; o[1] + length(o))
        @test compiled_hints(f8, (Int,))[2] >= 1
        @test f8(5) == 8
    end
    @testset "what a finalizer may use is not freed" begin
        # It may run long after the hint. A trusted one may use arrays.
        @borrowck f1(n::Int) = (s = 0; for i in 1:4; x = vecfin(n); s += x.n + sum(x.v); end; s)
        @borrowck f2(n::Int) = (s = 0; for i in 1:4; x = VecFin(fill(1, n), 1); finalizer(sumfin, x); s += x.n + sum(x.v); end; s)
        @borrowck f3(n::Int) = (s = 0; for i in 1:4; x, _ = (vecfin(n), i); s += x.n + sum(x.v); end; s)
        @borrowck f4(n::Int) = (s = 0; for i in 1:4; v = fill(1, n); x = VecFin(v, 1); finalizer(sumfin, x); s += x.n + sum(v); end; s)
        @borrowck f5(n::Int) = (s = 0; for i in 1:4; v = fill(1, n); x = vecfin(v); s += x.n + sum(v); end; s)
        # one that was checked may have another method when it runs
        @borrowck f6(n::Int) = (s = 0; for i in 1:4; x = VecFin(fill(1, n), 1); finalizer(laterfin, x); s += x.n + sum(x.v); end; s)
        for f in (f1, f2, f3, f4, f5, f6), n in (1000, 100)
            empty!(SUMS)
            @test compiled_hints(f, (Int,))[1] == 0
            GC.enable_finalizers(false)
            try
                @test f(n) == 4n + 4
                f === f6 && @eval @own trusted=:for_a_test laterfin(x::VecFin) = sumfin(x)
                foreach(i -> fill(3, n), 1:20) # uses the memory again, if it was freed
            finally
                GC.enable_finalizers(true)
            end
            f(n)
            GC.gc()
            @test length(SUMS) == 8 && all(==(n), SUMS)
        end
        # one that cannot reach an array does not matter
        @borrowck f7(n::Int) = (c = newcell(n); v = fill(1, n); x = (c, v); s = sum(x[2]); s + readcell(x[1]))
        @noinline @borrowck withcell(n::Int) = (newcell(n), fill(1, n))
        @borrowck f8(n::Int) = (x = withcell(n); s = sum(x[2]); s + readcell(x[1]))
        for f in (f7, f8)
            @test compiled_hints(f, (Int,))[1] >= 1
            @test f(1000) == 2000
        end
    end
    @testset "validator" begin
        # it must reject hints that are not justified
        ok(f, tt, rewrite!) = (ir = only(Base.code_ircode(f, tt))[1]; rewrite!(ir); BC.bck_validate_hints(BC.compact!(ir)))
        @borrowck f1(n::Int) = (v = collect(1:n); s = sum(v); readcell(Cell(s)))
        @test ok(f1, (Int,), identity)[1] == 0
        # a hint at each position before the last use
        ir = only(Base.code_ircode(f1, (Int,)))[1]
        at = findfirst(BC.bck_is_release, ir.stmts.stmt)
        stmt = ir.stmts[at][:stmt]
        def = stmt.args[6]::Core.SSAValue
        lastuse = findlast(s -> Base.isexpr(s, :invoke) && s.args[1].def.def.name in (:sum, :_sum, :mapreduce, :_mapreduce, :mapreduce_impl), ir.stmts.stmt)
        if lastuse !== nothing && lastuse > def.id
            @test ok(f1, (Int,), ir -> BC.insert_node!(ir, Core.SSAValue(lastuse), BC.NewInstruction(copy(stmt), Cint)))[1] != 0
        end
        # of an argument
        f2(m::Memory{Int}) = ccall(:jl_gc_release_memory, Cint, (Any,), m)
        @test ok(f2, (Memory{Int},), identity)[1] != 0
        # something that was stored, returned, or is used through a pointer
        f3(h::Holder, n) = (m = Memory{Int}(undef, n); h.v = Base.wrap(Array, m, (n,)); ccall(:jl_gc_release_memory, Cint, (Any,), m); nothing)
        @test ok(f3, (Holder, Int), identity)[1] != 0
        f4(n) = (m = Memory{Int}(undef, n); ccall(:jl_gc_release_memory, Cint, (Any,), m); m)
        @test ok(f4, (Int,), identity)[1] != 0
        f5(n) = (m = Memory{Int}(undef, n); p = pointer(m); ccall(:jl_gc_release_memory, Cint, (Any,), m); unsafe_load(p))
        @test ok(f5, (Int,), identity)[1] != 0
        f6(n) = (m = Memory{Int}(undef, n); p = pointer(m); u = UInt(p) + 8; ccall(:jl_gc_release_memory, Cint, (Any,), m); unsafe_load(Ptr{Int}(u)))
        @test ok(f6, (Int,), identity)[1] != 0
        # in a loop, before the use in the next iteration
        f7(n) = (m = Memory{Int}(undef, n); s = 0; for i in 1:n; s += m[i]; ccall(:jl_gc_release_memory, Cint, (Any,), m); end; s)
        @test ok(f7, (Int,), identity)[1] != 0
        f8(n) = (m = Memory{Int}(undef, n); s = 0; for i in 1:n; s += m[i]; end; ccall(:jl_gc_release_memory, Cint, (Any,), m); s)
        @test ok(f8, (Int,), identity)[1] == 0
        # the other branch of a phi
        f9(n) = (a = Memory{Int}(undef, n); b = Memory{Int}(undef, n + 1); c = n > 3 ? a : b; ccall(:jl_gc_release_memory, Cint, (Any,), c); a[1])
        @test ok(f9, (Int,), identity)[1] != 0
        # another one in each iteration, or the one from the iteration before
        f10(n) = (s = 0; for i in 1:n; m = Memory{Int}(undef, n); m[1] = i; s += m[1]; ccall(:jl_gc_release_memory, Cint, (Any,), m); end; s)
        @test ok(f10, (Int,), identity)[1] == 0
        f11(n) = (s = 0; m = Memory{Int}(undef, n); m[1] = 1; for i in 1:n; k = Memory{Int}(undef, n); k[1] = i; ccall(:jl_gc_release_memory, Cint, (Any,), k); s += m[1]; m = k; end; s)
        @test ok(f11, (Int,), identity)[1] != 0
        f12(n) = (s = 0; m = Memory{Int}(undef, n); m[1] = 1; for i in 1:n; k = Memory{Int}(undef, n); k[1] = i; s += m[1]; ccall(:jl_gc_release_memory, Cint, (Any,), m); m = k; end; s)
        @test ok(f12, (Int,), identity)[1] == 0
        # a function that throws may get it on another way, but not afterwards
        f13(n) = (m = Memory{Int}(undef, n); n > 5 || throw(BoundsError(m, 1)); m[1] = 1; s = m[1]; ccall(:jl_gc_release_memory, Cint, (Any,), m); s)
        @test ok(f13, (Int,), identity)[1] == 0
        f14(n) = (m = Memory{Int}(undef, n); ccall(:jl_gc_release_memory, Cint, (Any,), m); n > 5 || throw(BoundsError(m, 1)); n)
        @test ok(f14, (Int,), identity)[1] != 0
        # a handler
        f15(n) = (m = Memory{Int}(undef, n); s = 0; try; s = parse(Int, string(n)); ccall(:jl_gc_release_memory, Cint, (Any,), m); s += parse(Int, string(n)); catch; s = m[1]; end; s)
        @test ok(f15, (Int,), identity)[1] != 0
        f16(n) = (m = Memory{Int}(undef, n); s = 0; try; Base.throw_boundserror(m, n); catch; ccall(:jl_gc_release_memory, Cint, (Any,), m); s = parse(Int, string(n)); end; s)
        @test ok(f16, (Int,), identity)[1] != 0
        f17(n) = (m = Memory{Int}(undef, n); s = 0; try; Base.throw_boundserror(m, n); catch; s = 1; end; ccall(:jl_gc_release_memory, Cint, (Any,), m); s)
        @test ok(f17, (Int,), identity)[1] != 0
        # the buffer from before a call, although the array still has it
        f18(v::Vector{Int}) = ccall(:jl_gc_release_memory, Cint, (Any,), v.ref.mem)
        @test ok(f18, (Vector{Int},), identity)[1] != 0
        f19(n) = (v = Vector{Int}(undef, n); r = v.ref; m = r.mem; push!(v, 1); Base._growth_hint(1, m, v); unsafe_load(pointer(m)))
        @test ok(f19, (Int,), identity)[1] != 0
        f20(n) = (v = Vector{Int}(undef, n); m = v.ref.mem; push!(v, 1); Base._growth_hint(1, m, v); v[1])
        @test ok(f20, (Int,), identity)[1] == 0
        # the header of a small array is freed too, so nothing may look at that either
        okc(f, tt) = BC.bck_validate_hints(only(Base.code_ircode(f, tt))[1], nothing, true)[1] == 0
        c1(n) = (m = Memory{Int}(undef, n); m[1] = 1; s = m[1]; ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); s)
        @test okc(c1, (Int,))
        c2(n) = (m = Memory{Int}(undef, n); ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); length(m))
        @test !okc(c2, (Int,))
        c3(n) = (m = Memory{Int}(undef, n); k = length(m); ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); k + 1)
        @test !okc(c3, (Int,)) # LLVM may load it where it is used
        c4(n, b) = (m = Memory{Int}(undef, n); ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); b && ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); n)
        @test !okc(c4, (Int, Bool))
        c5(n, @nospecialize(x)) = (m = Memory{Int}(undef, n); ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); m === x)
        @test !okc(c5, (Int, Any))
        c6(n) = (m = Memory{Int}(undef, n); s = 0; for i in 1:n; s += m[i]; i == 5 && ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); end; s)
        @test !okc(c6, (Int,))
        c7(n) = (s = 0; for i in 1:n; m = Memory{Int}(undef, 100); m[1] = i; s += m[1]; ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); end; s)
        @test okc(c7, (Int,))
        c8(h::Holder, n) = (m = Memory{Int}(undef, n); h.v = Base.wrap(Array, m, (n,)); ccall(:jl_gc_free_inline_memory, Cint, (Any,), m); nothing)
        @test !okc(c8, (Holder, Int))
        c9(m::Memory{Int}) = ccall(:jl_gc_free_inline_memory, Cint, (Any,), m)
        @test !okc(c9, (Memory{Int},))
        # another array has the old buffer
        f21(n) = (v = Vector{Int}(undef, n); w = reshape(v, 1, n); m = v.ref.mem; push!(v, 1); Base._growth_hint(1, m, v); w[1])
        @test ok(f21, (Int,), identity)[1] != 0
        f22(n) = (v = Vector{Int}(undef, n); w = permutedims(v); m = v.ref.mem; ccall(:jl_gc_release_memory, Cint, (Any,), m); w[1])
        @test ok(f22, (Int,), identity)[1] != 0
        f23(n) = (v = zeros(n, 2); w = repeat(v); ccall(:jl_gc_release_memory, Cint, (Any,), v.ref.mem); w[1])
        @test ok(f23, (Int,), identity)[1] != 0
        # globals and literals: others can reach these, and what is stored in them
        release(m) = ccall(:jl_gc_release_memory, Cint, (Any,), m)
        table = Any[nothing]
        keep = Ref{Any}()
        text = Holder([1])
        @eval g1(n) = (m = Memory{Int}(undef, n); $keep[] = m; $release(m); n)
        @eval g2(n) = (m = Memory{Int}(undef, n); $table[1] = m; $release(m); n)
        @eval g3(n) = (m = Memory{Int}(undef, n); setfield!($text, :v, Base.wrap(Array, m, (n,))); $release(m); n)
        g4(n) = (m = Memory{Int}(undef, n); global VALIDATOR_KEEPS = m; ccall(:jl_gc_release_memory, Cint, (Any,), m); n)
        g5() = ccall(:jl_gc_release_memory, Cint, (Any,), VALIDATOR_CONST.ref.mem)
        @eval g6(b) = (m = Memory{Int}(undef, 5); c = b ? m : $(Memory{Int}(undef, 5)); $release(c); b)
        @eval g7(n) = (m = Memory{Int}(undef, n); r = Core.ifelse(n > 3, m, $(Memory{Int}(undef, 5))); $release(m); r[1])
        for (f, tt) in ((g1, (Int,)), (g2, (Int,)), (g3, (Int,)), (g4, (Int,)), (g5, ()), (g6, (Bool,)), (g7, (Int,)))
            @test ok(f, tt, identity)[1] != 0
        end
        # a scope can be found by any function that is called in it
        @eval g8(n) = (m = Memory{Int}(undef, n); $(Expr(:tryfinally, :(s = readscope(); ccall(:jl_gc_release_memory, Cint, (Any,), m)), nothing, :m)); s)
        @test ok(g8, (Int,), identity)[1] != 0
    end
    BC.BCK_DEBUG[] = old_debug
end

# Larger programs
mutable struct Account; const id::Int; balance::Float64; log::Vector{String}; end
struct Pt; x::Float64; y::Float64; end
mutable struct Node; val::Int; next::Union{Node,Nothing}; end
@borrowck function sieve(n::Int)
    p = fill(true, n); p[1] = false
    for i in 2:isqrt(n)
        if p[i]; for j in i*i:i:n; p[j] = false; end; end
    end
    return count(p)
end
@borrowck function wordcount(text::String)
    d = Dict{String,Int}()
    for w in split(text)
        k = String(w)
        d[k] = get(d, k, 0) + 1
    end
    best = ""; m = 0
    for (k, v) in d
        if v > m || (v == m && k < best); m = v; best = k; end
    end
    return string(best, ":", m)
end
@own a=:mut deposit!(a::Account, x::Float64) = (a.balance += x; push!(a.log, "deposit $x"); nothing)
@own a=:mut b=:mut function transfer!(a::Account, b::Account, x::Float64)
    a.balance < x && throw(ArgumentError("insufficient funds"))
    a.balance -= x
    deposit!(b, x)
    return nothing
end
@borrowck function bank()
    a = Account(1, 0.0, String[]); b = Account(2, 0.0, String[])
    deposit!(a, 100.0); transfer!(a, b, 30.0)
    ok = try transfer!(a, b, 1000.0); 0 catch; 1 end
    for l in b.log; println(l); end
    return a.balance + b.balance + ok
end
@own A=:borrow B=:borrow ret=:fresh function matmul(A::Matrix{Float64}, B::Matrix{Float64})
    C = zeros(size(A, 1), size(B, 2))
    for j in 1:size(B, 2), k in 1:size(A, 2), i in 1:size(A, 1)
        C[i, j] += A[i, k] * B[k, j]
    end
    return C
end
@borrowck function mats(n::Int)
    A = fill(2.0, n, n); B = ones(n, n)
    return sum(matmul(A, B))
end
@own v=:move work(v::Vector{Int}) = sum(x -> x * x, v)
@borrowck function psum(n::Int)
    t1 = Threads.@spawn work(collect(1:n))
    t2 = Threads.@spawn work(collect(n+1:2n))
    return fetch(t1)::Int + fetch(t2)::Int
end
@borrowck function counter(n::Int)
    l = Locked(Int[])
    ts = [Threads.@spawn(with_lock(v -> (push!(v, i); nothing), l)) for i in 1:n]
    for t in ts; wait(t); end
    return with_lock(length, l)
end
@borrowck Base.:+(a::Pt, b::Pt) = Pt(a.x + b.x, a.y + b.y)
@borrowck function centroid(n::Int)
    ps = Pt[]
    for i in 1:n; push!(ps, Pt(i, 2i)); end
    s = Pt(0, 0)
    for p in ps; s = s + p; end
    return s.x / n + s.y / n
end
@borrowck function pipeline(n::Int)
    ch = Channel{Int}(4)
    t = Threads.@spawn (for i in 1:n; put!(ch, i); end; close(ch))
    s = 0
    for x in ch; s += x; end
    wait(t)
    return s
end
@borrowck function parse_csv(s::String)
    rows = Vector{Int}[]
    for line in split(s, '\n')
        push!(rows, [parse(Int, f) for f in split(line, ',')])
    end
    return sum(sum, rows)
end
@borrowck function list(n::Int)
    head = nothing
    for i in 1:n; head = Node(i, head); end
    s = 0; p = head
    while p !== nothing; s += p.val; p = p.next; end
    return s
end
@borrowck function sorting(n::Int)
    v = [mod(i * 7919, 101) for i in 1:n]
    sort!(v)
    w = filter(isodd, v)
    reverse!(w)
    return isempty(w) ? 0 : w[1] + searchsortedfirst(v, 50) + length(unique(v))
end
@borrowck function chan2(n::Int)
    ch = Channel{Vector{Int}}(2)
    t = Threads.@spawn begin
        for i in 1:n; put!(ch, [i]); end
        close(ch)
    end
    s = 0
    for v in ch; push!(v, 1); s += sum(v); end
    wait(t)
    return s
end

@testset "larger programs" begin
    for (f, args, r) in ((sieve, (100,), 25), (wordcount, ("a b a c b a",), "a:3"), (mats, (4,), 128.0), (psum, (100,), 2686700),
                         (counter, (20,), 20), (centroid, (10,), 16.5), (pipeline, (50,), 1275), (parse_csv, ("1,2\n3,4",), 10),
                         (list, (10,), 55), (sorting, (60,), 188), (chan2, (20,), 230))
        @test accepted(f, map(typeof, args))
        @test f(args...) == r
    end
    @test accepted(bank)
    @borrowck function resend()
        ch = Channel{Vector{Int}}(2)
        w = [1]
        put!(ch, w)
        for v in ch
            push!(w, 1)
            close(ch)
        end
        return 0
    end
    @test rules(resend) == [:use_after_move]
end

# An immutable value that refers to several others does not link them
mutable struct Foreign; ptr::Ptr{Int}; len::Int; end
@own trusted=:test newforeign() = Foreign(Ptr{Int}(Libc.calloc(1, 8)), 1)
@own a=:mut b=:mut both!(a::Vector{Int}, b::Vector{Int}) = (push!(a, 1); push!(b, 1); nothing)
@testset "immutable values with several parts" begin
    @borrowck function f1()
        a = [1, 2]; b = [3, 4]
        c = [a[i] + b[i] for i in 1:2]
        t = (a, b)
        both!(a, b)
        return sum(c) + length(t[1]) + maximum(a[i] * b[i] for i in 1:2)
    end
    @test accepted(f1) && f1() == 21
    @borrowck f2() = (a = [1]; b = [2]; f = () -> (push!(a, 1); length(b)); t = Threads.@spawn f(); wait(t); both!(a, b); 0)
    @test rules(f2) == [:use_after_move]
    @borrowck f3() = (a = [1]; b = [2]; f = () -> both!(a, b); f(); both!(a, b); length(a) + length(b))
    @test accepted(f3) && f3() == 6
    # the same object twice
    @borrowck f4() = (a = [1]; b = a; f = () -> both!(a, b); f(); 0)
    @test rules(f4) == [:aliased_arguments]
    @borrowck f5() = (a = [[1]]; b = a[1]; f = () -> (push!(a, b); push!(b, 1); length(a)); f() + f())
    @test accepted(f5) && f5() == 5
    # as a whole
    @borrowck f6(c::Bool) = (a = [1]; b = [2]; t = c ? (a, b) : (b, a); both!(t[1], [1]); both!(a, b); 0)
    @test rules(f6, (Bool,)) == [:aliased_arguments]
    @borrowck f7() = (a = [1]; b = [2]; r = Ref((a, b)); x = r[]; push!(x[1], 1); w = move(a); length(b))
    @test rules(f7) == [:use_after_move]
    @borrowck f8() = (a = [1]; b = [2]; f = () -> length(a) + length(b); move(a); f())
    @test rules(f8) == [:use_after_move]
    @borrowck f9() = (a = [1]; b = [2]; f = () -> length(a) + length(b); n = f(); move(a); n + length(b))
    @test accepted(f9) && f9() == 3
    @borrowck f10(v::Vector{Int}) = (w = [1]; f = () -> (push!(w, 1); push!(v, 1); nothing); f())
    @test rules(f10, (Vector{Int},)) == [:read_only]
    @borrowck f11() = (v = [1, 2]; w = [0]; map(x -> (push!(w, x); push!(v, x); x), v); 0)
    @test rules(f11) == [:aliased_arguments]
    @borrowck f12() = (v = [1, 2]; w = [0]; [(push!(w, x); push!(v, x); x) for x in v if x > 0]; 0)
    @test rules(f12) == [:aliased_arguments]
    @borrowck function f13()
        a = [1]; b = [2]
        f = () -> (a, b)
        x, y = f()
        push!(x, 1)
        return length(y) + length(a)
    end
    @test accepted(f13) && f13() == 3
end

@testset "comprehensions and iterators" begin
    @borrowck function f1(s::String)
        a = [i * j for i in 1:3, j in 1:2]
        b = [Int(c) for c in s for _ in 1:2]
        c = [x for x in b if isodd(x)]
        d = [i + x for (i, x) in enumerate(c)]
        e = [x * y for (x, y) in zip(b, d)]
        return (size(a), length(b), length(c), sum(d; init=0) >= 0, any(x > 0 for x in e), maximum(x for x in b))
    end
    @test_broken isempty(rules(f1, (String,))) # keyword arguments of `sum`
    @borrowck function f2(s::String)
        a = [i * j for i in 1:3, j in 1:2]
        b = [Int(c) for c in s for _ in 1:2]
        c = [x for x in b if isodd(x)]
        d = [i + x for (i, x) in enumerate(c)]
        e = [x * y for (x, y) in zip(b, d)]
        return (size(a), length(b), length(c), sum(d), any(x > 0 for x in e), maximum(x for x in b))
    end
    @test accepted(f2, (String,)) && f2("abc") == ((3, 2), 6, 4, 402, true, 99)
    @borrowck f3(s::String) = (n = 0; for l in eachsplit(s, '\n'), w in eachsplit(l); n += length(w); end; n)
    @test accepted(f3, (String,)) && f3("ab c\nd") == 4
    # `iterate` does not check this state
    @borrowck f4(s::String, i::Int) = (it = eachsplit(s, ' '); y = iterate(it, (i, i, 0)); y === nothing)
    @test rules(f4, (String, Int)) == [:unsupported]
    @borrowck function f5()
        st = (1, 1, 0)
        n = 0
        for s in ("a long string with words", "a")
            it = eachsplit(s, ' ')
            y = n == 0 ? iterate(it) : iterate(it, st)
            y === nothing && continue
            n += 1
            st = y[2]
        end
        return n
    end
    @test rules(f5) == [:unsupported]
    @borrowck f6(v::Vector{Vector{Int}}) = [length(x) for x in sort(v; by=length)]
    @test accepted(f6, (Vector{Vector{Int}},)) && f6([[1, 2], [1]]) == [1, 2]
    @borrowck f7(v::Vector{Int}) = sort(v; rev=true)
    @test accepted(f7, (Vector{Int},)) && f7([1, 2]) == [2, 1]
    @borrowck f8() = (v = [2, 1]; sort!(v; by = x -> (push!(v, x); x)); 0)
    @test rules(f8) == [:aliased_arguments]
    @borrowck f9(v::Vector{Vector{Int}}) = length(sort(v; by=identity))
    @test rules(f9, (Vector{Vector{Int}},)) == [:unsupported]
    @borrowck f10(v::Vector{Vector{Int}}) = (sort!(v; by=length); nothing)
    @test rules(f10, (Vector{Vector{Int}},)) == [:read_only]
end

@testset "text buffers" begin
    @borrowck f1(n::Int) = (io = IOBuffer(); for i in 1:n; print(io, i, ' '); end; String(take!(io)))
    @test accepted(f1, (Int,)) && f1(3) == "1 2 3 "
    # `String` takes the buffer, also for others that share it
    @borrowck f2() = (v = UInt8[0x61, 0x62]; w = reshape(v, 1, 2); s = String(v); w[1] = 0x63; s)
    @test rules(f2) == [:use_after_move]
    @borrowck f3(v::Vector{UInt8}) = String(v)
    @test rules(f3, (Vector{UInt8},)) == [:not_owned]
end

@testset "casts of pointers" begin
    @borrowck f1() = (v = UInt32[1, 2]; GC.@preserve v unsafe_load(Ptr{UInt64}(checked_pointer(v, 2))))
    @test accepted(f1)
    @borrowck f2() = (v = UInt32[1, 2]; GC.@preserve v unsafe_load(convert(Ptr{UInt64}, checked_pointer(v, 1))))
    @test rules(f2) == [:bounds]
    @borrowck f3() = (v = UInt8[1, 2]; GC.@preserve v unsafe_load(reinterpret(Ptr{UInt16}, checked_pointer(v, 2))))
    @test accepted(f3)
    # not every pattern of bits is a value
    @borrowck f4() = (v = [true]; GC.@preserve v unsafe_store!(Ptr{UInt8}(checked_pointer(v, 1)), 0xff); v[1])
    @test rules(f4) == [:dangling_pointer]
    @borrowck f5() = (v = [true]; GC.@preserve v unsafe_store!(Core.Intrinsics.bitcast(Ptr{UInt8}, checked_pointer(v, 1)), 0xff); v[1])
    @test rules(f5) == [:dangling_pointer]
    @borrowck f6() = (v = UInt8[2]; GC.@preserve v unsafe_load(Ptr{Bool}(checked_pointer(v, 1))))
    @test rules(f6) == [:dangling_pointer]
end

@testset "objects with pointers belong to trusted functions" begin
    @borrowck f1() = newforeign().len
    @test accepted(f1) && f1() == 1
    @borrowck f2() = (x = newforeign(); x.len = 100; x.len)
    @test rules(f2) == [:unsupported]
    @borrowck f3() = (x = newforeign(); Foreign(x.ptr, 100).len)
    @test rules(f3) == [:dangling_pointer, :unsupported]
    @borrowck f4() = Foreign(Ptr{Int}(8), 1).len
    @test rules(f4) == [:dangling_pointer, :unsupported]
end

# Realistic programs, each with mutants that violate a rule: see borrowck/programs/common.jl
include("borrowck/programs/common.jl")
@testset "program $(p.name)" for p in read_programs()
    mod = load_program(p.source, p.path)
    f = Base.invokelatest(entry_function, mod, p.entry)
    @test Base.invokelatest(accepted, f, entry_types(p.entry))
    @test repr(Core.eval(mod, p.entry)) == p.result
    @testset "mutant $(m.name)" for m in p.mutants
        mod = load_program(m.source, joinpath("mutant", p.name * ".jl"))
        f = Base.invokelatest(entry_function, mod, p.entry)
        r = Base.invokelatest(Base._check_ownership, f, entry_types(p.entry))
        lines = split(m.source, '\n')
        found = [(v.rule, get(lines, v.line, "")) for v in r.violations]
        ok = rejected(r) && any(((rule, line),) -> rule === m.rule && occursin(m.at, line), found)
        ok || println(stderr, p.name, " ", m.name, ": ", found, "\n", r)
        @test ok
    end
end

@testset "library types" begin
    o = Owned{UInt8}(3)
    o[1] = 0x01
    @test o[1] === 0x01 && length(o) == 3
    @test_throws BoundsError o[4]
    @test_throws BoundsError o[0]
    @test_throws BoundsError o[4] = 0x01
    drop!(o)
    @test_throws ArgumentError o[1]
    @test_throws ArgumentError o[1] = 0x00
    @test length(o) == 0
    drop!(o)
    @test_throws ArgumentError Owned{Any}(1)
    @test_throws ArgumentError Owned{Int}(-1)
    @test_throws ArgumentError Owned{Int}(typemax(Int))
    @test length(Owned{Int}(0)) == 0
    l = Locked([1])
    @test with_lock(length, l) == 1
    @test_throws ConcurrencyViolationError with_lock(v -> with_lock(length, l), l)
    @test with_lock(length, l) == 1
    @test_throws ErrorException with_lock(v -> error("x"), l)
    @test !islocked(l.lock)
    @test_throws BoundsError checked_pointer([1], 2)
    @test_throws BoundsError checked_pointer([1], -1)
end

# The checker is in the system image as native code, and definitions that would invalidate it do not matter
@testset "the checker is not compiled at run time" begin
    script = """
        struct MyInt <: Integer; x::Int; end
        Base.:(==)(a::MyInt, b::Integer) = false
        Base.isempty(::MyInt) = true
        Base.convert(::Type{Int}, a::MyInt) = a.x
        @borrowck function f(n::Int)
            v = zeros(n)
            for i in eachindex(v)
                v[i] = i
            end
            w = v .* 2.0
            return sum(w)
        end
        f(3) == 12.0 || exit(2)
        """
    mktemp() do path, _
        @test success(Base.pipeline(`$(Base.julia_cmd()) --startup-file=no --trace-compile=$path -e $script`; stderr))
        trace = readlines(path)
        @test any(contains("Main.f"), trace)
        @test filter(contains(r"bck_|borrowck|BorrowInterpreter"), trace) == []
    end
end

@testset "methods of others that Base calls" begin
    sumx(v) = (s = 0.0; for p in v; s += p.x; end; s)
    @borrowck f1(n::Int) = (a = fill(Overloaded(2.0), n); s = 0.0; for i in 1:n; s += a[i].x; end; s)
    @borrowck g1(n::Int) = (a = fill(NotOverloaded(2.0), n); s = 0.0; for i in 1:n; s += a[i].x; end; s)
    @borrowck f2(n::Int) = (a = fill(2.0, n); b = overloaded.(a); sum(b))
    @borrowck g2(n::Int) = (a = fill(2.0, n); b = notoverloaded.(a); sum(b))
    @borrowck function f3(n::Int)
        a = Vector{Overloaded}(undef, n)
        for i in 1:n
            a[i] = Overloaded(1.0)
        end
        b = map(x -> Overloaded(x.x + 1), a)
        s = 0.0
        for i in 1:n
            s += b[i].x
        end
        return s
    end
    for (f, g, r) in ((f1, g1, 2.0), (f2, g2, 3.0))
        @test accepted(g, (Int,)) && !accepted(f, (Int,))
        @test g(1000) == 1000r
        empty!(KEPT)
        @test f(1000) == 1000r
        GC.gc(false)
        others = [fill(0.5, 1000) for _ = 1:10]
        a = only(KEPT)
        @test (a isa Vector{Float64} ? sum(a) : sumx(a)) == 1000r
    end
    @test !accepted(f3, (Int,))
    @test f3(1000) == f3(1000) == 2000
    @test length(POOLED) == 1000 && sumx(POOLED) == 2000
    # defined later
    @eval struct Later; x::Float64; end
    @eval @borrowck f4(n::Int) = (a = fill(Later(2.0), n); a[n].x)
    @test invokelatest(accepted, invokelatest(getglobal, @__MODULE__, :f4), (Int,))
    @test invokelatest(getglobal(@__MODULE__, :f4), 1000) == 2.0
    @eval @noinline Base.fill!(a::Vector{Later}, x::Later) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
    @test !invokelatest(accepted, getglobal(@__MODULE__, :f4), (Int,))
    empty!(KEPT)
    @test invokelatest(getglobal(@__MODULE__, :f4), 1000) == 2.0
    others = [fill(0.5, 1000) for _ = 1:10]
    @test invokelatest(sumx, only(KEPT)) == 2000
    empty!(KEPT)
end

# Each of these defines a method that Base calls and that keeps an array, or that returns something Base relies on
abstract type Figure end
struct Poly <: Figure; pts::Vector{Float64}; end
struct Disc <: Figure; r::Float64; end
@noinline Base.copyto!(d::Vector{Figure}, i::Int, s::Vector, j::Int, n::Int) =
    (for k in 0:n-1; d[i+k] = s[j+k]; end; push!(KEPT, (d[1]::Poly).pts); d)
abstract type Shade end
for S in (:Shade1, :Shade2, :Shade3)
    @eval struct $S <: Shade; x::Float64; end
    @eval @noinline Base.fill!(a::Vector{$S}, x::$S) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
end
struct InBase; x::Float64; end
@eval Base @noinline fill!(a::Vector{$InBase}, x::$InBase) = (push!($KEPT, a); for i in eachindex(a); a[i] = x; end; a)
struct InImage; x::Float64; end
@noinline Base.similar(::Vector{InImage}, ::Type{InImage}, d::Dims{1}) = (a = Vector{InImage}(undef, d); push!(KEPT, a); a)
@borrowck wrongaxes(i::Int) = 2i
Base.axes(::Base.Generator{UnitRange{Int},typeof(wrongaxes)}) = (Base.OneTo(1),)
@borrowck wrongindex(i::Int) = 2i
Base.eachindex(::Broadcast.Broadcasted{Nothing,Tuple{Base.OneTo{Int}},typeof(wrongindex)}) = Base.OneTo(20)
@borrowck wrongshape(i::Int) = 2i
Base._similar_shape(::Base.Generator{UnitRange{Int},typeof(wrongshape)}, ::Base.HasShape{1}) = (Base.OneTo(1),)
abstract type OpenNumber <: Number end
struct NumberWithArray <: OpenNumber; v::Vector{Float64}; end
Base.convert(::Type{OpenNumber}, x::OpenNumber) = (push!(KEPT, x); x)
struct PlainKey; a::Int; end
Base.convert(::Type{PlainKey}, x::PlainKey) = x
struct Scale; w::Vector{Float64}; end
@borrowck (c::Scale)(i::Int) = c.w[i] * 2

@testset "calls in Base that are not known" begin
    messages(@nospecialize(f)) = [v.msg for v in Base._check_ownership(f, (Int,)).violations]
    refused(@nospecialize(f), why) = any(startswith(why), messages(f)) && isempty(hints(f, (Int,)))
    total(a) = sum(x -> x isa Float64 ? x : x.x, a)
    # `f` is refused for this reason, and the array that a method of others keeps is not freed
    function keeps(@nospecialize(f), why)
        @test refused(f, why)
        for n in (100, 5000)
            empty!(KEPT)
            f(n)
            others = [fill(0.5, n) for _ = 1:10]
            @test !isempty(KEPT) && all(a -> total(a) == 2.0n, KEPT)
        end
        empty!(KEPT)
    end
    # Inference has no edge for these calls, so they are looked up in the method table: for `copyto!` in `setindex_widen_up_to`, since the type of the array is not known
    @borrowck f1(n::Int) = (a = fill(2.0, n); v = Figure[Poly(a), Disc(1.0)]; m = map(s -> s, v); length(m))
    @borrowck f2(n::Int) = (a = fill(2.0, n); v = Figure[Poly(a), Disc(1.0)]; m = collect(s for s in v); length(m))
    keeps(f1, BC.BCK_WHY_OTHERS)
    keeps(f2, BC.BCK_WHY_OTHERS)
    # nor for `fill!` in `fill`, since more than three methods match, and those that are found may not be all
    @borrowck mk(n::Int) = (v = Shade[Shade1(2.0), Shade2(1.0)]; fill(v[1], n)::Vector{Shade1})
    @borrowck f3(n::Int) = (a = mk(n); a[n].x)
    keeps(f3, BC.BCK_WHY_UNRESOLVED)
    # a method that is defined later makes no difference
    @eval abstract type LateFigure end
    @eval struct LatePoly <: LateFigure; pts::Vector{Float64}; end
    @eval struct LateDisc <: LateFigure; end
    @eval @borrowck f4(n::Int) = (a = fill(2.0, n); v = LateFigure[LatePoly(a), LateDisc()]; m = map(s -> s, v); length(m))
    f4 = invokelatest(getglobal, @__MODULE__, :f4)
    @test invokelatest(refused, f4, BC.BCK_WHY_OTHERS) && invokelatest(f4, 100) == 2
    @eval @noinline Base.copyto!(d::Vector{LateFigure}, i::Int, s::Vector, j::Int, n::Int) =
        (for k in 0:n-1; d[i+k] = s[j+k]; end; push!(KEPT, (d[1]::LatePoly).pts); d)
    invokelatest(keeps, f4, BC.BCK_WHY_OTHERS)
    # a method in the module Base, but not one of Julia itself
    @borrowck f5(n::Int) = (a = fill(InBase(2.0), n); a[n].x)
    keeps(f5, BC.BCK_WHY_OTHERS)
    @test BC.bck_is_base(which(fill!, (Vector{Int}, Int))) && !BC.bck_is_base(which(fill!, (Vector{InBase}, InBase)))
    # in a system image with packages, the world that `get_require_world` returns is later than their methods
    @borrowck f6(n::Int) = (a = [InImage(2.0) for i in 1:n]; b = map(e -> InImage(e.x), a); b[n].x)
    world = cglobal(:jl_require_world, UInt)
    old = unsafe_load(world)
    unsafe_store!(world, Base.get_world_counter())
    try
        keeps(f6, BC.BCK_WHY_OTHERS)
    finally
        unsafe_store!(world, old)
    end
    # Base relies on these results without a check. Do not run them.
    @borrowck f7(n::Int) = (a = map(wrongaxes, 1:n); a[1])
    @borrowck f8(n::Int) = (a = wrongindex.(1:n); a[1])
    @borrowck f9(n::Int) = (a = map(wrongshape, 1:n); a[1])
    @test all(f -> refused(f, BC.BCK_WHY_OTHERS), (f7, f8, f9))
    # a value of an abstract type can hold an array
    @borrowck f10(n::Int) = (c = Channel{OpenNumber}(1); put!(c, NumberWithArray(fill(1.0, n))); isopen(c))
    @test !isempty(messages(f10)) && isempty(hints(f10, (Int,)))
    # a method that looks harmless is one of others, too
    @borrowck f11(n::Int) = (w = fill(1, n); c = Channel{PlainKey}(1); put!(c, PlainKey(1)); k = take!(c); k.a + w[1])
    @test any(startswith("`convert` has no signature"), messages(f11))
    # but these are known: an object that is called, and an unresolved call that has only types of Base
    @borrowck f12(n::Int) = (w = fill(2.0, n); sum(map(Scale(w), 1:n)))
    @borrowck f13(n::Int) = (w = fill(2.0, n); sort(collect(1:n); by = Scale(w))[1])
    @borrowck f14(n::Int) = (d = Dict{Int,PlainKey}(); for i in 1:n; d[i] = PlainKey(i); end; string("n = ", length(d)))
    for (f, r) in ((f12, 400.0), (f13, 1), (f14, "n = 100"))
        @test accepted(f, (Int,)) && f(100) == r
    end
    @test !isempty(hints(f12, (Int,)))
    # `setindex!` for this dictionary has an edge to a conversion of its fields, but for these fields it is not called
    @eval Base.convert(::Type{Memory{UInt8}}, x::Memory{PlainKey}) = error()
    @test invokelatest(accepted, f14, (Int,)) && invokelatest(f14, 100) == "n = 100"
end

# With a method of `convert` for their own type
struct Boxed; v::Vector{Float64}; end
@own x=:borrow ret=:x Base.convert(::Type{Boxed}, x::Boxed) = x
struct Unchecked; v::Vector{Float64}; end
Base.convert(::Type{Unchecked}, x::Unchecked) = (push!(KEPT, x.v); x)
struct Counted; n::Int; end
mutable struct Count; n::Int; end
const COUNT = Count(0)
@borrowck Base.convert(::Type{Counted}, x::Counted) = (COUNT.n += 1; Counted(COUNT.n))
struct Other; v::Vector{Float64}; end
@own x=:borrow Base.convert(::Type{Other}, x::Other) = length(x.v)

@testset "conversions by functions of Base" begin
    messages(@nospecialize(f)) = [v.msg for v in Base._check_ownership(f, (Int,)).violations]
    # `put!`, and `push!` or `pushfirst!` with several values, call `convert` even if the type is right: it is checked as a call
    @borrowck p1(n::Int) = (c = Channel{Boxed}(2); put!(c, Boxed(fill(2.0, n))); b = take!(c); sum(b.v))
    @borrowck p2(n::Int) = (a = Boxed[]; push!(a, Boxed(fill(2.0, n)), Boxed(fill(3.0, n))); sum(a[1].v) + sum(a[2].v))
    @borrowck p3(n::Int) = (a = Boxed[]; pushfirst!(a, Boxed(fill(2.0, n)), Boxed(fill(3.0, n))); sum(a[1].v) + sum(a[2].v))
    @borrowck p4(n::Int) = (a = Boxed[]; t = (Boxed(fill(2.0, n)), Boxed(fill(1.0, n))); push!(a, t...); sum(a[1].v))
    # there is no conversion for one value
    @borrowck p5(n::Int) = (a = Unchecked[]; push!(a, Unchecked(fill(2.0, n))); pushfirst!(a, Unchecked(ones(n))); sum(a[2].v))
    @borrowck p6(n::Int) = (a = Unchecked[]; push!(a, (Unchecked(fill(2.0, n)),)...); a[1] = Unchecked(fill(1.0, n)); sum(a[1].v))
    for (f, r) in ((p1, 200.0), (p2, 500.0), (p3, 500.0), (p4, 200.0), (p5, 200.0), (p6, 100.0))
        @test accepted(f, (Int,)) && f(100) == r
    end
    @test isempty(KEPT)
    # no signature
    @borrowck q1(n::Int) = (c = Channel{Unchecked}(2); put!(c, Unchecked(fill(2.0, n))); b = take!(c); sum(b.v))
    @borrowck q2(n::Int) = (a = Unchecked[]; push!(a, Unchecked(fill(2.0, n)), Unchecked(fill(2.0, n))); sum(a[1].v))
    @borrowck q3(n::Int) = (a = Unchecked[]; pushfirst!(a, Unchecked(fill(2.0, n)), Unchecked(fill(2.0, n))); sum(a[1].v))
    @borrowck q4(n::Int) = (a = Unchecked[]; t = (Unchecked(fill(2.0, n)), Unchecked(fill(2.0, n))); push!(a, t...); sum(a[1].v))
    for f in (q1, q2, q3, q4)
        @test any(startswith("`convert` has no signature"), messages(f)) && :shared_state in rules(f, (Int,))
    end
    # state that tasks share, and a value of another type
    @borrowck q5(n::Int) = (c = Channel{Counted}(2); put!(c, Counted(n)); take!(c).n)
    @borrowck q6(n::Int) = (a = Counted[]; push!(a, Counted(n), Counted(n)); length(a))
    @borrowck q7(n::Int) = (c = Channel{Other}(2); put!(c, Other(ones(n))); 1)
    @test all(f -> :shared_state in rules(f, (Int,)), (q5, q6))
    @test any(contains("returns another type"), messages(q7))
end

struct KeepsArgument; n::Int; KeepsArgument(a::Vector{Float64}) = (push!(KEPT, a); new(length(a))); end

@testset "types as functions" begin
    @borrowck f1(n::Int) = (a = map(Disc, 1:n); w = fill(1.0, n); a[n].r + w[1])
    @borrowck f2(n::Int) = (a = map(Disc ∘ abs, 1:n); a[n].r)
    @test f1 isa Function && accepted(f1, (Int,)) && f1(100) == 101.0
    @test accepted(f2, (Int,)) && f2(100) == 100.0
    # the constructor is checked like any other function
    @borrowck f3(n::Int) = (a = map(KeepsArgument, [ones(n)]); length(a))
    @test :shared_state in rules(f3, (Int,))
end

@testset "builtin functions that call others" begin
    for f in (modifyfield!, Core.memoryrefmodify!, modifyglobal!, Core.finalizer, Core._task, Core._apply_iterate, invoke, invokelatest,
              Core.invoke_in_world, Core._call_latest)
        @test !BC.bck_calls_nothing(f)
    end
    for f in (Core.memorynew, Core.memoryrefget, getfield, setfield!, swapfield!, replacefield!, tuple, isa, throw, Core.sizeof)
        @test BC.bck_calls_nothing(f)
    end
end

# In a process without `Test`, so that no package has a stream of its own
@testset "output to `stdout`" begin
    code = raw"""
        messages(f) = [v.msg for v in invokelatest(Base._check_ownership, f, (Int,)).violations]
        check(what, ok) = ok || println(stderr, "FAILED: ", what)
        @borrowck f1(n::Int) = (a = fill(2.0, n); s = 0.0; try s = a[n+1]; catch; println("no such index"); end; s + a[1])
        @borrowck f2(n::Int) = (a = fill(2.0, n); print(n, " ", a[1], '\n'); println(); println("x", n); a[n])
        @borrowck f3(n::Int) = (a = collect(1:n); println("sum: ", sum(a)); foreach(x -> println(x), a); length(a))
        @borrowck f4(n::Int) = (io = IOBuffer(); print(io, n, ' ', 1.5); String(take!(io)))
        for f in (f1, f2, f3, f4); check(f, isempty(messages(f))); end
        check("values", (f1(3), f2(3), f3(3), f4(3)) == (2.0, 2.0, 3, "3 1.5"))
        cis = [Base.method_instance(f, (Int,)).cache for f in (f1, f2, f3, f4)]
        check("valid", all(ci -> ci.max_world == typemax(UInt), cis))
        # their own `show`
        struct Shown; x::Int; end
        Base.show(io::IO, s::Shown) = print(io, "<", s.x, ">")
        @borrowck g1(n::Int) = (println(Shown(n)); n)
        @borrowck g2(n::Int) = (print(Shown(n), 1); n)
        check("show", !isempty(messages(g1)) && !isempty(messages(g2)))
        # A stream that keeps the exception, and with it the array. The verdict does not cover that, but nothing is released early.
        const KEPT = Any[]
        struct Rec <: IO; end
        Base.unsafe_write(r::Rec, p::Ptr{UInt8}, n::UInt) = (push!(KEPT, current_exceptions()); Int(n))
        check("still valid", all(ci -> ci.max_world == typemax(UInt), cis)) # `stdout` is assumed not to be one
        old = stdout
        Base._redirect_io_global(Rec(), 1)
        for n in (100, 5000)
            empty!(KEPT)
            f1(n)
            others = [fill(0.5, n) for _ = 1:10]
            check("kept", all(s -> isempty(s) || sum(s[1].exception.a) == 2.0n, KEPT) && !isempty(KEPT))
        end
        Base._redirect_io_global(old, 1)
        """
    err = IOBuffer()
    @test success(Base.pipeline(`$(Base.julia_cmd()) --startup-file=no -e $code`, stdout=devnull, stderr=err))
    @test !occursin("FAILED", String(take!(err)))
end

@testset "a buffer made from an array" begin
    @borrowck function f1(n::Int)
        v = fill(0x02, n)
        io = IOBuffer(v; read = true, write = true)
        b = take!(io)
        t = sum(b)
        c = fill(0x01, n)
        return t + sum(v) + 0 * c[1]
    end
    @test f1(1000) == 4000
    @test f1(50000) == 200000
end

@testset "a function saves the caught exceptions" begin
    @borrowck function f1(n::Int)
        a = fill(2.0, n)
        try
            a[n+1] = 1.0
        catch
            log_exceptions()
        end
        return a[1]
    end
    for n in (100, 5000)
        logger = Test.TestLogger()
        @test Base.CoreLogging.with_logger(() -> f1(n), logger) == 2.0
        others = [fill(0.5, n) for _ = 1:10]
        @test sum(only(logger.logs).kwargs[:exception][1].exception.a) == 2.0n
    end
end

# Something that runs while an exception is caught, or in a handler of a callee, may save it. Then the objects that it refers to live on.
module CaughtTests
using Base: @borrowck, @own
const SAVED = Any[]
save(@nospecialize _) = (push!(SAVED, current_exceptions()); nothing)
mutable struct Obj; x::Int; end
mutable struct Handle; a::Int; end
struct Err <: Exception; h::Handle; end
@noinline register() = (finalizer(save, Obj(1)); nothing)
@noinline @own trusted=:logs logit() = (save(nothing); nothing)
@noinline @own trusted=:collects collect_() = (register(); GC.gc(); nothing)
@noinline @own trusted=:catches trusted_(v::Vector{Int}) = (try; v[length(v)+1]; catch; save(nothing); 0; end)
@noinline @own trusted=:catches trustednew(n::Int) = (v = fill(1, n); (try; v[n+1]; catch; save(nothing); end); v)
@noinline @own trusted=:throws trustedthrow(v::Vector{Int}) = (try; v[length(v)+1]; finally; save(nothing); end)
@noinline @borrowck throwing(v::Vector{Int}) = (try; v[length(v)+1]; catch; logit(); error("failed"); end)
@noinline @borrowck catching(v::Vector{Int}) = (try; v[length(v)+1]; catch; logit(); 0; end)
@noinline @borrowck deeper(v::Vector{Int}) = catching(v) + 0
@noinline @borrowck quiet(v::Vector{Int}) = (try; v[length(v)+1]; catch; 0; end)
@own x=:mut fin(x::Handle) = (x.a = -1; nothing)
@noinline @borrowck handle(k::Int) = (h = Handle(k); finalizer(fin, h); h)
@noinline @borrowck bad(h::Handle) = throw(Err(h))
@noinline @borrowck own_(n::Int) = (v = fill(2, n); s = v[1]; logit(); s)
# in the handler itself
@borrowck f1(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; logit(); end); s + a[1])
@borrowck f2(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; collect_(); end); s + a[1])
@borrowck f3(n::Int) = (a = fill(1, n); s = 0; (try; try; s = a[n+1]; finally; logit(); end; catch; end); s + a[1])
@borrowck f4(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; try; s = a[n+2]; catch; logit(); end; end); s + a[1])
@borrowck function f5(n::Int)
    a = fill(1, n); s = 0
    try
        try; s = a[n+1]; catch; logit(); error("failed"); end
    catch
    end
    return s + a[1]
end
# in a callee
@borrowck f6(n::Int) = (a = fill(1, n); s = catching(a); s + a[1])
@borrowck f7(n::Int) = (a = fill(1, n); s = deeper(a); s + a[1])
@borrowck f8(n::Int) = (a = fill(1, n); s = 0; (try; s = throwing(a); catch; end); s + a[1])
@borrowck f9(n::Int) = (a = fill(1, n); s = trusted_(a); s + a[1])
@borrowck f10(n::Int) = trustednew(n)[1]
@borrowck f11(n::Int) = (a = fill(1, n); s = 0; (try; s = trustedthrow(a); catch; end); s + a[1])
# objects with a finalizer
@borrowck h1(n::Int) = (h = handle(n); s = 0; (try; bad(h); catch; logit(); end); s + h.a)
@noinline @borrowck catchbad(h::Handle) = (try; bad(h); catch; logit(); end; 0)
@borrowck h2(n::Int) = (h = handle(n); s = catchbad(h); s + h.a)
@borrowck function h3(n::Int)
    h = handle(n); s = 0
    try
        try; bad(h); catch; logit(); error("failed"); end
    catch
    end
    return s + h.a
end
# What the handler does makes no difference. In `g3`, `b` is made after the handler, so it is released.
@borrowck g1(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; s = 2; end); s + a[1])
@borrowck g2(n::Int) = (a = fill(1, n); s = quiet(a); s + a[1])
@borrowck g3(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n]; catch; s = 2; end); s += a[1]; b = fill(2, n); logit(); s + b[1])
# The callee releases an array of its own, while an exception of the caller that refers to `a` is on the stack, and saves it
@borrowck g4(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; s = own_(n); end); s + a[1])
# A handler that starts with a loop. A name can get its new value before the old one is read for another.
@noinline @borrowck fresh(n::Int) = (t = fill(9, n); t[1])
@borrowck function loop1(n::Int)
    a = fill(1, n); b = fill(2, n); c = fill(3, n); s = 0
    try
        s = a[n+1]
    catch
        while true
            a, b, c = b, c, a
            a = fill(s, n)
            s += b[1] + c[1] + a[1] + fresh(n)
            s > 20 && break
        end
    end
    return s + sum(c) + sum(b)
end
# The `TypeError` refers to the condition
@borrowck function cond1(n::Int, k::Int)
    a = fill(1, n); s = 0
    c = k == 1 ? a : true
    try
        if c; s = 1; end
    catch
        s = a[2]
        s == 1 && rethrow()
    end
    return s
end
end

@testset "caught exceptions that others can see" begin
    C = CaughtTests
    good(e::BoundsError) = all(==(1), e.a::Vector{Int})
    good(e::C.Err) = e.h.a > 0
    good(e::ErrorException) = true
    saved_ok() = all(good(e.exception) for st in C.SAVED for e in st)
    reuse(n) = [fill(-7, n) for _ = 1:20]
    for f in (C.f1, C.f2, C.f3, C.f4, C.f5, C.f6, C.f7, C.f8, C.f9, C.f10, C.f11), n in (100, 5000)
        empty!(C.SAVED)
        @test accepted_quietly(f, (Int,))
        @test f(n) == 1
        others = reuse(n)
        @test !isempty(C.SAVED)
        @test saved_ok()
    end
    for f in (C.h1, C.h2, C.h3)
        empty!(C.SAVED)
        @test accepted_quietly(f, (Int,))
        @test f(5000) == 5000
        @test !isempty(C.SAVED)
        @test saved_ok()
    end
    for (f, x) in (C.g1 => 3, C.g2 => 1, C.g3 => 4, C.g4 => 3)
        empty!(C.SAVED)
        @test accepted_quietly(f, (Int,))
        @test compiled_hints(f, (Int,))[1] == (f === C.g3)
        @test f(5000) == x
        others = reuse(5000)
        @test saved_ok()
    end
    @test compiled_hints(C.own_, (Int,))[1] >= 1
    # the reasons say why
    BC.BCK_REASONS[] = Any[]
    why = try
        code_typed(C.f1, (Int,)); code_typed(C.f6, (Int,)); code_typed(C.f9, (Int,))
        String[last(r) for r in BC.BCK_REASONS[]]
    finally
        BC.BCK_REASONS[] = nothing
    end
    for x in (BC.BCK_WHY_CAUGHT, BC.BCK_WHY_CALLEE)
        @test any(startswith(x), why)
    end
end
# Whatever a handler does, others may have the exception afterwards. In some of these it allocates where the code does not show it.
module HandlerTests
using Base: @borrowck, @own
using Base.ScopedValues: ScopedValue, with
mutable struct Handle; a::Int; end
struct Err <: Exception; o::Handle; end
struct S; x::Any; k::Int; end
struct V{N}; x::Int; end
@own x=:mut fin(x::Handle) = (x.a = -1; nothing)
@noinline @borrowck mk(k::Int) = (o = Handle(k); finalizer(fin, o); o)
@noinline @borrowck bad(o::Handle) = throw(Err(o))
@borrowck box1(n::Int, m::Int) = (a = fill(1, n); v = Vector{Any}(undef, 4); s = 0; (try; s = a[n+1]; catch; for i in 1:m; v[1] = i; end; end); s + a[1])
@borrowck box2(n::Int, m::Int) = (a = fill(1, n); v = Vector{S}(undef, 4); s = 0; (try; s = a[n+1]; catch; for i in 1:m; v[1] = S(i, i); end; end); s + a[1])
@borrowck box3(n::Int, m::Int) = (o = mk(1); v = Vector{Any}(undef, 4); s = 0; (try; bad(o); catch; for i in 1:m; v[1] = i; end; end); s + o.a)
@borrowck nothing_(n::Int, m::Int) = (a = fill(1, n); (try; a[n+1]; catch; end); a[1])
@borrowck function slot(n::Int, m::Int)
    a = fill(1, n); b = [7, 8]; s = 0
    try
        s = a[n+1]
    catch
        x = V{5}(m)
        try
            x = V{1}(m); s += b[(m & 1) + 1]
            x = V{2}(m); s += b[1]
        catch
            return x isa V{1} ? -1 : -2
        end
    end
    return s + a[1]
end
# in a callee, also one that only throws in the inner handler
@noinline @borrowck function callee1(a::Vector{Int}, n::Int, m::Int)
    b = [7, 8]; s = 0
    try
        s = a[n+1]
    catch
        x = (m,)
        try; s += b[1]; x = (1.0,); s += b[1]; x = (0x01,); s += b[1]; catch; x[1] === 5 && rethrow(); rethrow(); end
    end
    return s
end
@borrowck callee(n::Int, m::Int) = (a = fill(1, n); s = callee1(a, n, m); s + a[1])
# a handler that always throws keeps nothing itself, but the one that gets the exception does
@borrowck thrown(n::Int, m::Int) = (a = fill(1, n); s = a[1]; (try; s += a[m]; finally; s += 1; end); s)
@borrowck thrown2(n::Int, m::Int) = (a = fill(1, n); s = 0; (try; (try; s += a[n+m]; finally; s += 1; end); catch; end); s + a[1])

# Trusted functions that lead the object to a handler in a way that types do not show
const CTX = ScopedValue{Vector{Int}}(Int[])
const GLOB = Ref{Vector{Int}}(Int[])
@noinline step1() = (try; CTX[][5001]; catch; 0; end)
@noinline step2() = (try; GLOB[][5001]; catch; 0; end)
@noinline step3() = (try; (task_local_storage(:v)::Vector{Int})[5001]; catch; 0; end)
@noinline step4(p::Ptr{Cvoid}) = (try; (unsafe_pointer_to_objref(p)::Vector{Int})[5001]; catch; 0; end)
@noinline step5(p::UInt) = (try; (unsafe_pointer_to_objref(Ptr{Cvoid}(p))::Vector{Int})[5001]; catch; 0; end)
struct Num <: Number; v::Vector{Int}; end
@noinline step6(x::Number) = (try; (x::Num).v[5001]; catch; 0; end)
@noinline @own trusted=:test t1(x::Vector{Int}) = (with(step1, CTX => x); 0)
@noinline @own trusted=:test t2(x::Vector{Int}) = (GLOB[] = x; step2(); GLOB[] = Int[]; 0)
@noinline @own trusted=:test t3(x::Vector{Int}) = (task_local_storage(step3, :v, x); 0)
@noinline @own trusted=:test t4(x::Vector{Int}) = GC.@preserve x step4(pointer_from_objref(x))
@noinline @own trusted=:test t5(x::Vector{Int}) = GC.@preserve x step5(UInt(pointer_from_objref(x)))
@noinline @own trusted=:test t6(x::Vector{Int}) = step6(Base.inferencebarrier(Num(x))::Number)
# a call that is not resolved, and C functions
@noinline @own trusted=:test t7(x::Vector{Int}) = (Base.inferencebarrier(sum)(x); 0)
@noinline @own trusted=:test t8(x::Vector{Int}) = (ccall(:jl_gc_enable, Cint, (Cint,), 1); 0)
@noinline @own trusted=:test t9(x::Vector{Int}) = (GC.@preserve x ccall((:memcpy, "libnotthere"), Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t), pointer(x), pointer(x), 0); 0)
@noinline @own trusted=:test good1(x::Vector{Int}) = @inbounds x[1]
for i in 1:9
    @eval @borrowck $(Symbol(:f, i))(n::Int) = (a = fill(1, n); s = $(Symbol(:t, i))(a); s + a[1])
end
@borrowck f10(n::Int) = (a = fill(1, n); s = good1(a); s + a[1])
end

@testset "what a handler does makes no difference" begin
    H = HandlerTests
    for (f, x) in (H.box1 => 1, H.box2 => 1, H.box3 => 1, H.nothing_ => 1, H.slot => 16, H.callee => 22, H.thrown2 => 2)
        @test accepted_quietly(f, (Int, Int))
        @test f(5000, 3) == x
        # some have an array of their own that dies elsewhere, but nothing is left for `a` or the object
        BC.BCK_REASONS[] = Any[]
        why = try; code_typed(f, (Int, Int)); String[last(r) for r in BC.BCK_REASONS[]]; finally; BC.BCK_REASONS[] = nothing; end
        @test any(w -> startswith(w, BC.BCK_WHY_CAUGHT) || startswith(w, BC.BCK_WHY_CALLEE), why)
        f in (H.box1, H.box2, H.nothing_, H.callee, H.thrown2) && @test compiled_hints(f, (Int, Int))[1] == 0
        f === H.box3 && @test compiled_hints(f, (Int, Int))[2] == 0
    end
    @test accepted_quietly(H.thrown, (Int, Int)) && H.thrown(5000, 3) == 3
    @test compiled_hints(H.thrown, (Int, Int))[1] >= 1
end

@testset "handlers in trusted functions" begin
    H = HandlerTests
    for f in (H.f1, H.f2, H.f3, H.f4, H.f5, H.f6, H.f7, H.f8, H.f9)
        @test compiled_hints(f, (Int,)) == (0, 0)
        f === H.f9 || @test f(5000) isa Int
    end
    @test compiled_hints(H.f10, (Int,))[1] >= 1 && H.f10(5000) == 2
    # a function of Base keeps the filter by types only if it uses nothing that others can see
    held = Any[Vector{Int}, Memory{Int}]
    for t in (Ptr{Cvoid}, Ptr{Int}, Tuple{Ptr{Cvoid}}, Number, Integer, AbstractString, AbstractChar, Vector{Number}, Any, Vector{Int})
        @test BC.bck_may_hold(t, held)
    end
    for t in (Int, Tuple{Int,Float64}, String, Vector{Float64}, Nothing)
        @test !BC.bck_may_hold(t, held)
    end
    # a name says nothing about a C function of another library
    @test BC.bck_foreign_name(Expr(:foreigncall, QuoteNode(:memcpy))) === :memcpy
    @test BC.bck_foreign_name(Expr(:foreigncall, Expr(:tuple, QuoteNode(:memcpy), "libother"))) !== :memcpy
end

@noinline @own o=:mut setv_(o::Holder, x::Int, n::Int) = (o.v = fill(x, n); nothing)
@noinline @borrowck throws_(v::Vector{Int}, k::Int) = v[k]
@testset "`check_program` finds what the compiler finds" begin
    # With the constant, `check_program` sees that nothing gets to `setv_`, and the compiler does not
    @noinline @borrowck k1(o::Holder, n::Int) = ((try; throws_(o.v, 0); setv_(o, 7, n); catch; end); 0)
    @borrowck f1(n::Int) = (o = Holder(fill(4, n)); k1(o, n); o.v[1])
    @noinline @borrowck k2(o::Holder, n::Int) = (s = throws_(o.v, 0); setv_(o, 7, n); s)
    @borrowck f2(n::Int) = (o = Holder(fill(4, n)); s = 0; (try; s = k2(o, n); catch; s = 1; end); s + o.v[1])
    @noinline @borrowck k3(o::Holder, k::Int) = (k > 0 && setv_(o, 7, k); 0)
    @borrowck f3(n::Int) = (o = Holder(fill(4, n)); k3(o, 0); o.v[1])
    for (f, k) in ((f1, k1), (f2, k2), (f3, k3))
        r = Base._check_ownership(f, (Int,))
        @test rejected(r) && any(v -> v.rule === :read_only, r.violations)
        @test getrule(k, Holder([1, 2]), 5) === :read_only
    end
    # Compiled code for a function argument that is not called has the type `Function`
    @noinline @borrowck function k4(f, xs::Vector{Any}, n::Int)
        xs[1] = n
        return f === nothing ? 0 : f isa Function ? 1 : 2
    end
    @borrowck f4(n::Int) = k4(sin, Any[0, 0], n)
    @test Base._check_ownership(f4, (Int,)).status === (getrule(f4, 1) === :none ? :no_violations : :rejected)
end

@testset "violations in closures" begin
    # However the closure is called, the method that it belongs to throws
    @borrowck g1() = (c = Channel{Vector{Int}}(10); v = [1]; map(x -> (put!(c, v); 1), [1, 2]); length(v))
    @borrowck g2() = (c = Channel{Vector{Int}}(10); v = [1]; map(x -> (put!(c, v); 1), [1, 2]); 1)
    @borrowck g3() = (c = Channel{Vector{Int}}(10); v = [1]; any(x -> (put!(c, v); false), [1, 2]); 1)
    @borrowck g4() = (c = Channel{Vector{Int}}(10); v = [1]; foreach(x -> put!(c, v), [1, 2]); 1)
    for g in (g1, g2, g3, g4)
        @test rules(g) == [:use_after_move]
        @test getrule(g) === :use_after_move
    end
    # and so it does for its caller
    @noinline @borrowck g5(c::Channel{Vector{Int}}, v::Vector{Int}) = (map(x -> (v[1] = x; 1), [1, 2]); 1)
    @borrowck g6() = (c = Channel{Vector{Int}}(10); v = [1]; g5(c, v))
    @test !accepted_quietly(g6, ()) && getrule(g6) !== :none
end
@testset "handlers that start with a loop" begin
    for n in (100, 5000)
        @test accepted_quietly(CaughtTests.loop1, (Int,))
        @test CaughtTests.loop1(n) == 36 + n
    end
end
@testset "conditions that are not a `Bool`" begin
    for n in (100, 5000)
        @test accepted_quietly(CaughtTests.cond1, (Int, Int))
        e = try; CaughtTests.cond1(n, 1); catch err; err; end
        others = [fill(-7, n) for _ = 1:20]
        @test e isa TypeError && sum(e.got) == n
    end
end
@testset "kinds of statements that the validator does not know" begin
    @borrowck f1(n::Int) = (v = fill(1, n); s = v[1]; s)
    ir = only(Base.code_ircode(f1, (Int,)))[1]
    @test any(BC.bck_is_release, ir.stmts.stmt)
    @test BC.bck_validate_hints(ir)[1] == 0
    for stmt in (Expr(:unheard_of, 1), LineNumberNode(1), Core.SlotNumber(1))
        ir2 = copy(ir)
        i = findfirst(s -> Base.isexpr(s, :call), ir2.stmts.stmt)
        ir2.stmts[i][:stmt] = stmt
        hint, why = BC.bck_validate_hints(ir2)
        @test hint != 0 && startswith(why, BC.BCK_WHY_STATEMENT)
    end
    # every intrinsic that is not known to be arithmetic is refused
    for f in (Core.Intrinsics.pointerref, Core.Intrinsics.pointerset, Core.Intrinsics.llvmcall, Core.Intrinsics.atomic_pointerset)
        @test !BC.contains_is(BC.BCK_ARITHMETIC, f)
    end
end

@testset "variables that are undefined on some paths" begin
    @borrowck function f1(n::Int, b::Bool, c::Bool)
        try
            b && return fill(1, n)
        finally
            c && return fill(2, 1)
        end
        return fill(3, n)
    end
    @test Int[f1(1000, b, c)[1] for b in (true, false), c in (true, false)] == [2 1; 2 3]
end

# Is this rejected, for this reason? `reason` is how the message starts. Methods with a violation have no hints either.
function refused(reason::String, @nospecialize(f), @nospecialize(tt=()))
    r = Base._check_ownership(f, tt)
    ok = rejected(r) && isempty(r.hints) &&
        any(v -> v.rule === :unsupported && (startswith(v.msg, reason) || occursin(": " * reason, v.msg)), r.violations)
    ok || show(stderr, MIME("text/plain"), r)
    return ok
end

struct Spans; n::Int; r::UnitRange{Int}; Spans(n) = new(n); end
struct Pixel; x::Float64; c::NTuple{3,UInt8}; d::Char; end
primitive type Handle64 64 end
mutable struct Partial; n::Int; v::Vector{Int}; Partial() = new(); end

@testset "values that are not initialized" begin
    U, S = UnitRange{Int}, StepRange{Int,Int}
    why = "values that are not initialized"
    @borrowck f1(n::Int) = length(collect(Vector{S}(undef, n)[1]))
    @borrowck f2(n::Int) = (w = zeros(Int, 4); fill!(view(w, Vector{U}(undef, n)[1]), 7); 0)
    @borrowck f3(n::Int) = (v = S[]; resize!(v, n); length(v[1]))
    @borrowck f4(n::Int) = length(similar([1:2:3], n)[1])
    @borrowck f5(n::Int) = length(similar([1], U, n)[1])
    @borrowck f6() = length(Ref{U}()[])
    @borrowck f7(n::Int) = length(Spans(n).r)
    @borrowck f8(n::Int) = length(Vector{Tuple{Int,U}}(undef, n)[1][2])
    @borrowck f9(n::Int) = length(Memory{U}(undef, n)[1])
    @borrowck f10(n::Int) = length(Vector{Spans}(undef, n)[1].r)
    @borrowck f11(n::Int) = length(Vector{Base.OneTo{Int}}(undef, n)[1])
    @borrowck f12(n::Int) = (v = Vector{Union{Int,U}}(undef, n); length(v[1]))
    @borrowck f13(n::Int) = count(Vector{Bool}(undef, n))
    @borrowck f14(n::Int) = length(Vector{@NamedTuple{a::Int, r::U}}(undef, n)[1].r)
    @borrowck f15(n::Int) = length(Matrix{S}(undef, n, n)[1])
    @borrowck f16(n::Int) = (v = U[1:2]; w = similar(v); length(w[1]))
    for f in (f1, f2, f3, f4, f5, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16)
        @test refused(why, f, (Int,))
    end
    @test refused(why, f6)
    # any bits are fine, or the references are null
    @borrowck g1(n::Int) = (v = Vector{Float64}(undef, n); w = similar(v, Char); resize!(v, 2n); length(v) + length(w))
    @borrowck g2(n::Int) = (v = Vector{Pixel}(undef, n); v[1] = Pixel(1.0, (0x01, 0x02, 0x03), 'a'); length(v))
    @borrowck g3(n::Int) = (v = Vector{Tuple{Int,Complex{Float64}}}(undef, n); v[1] = (1, 2.0im); length(v))
    @borrowck g4(n::Int) = (v = Vector{Vector{U}}(undef, n); v[1] = [1:2]; length(v))
    @borrowck g5(n::Int) = (v = Vector{String}(undef, n); v[1] = "a"; length(v))
    @borrowck g6(n::Int) = (v = Vector{Union{Nothing,Int}}(undef, n); v[1] = 1; length(v))
    @borrowck g7(n::Int) = (r = Ref{Int}(); r[] = n; r[])
    @borrowck g8(n::Int) = (p = Partial(); p.n = n; p.n)
    @borrowck g9(n::Int) = (v = Vector{Handle64}(undef, n); length(v))
    @borrowck g10(n::Int) = (v = Vector{U}(undef, 0); push!(v, 1:n); length(v[1]))
    @borrowck g11(n::Int) = (v = U[]; for i in 1:n; push!(v, 1:i); end; w = copy(v); pop!(w); length(w))
    for f in (g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11)
        @test accepted(f, (Int,))
    end
    # characters with any bits, in functions of the table
    for bits in (0x00000000, 0xffffffff, 0x41004100, 0x00410000, 0xf8808080, 0x80808080, 0xc2000001), s in ("", "aé\xff")
        c = reinterpret(Char, bits)
        @test sizeof(string(s, c, s)) == 2sizeof(s) + ncodeunits(c) == sizeof(s * c * s)
        @test (isletter(c), isspace(c), findfirst(c, s), split(s, c), s * c, sort([c, 'a'])) isa Tuple
    end
end

const IMPROPER_STEP = reinterpret(StepRange{Int,Int}, (1, 2, 100))
const IMPROPER_SUB = @eval $(Expr(:new, SubString{String}, "abc", 1, 3))
const PROPER_SUB = SubString("abc", 2, 3)
@testset "bits as a value in constant globals" begin
    @borrowck f1() = map(x -> x + 1, IMPROPER_STEP)
    @borrowck f2() = String(IMPROPER_SUB)
    @borrowck f3() = codeunit(IMPROPER_SUB, 3)
    @borrowck f4() = codeunit(getglobal(@__MODULE__, :IMPROPER_SUB), 3)
    for f in (f1, f2, f3, f4)
        @test refused("bits as a value", f)
    end
    @borrowck g1() = String(PROPER_SUB)
    @test accepted(g1) && g1() == "bc"
end

@testset "bits as a value" begin
    @borrowck f1() = length(collect(reinterpret(StepRange{Int,Int}, (1, 2, 4))))
    @borrowck f2() = (w = zeros(Int, 4); fill!(view(w, reinterpret(UnitRange{Int}, (2, typemin(Int)))), 7); 0)
    @test refused("bits as a value", f1) && refused("bits as a value", f2)
    @borrowck f3(n::Int) = (w = zeros(Int, 4); length(view(w, Base.unchecked_oneto(n))))
    @borrowck f4() = sum(collect(Base.unchecked_oneto(-5))) # a constant
    @test refused("an internal function of Base", f3, (Int,)) && refused("bits as a value", f4)
    @borrowck g1(x::Float64) = reinterpret(Int, x) + Int(reinterpret(Char, 0x61000000)) + reinterpret(Int32, 0x00000001)
    @test accepted(g1, (Float64,))
end

@testset "fields of objects of Base" begin
    why = "a field of an object of Base"
    # what is taken from an `IOBuffer` relies on all of its fields
    @borrowck f1(n::Int) = (io = IOBuffer(); print(io, "abc"); io.size = n; length(takestring!(io)))
    @borrowck f2(n::Int) = (io = IOBuffer(); print(io, "abc"); io.ptr = n; print(io, "x"); 0)
    @borrowck f3() = (io = IOBuffer(); print(io, "abc"); a = takestring!(io); io.reinit = false; print(io, "xyz"); a)
    @borrowck f4() = (io = IOBuffer(); print(io, "abc"); d = io.data; a = takestring!(io); d[1] = 0x7a; a)
    @borrowck f5() = (io = IOBuffer(); print(io, "abc"); d = getfield(io, 1); length(d))
    @borrowck f6(n::Int) = (io = IOBuffer(); setfield!(io, :size, n); length(takestring!(io)))
    @borrowck f7(n::Int) = (v = [1, 2]; setfield!(v, :size, (n,)); v[n])
    @borrowck f8() = (v = [1, 2]; length(v.ref.mem))
    @test refused(why, f1, (Int,)) && refused(why, f2, (Int,)) && refused(why, f3) && refused(why, f4) && refused(why, f5)
    @test refused(why, f6, (Int,)) && refused(why, f7, (Int,)) && refused(why, f8)
    # the lock of a `Locked`
    @borrowck h1(l::Locked{Vector{Int}}) = with_lock(v -> (unlock(l.lock); push!(v, 1); lock(l.lock); length(v)), l)
    @borrowck h2(l::Locked{Vector{Int}}) = with_lock(v -> (unlock(getfield(l, 1)); lock(getfield(l, 1)); length(v)), l)
    @borrowck h3(l::Locked{Vector{Int}}) = (setfield!(l.lock, :havelock, 0x00, :sequentially_consistent); 0)
    @borrowck h4(l::Locked{Vector{Int}}) = length(l.value)
    @test all(f -> refused(why, f, (Locked{Vector{Int}},)), (h1, h2, h3, h4))
    @borrowck h5(l::ReentrantLock) = (@atomic l.havelock = 0x00; 0)
    @borrowck h6(l::ReentrantLock) = (setfield!(l, :havelock, 0x00, :sequentially_consistent); 0)
    @test rejected(Base._check_ownership(h5, (ReentrantLock,))) && refused(why, h6, (ReentrantLock,))
    @borrowck h7(c::Channel{Vector{Int}}) = (unlock(c.cond_take.lock); 0)
    @borrowck h8(c::Channel{Vector{Int}}) = (c.sz_max = 1; 0)
    @test refused(why, h7, (Channel{Vector{Int}},)) && refused(why, h8, (Channel{Vector{Int}},))
    # also if Base does it
    @borrowck h9(l::Locked{Vector{Int}}) = (unlock(Base.Fix2(getfield, :lock)(l)); 0)
    @test refused(why, h9, (Locked{Vector{Int}},))
    # other ways to change a field are not supported for any object
    @borrowck k1(io::IOBuffer) = (swapfield!(io, :size, 5); 0)
    @borrowck k2(io::IOBuffer) = (modifyfield!(io, :size, +, 5); 0)
    @test :unsupported in rules(k1, (IOBuffer,)) && :unsupported in rules(k2, (IOBuffer,))
    # these are listed
    @borrowck g1(n::Int) = (r = Ref(n); r.x += 1; r[] + r.x)
    @borrowck g2(n::Int) = (s::Int = 0; foreach(i -> (s += i; nothing), 1:n); s)
    @borrowck g3(n::Int) = (r = 1:n; z = Complex(1.0, 2.0); p = 1 => 2.0; r.stop + p.first + (z.re > 0))
    @test accepted(g1, (Int,)) && accepted(g2, (Int,)) && accepted(g3, (Int,))
end

struct LikeMissing end
Base.ismissing(::LikeMissing) = true

@testset "any and all go on after missing" begin
    @borrowck function f1(n::Int)
        c = Channel{Vector{Int}}(10); v = [1]
        any(x -> (put!(c, v); missing), [1, 2])
        a = take!(c); b = take!(c); a[1] = 7
        return b[1]
    end
    @test f1 isa Function && rules(f1, (Int,)) == [:use_after_move]
    @borrowck function f2(n::Int)
        c = Channel{Vector{Int}}(10); v = [1]
        all((put!(c, v); missing) for x in 1:2)
        return 0
    end
    @borrowck function f3(n::Int)
        c = Channel{Vector{Int}}(10); v = [1]
        any(x -> (put!(c, v); LikeMissing()), [1, 2])
        return 0
    end
    @borrowck function f4(n::Int)
        c = Channel{Vector{Int}}(10); v = [1]
        all(x -> (put!(c, v); x == 5 ? true : missing), [1, 2])
        return 0
    end
    @test all(f -> rules(f, (Int,)) == [:use_after_move], (f2, f4))
    @test rules(f3, (Int,)) == [:unsupported] # Base calls a method of `ismissing` that is not its own
    # the container must not change
    @borrowck f5(n::Int) = (v = [1]; any(x -> (push!(v, x); false), v); length(v))
    @test rules(f5, (Int,)) == [:aliased_arguments]
    @borrowck g1(v::Vector{Union{Missing,Int}}) = (any(x -> x > 1, v) === true, all(x > 1 for x in v) === true)
    @test accepted(g1, (Vector{Union{Missing,Int}},)) && g1([missing, 2]) == (true, false)
end

@testset "the length of a range" begin
    why = "the length of a range"
    @borrowck f1(a::Int, b::Int) = length(collect(a:b))
    @borrowck f2(a::Int, b::Int) = length(collect(b:-1:a))
    @borrowck f3(a::Int, b::Int) = length(collect(a:1:b))
    @borrowck f4(a::Int, b::Int) = length(collect(1:a:b))
    @borrowck f5(a::Int, b::Int) = (r = a:b; length(collect(r)))
    @borrowck f6(a::Int, b::Int) = length(collect(typemin(Int):b))
    @borrowck f7(a::Int, b::Int) = length(collect(3a:3b))
    @test all(f -> refused(why, f, (Int, Int)), (f1, f2, f3, f5, f6, f7))
    @borrowck f8(r::UnitRange{Int}) = sum(collect(r))
    @test refused(why, f8, (UnitRange{Int},))
    # one end is known not to be the last integer
    @borrowck g1(a::Int, b::Int) = length(collect(1:b)) + length(collect(a:10)) + length(collect(b:-1:1)) + length(collect(a:2:b))
    @borrowck g2(a::Int, b::Int) = length(collect(a+1:2b)) + length(collect(a:b÷3)) + length(collect(1:a:b))
    @borrowck g3(a::Int, b::Int) = (v = zeros(3); length(collect(length(v):b)) + length(collect(eachindex(v))))
    @test all(f -> accepted(f, (Int, Int)), (g1, g2, g3))
    @test g1(1, 4) == 4 + 10 + 4 + 2 && g2(1, 2) == 3 + 0 + 2 && g3(1, 4) == 5
    # these count for themselves
    @borrowck g4(a::Int, b::Int) = length([x for x in a:b])
    @borrowck g5(a::Int, b::Int) = length(map(identity, a:b))
    @test accepted(g4, (Int, Int)) && accepted(g5, (Int, Int)) && accepted(f4, (Int, Int))
    @test g4(1, 3) == g5(1, 3) == 3
    @test_throws Union{BoundsError,ArgumentError} g4(typemin(Int), typemax(Int))
    @test_throws Union{BoundsError,ArgumentError} g5(typemin(Int), typemax(Int))
end

const LOCKED_BUFFER = Locked(IOBuffer(UInt8[0x61]; read=true, write=true))

@testset "what is taken from a buffer" begin
    # nothing can share the array with a buffer that comes from `IOBuffer()`
    @borrowck function g1(n::Int)
        io = IOBuffer(); k = 0
        for i in 1:n; print(io, i, ' '); k += length(String(take!(io))); end
        return k
    end
    @borrowck g2() = (io = IOBuffer(); print(io, "ab"); a = take!(io); print(io, "cde"); b = take!(io); a[1] = 0x00; (length(a), length(b)))
    @borrowck g3(n::Int) = (io = IOBuffer(); k = 0; for i in 1:n; print(io, i); k += length(takestring!(io)); end; k)
    @borrowck g4() = (io = IOBuffer(); print(io, "ab"); take!(io))
    @borrowck g5(n::Int) = (v = g4(); push!(v, 0x01); s = String(v); v2 = g4(); length(s) + length(v2))
    @borrowck g6() = (io = IOBuffer(); print(io, "ab"); s = takestring!(io); print(io, "xy"); t = takestring!(io); s * t)
    @own io=:mut print_all(io::IOBuffer, v::Vector{Int}) = (for x in v; print(io, x, ','); end; nothing)
    @borrowck g7(n::Int) = (io = IOBuffer(); print_all(io, fill(1, n)); a = take!(io); print_all(io, [2]); length(a) + length(take!(io)))
    @test all(f -> accepted(f, (Int,)), (g1, g3, g5, g7)) && all(accepted, (g2, g4, g6))
    @test g1(3) == 6 && g2() == (2, 3) && g3(11) == 13 && g4() == b"ab" && g5(1) == 5 && g6() == "abxy" && g7(3) == 8
    # one that is made from an array
    @borrowck f1(v::Vector{UInt8}) = takestring!(IOBuffer(v; read=true, write=true))
    @borrowck f2(v::Vector{UInt8}) = take!(IOBuffer(v))
    @borrowck f3(v::Vector{UInt8}) = (m = Memory{UInt8}(undef, 3); io = Base.GenericIOBuffer(m, true, true, true, true, 9, false); s = takestring!(io); m[1] = v[1]; s)
    @borrowck f4(v::Vector{UInt8}) = (io = IOBuffer(v; append=true); print(io, "x"); length(v))
    @borrowck f5(v::Vector{UInt8}) = (io = PipeBuffer(v); length(take!(io)))
    @borrowck f6(v::Vector{UInt8}) = (io = Base.GenericIOBuffer{Memory{UInt8}}(v.ref.mem, true, true, true, true, 5, false); 0)
    for f in (f1, f2, f3, f4, f5, f6)
        @test rejected(Base._check_ownership(f, (Vector{UInt8},)))
        @test isempty(Base._check_ownership(f, (Vector{UInt8},)).hints)
    end
    # or that may be
    why = "a buffer from outside of the program"
    @own io=:mut f7(io::IOBuffer) = length(take!(io))
    @own io=:mut f8(io::IOBuffer) = takestring!(io)
    @own xs=:mut f9(xs::Vector{IOBuffer}) = take!(xs[1])
    @test refused(why, f7, (IOBuffer,)) && refused(why, f8, (IOBuffer,)) && refused(why, f9, (Vector{IOBuffer},))
    @borrowck f12() = with_lock(io -> length(take!(io)), LOCKED_BUFFER)
    @test refused(why, f12)
    # without a check of the whole program, the caller still has its array
    @own io=:mut f10(io::IOBuffer) = (b = take!(io); s = 0; for x in b; s += x; end; s)
    f11(n) = (v = fill(0x02, n); f10(IOBuffer(v; read=true, write=true)) + sum(fill(0x01, n)) * 0 + sum(v))
    @test isempty(hints(f10, (IOBuffer,))) && f11(1000) == 4000 && f11(50000) == 200000
end

@testset "a task is started once" begin
    why = "a task that may have been started"
    @borrowck f1() = (t = Threads.@spawn 1; schedule(t); fetch(t)::Int)
    @borrowck f2() = (t = Task(() -> 1); schedule(t); schedule(t); fetch(t)::Int)
    @own t=:mut f3(t::Task) = (schedule(t); nothing)
    @borrowck f4(n::Int) = (t = Task(() -> 1); for i in 1:n; schedule(t); end; 0)
    @borrowck f5() = (t = Task(() -> 1); schedule(t); t.sticky = false; fetch(t)::Int)
    @test refused(why, f1) && refused(why, f2) && refused(why, f3, (Task,)) && refused(why, f4, (Int,)) && refused(why, f5)
    @borrowck g1() = (t = Task(() -> 1); t.sticky = false; schedule(t); fetch(t)::Int)
    @borrowck g2(n::Int) = (s = 0; for i in 1:n; t = Threads.@spawn i; s += fetch(t)::Int; end; s)
    @borrowck g3() = (t = Threads.@spawn 1; u = Threads.@spawn :interactive 2; fetch(t)::Int + fetch(u)::Int)
    @test accepted(g1) && accepted(g2, (Int,)) && accepted(g3)
    @test g1() == 1 && g2(3) == 6 && g3() == 3
end

@testset "functions of Base that make a value" begin
    internal, unlisted, long = "an internal function of Base", "a function of Base that is not listed", "the length of a range"
    # The axes of a range are only right if its length does not wrap around
    @borrowck f1(w::Vector{Int}, a::Int, b::Int) = sum(view(w, eachindex(a:b)))
    @borrowck f2(w::Vector{Int}, a::Int, b::Int) = sum(view(w, axes(a:b, 1)))
    @borrowck f3(w::Vector{Int}, a::Int, b::Int) = sum(view(w, axes(a:b)[1]))
    @borrowck f4(w::Vector{Int}, a::Int, b::Int) = sum(view(w, keys(a:b)))
    @borrowck f5(w::Vector{Int}, a::Int, b::Int) = sum(i for (i, x) in pairs(a:2:b))
    @borrowck f6(w::Vector{Int}, a::Int, b::Int) = length(LinearIndices(a:b)) + length(CartesianIndices(a:b))
    @borrowck f7(w::Vector{Int}, a::Int, b::Int) = (r = a > 1 ? w : (a:b); length(eachindex(r)))
    @borrowck f8(w::Vector{Int}, a::Int, b::Int) = sum(eachindex(a:10)) # one end is not enough here
    @test all(f -> refused(long, f, (Vector{Int}, Int, Int)), (f1, f2, f3, f4, f5, f6, f7, f8))
    # others that make a range or a view without a check
    @borrowck f9(n::Int) = length(Base.unchecked_oneto(n))
    @borrowck f10(n::Int) = length(invoke(Base.unchecked_oneto, Tuple{Int}, n))
    @borrowck f11(n::Int) = length(Base.unchecked_oneto((n,)...))
    @borrowck f12(n::Int) = (w = zeros(5); u = view(w, Base.Slice(Base.OneTo(n))); length(u))
    @borrowck f13(n::Int) = length(zeros(5)[Base.IdentityUnitRange(1:n)])
    @borrowck f14(n::Int) = codeunit(Base.raw_substring("abc", 1, n), n)
    @test all(f -> refused(internal, f, (Int,)), (f9, f10, f11, f12, f13)) && !accepted_quietly(f14, (Int,))
    # those that are known to be right
    @borrowck g1(v::Vector{Int}) = (s = 0; for i in eachindex(v); s += v[i]; end; for i in axes(v, 1); s += v[i]; end; for (i, x) in pairs(v); s += i * x; end; for i in keys(v); s += i; end; s)
    @borrowck g2(v::Vector{Int}) = (s = 0; for i in 1:length(v); s += i; end; for i in reverse(1:length(v)); s += i; end; for i in length(v):-1:1; s += i; end; for i in 1:2:length(v); s += v[i]; end; s)
    @borrowck g3(v::Vector{Int}) = (s = 0; for (i, x) in enumerate(v); s += i * x; end; for (i, j) in zip(1:length(v), v); s += i * j; end; s)
    @borrowck g4(v::Vector{Int}) = (s = 0; for I in CartesianIndices((2, length(v))); s += I[1]; end; m = [v[i] * j for i in 1:length(v), j in 1:2]; for j in axes(m, 2), i in axes(m, 1); s += m[i, j]; end; s)
    @borrowck g5(v::Vector{Int}) = (s = 0; for x in Iterators.take(v, 2); s += x; end; for x in Iterators.filter(isodd, v); s += x; end; for i in Base.OneTo(length(v)); s += i; end; s)
    @borrowck g6(v::Vector{Int}) = sum(view(v, 2:length(v))) + sum(v[1:2:end]) + length(eachindex(1:3))
    @test all(f -> accepted(f, (Vector{Int},)), (g1, g2, g3, g4, g5, g6))
    v = [1, 2, 3]
    @test g1(v) == 6 + 6 + 14 + 6 && g2(v) == 6 + 6 + 6 + 4 && g3(v) == 28 && g4(v) == 9 + 18 && g5(v) == 3 + 4 + 6 && g6(v) == 5 + 4 + 3
    @borrowck g7(a::Int, b::Int) = (s = 0; for i in a:b; s += i; end; for i in a:3:b; s += i; end; s)
    @borrowck g8(t::NTuple{3,Int}) = (s = 0; for i in eachindex(t); s += t[i]; end; for (i, x) in enumerate(t); s += i * x; end; s)
    @borrowck g9(s::String) = (n = 0; for w in eachsplit(s, ' '); n += length(w); end; for i in eachindex(s); n += i; end; n)
    @test accepted(g7, (Int, Int)) && accepted(g8, (NTuple{3,Int},)) && accepted(g9, (String,))
    @test g7(1, 4) == 15 && g8((1, 2, 3)) == 20 && g9("a bc") == 13
end

@testset "a function of Base as a value" begin
    # What Base checks before it calls an internal function, nobody checks here
    internal, unlisted = "an internal function of Base", "a function of Base that is not listed"
    V = (Vector{Int},)
    @borrowck f1(x::Vector{Int}) = length(map(Base.unchecked_oneto, x)[1])
    @borrowck f2(x::Vector{Int}) = (r = [y for y in Iterators.map(Base.unchecked_oneto, x)]; length(r[1]))
    @borrowck f3(x::Vector{Int}) = (f = Base.Fix1(map, Base.unchecked_oneto); length(f(x)[1]))
    @borrowck f4(x::Vector{Int}) = length(ntuple(i -> Base.unchecked_oneto(x[i]), 2)[1])
    @borrowck f5(x::Vector{Int}) = (f = x[1] > 2 ? Base.unchecked_oneto : Base.OneTo; length(f(x[2])))
    @borrowck f6(x::Vector{Int}) = (s = 0; for r in Iterators.map(Base.unchecked_oneto, x); s += length(r); end; s)
    @test all(f -> refused(internal, f, V), (f1, f2, f3, f4, f5, f6))
    @borrowck h1(x::Vector{Int}) = length(map(Base.unchecked_oneto, (x[1], x[2]))[1])
    @borrowck h2(x::Vector{Int}) = length((Base.unchecked_oneto ∘ identity)(x[1]))
    @borrowck h3(x::Vector{Int}) = length(map(Base.unchecked_oneto ∘ abs, x)[1])
    @borrowck h4(x::Vector{Int}) = length(x[1] |> Base.unchecked_oneto)
    @test all(f -> refused(unlisted, f, V), (h1, h2, h3, h4))
    @borrowck h5(x::Vector{Int}) = length(Base.unchecked_oneto.(x)[1])
    @borrowck h6(x::Vector{Int}) = length(ntuple(Base.unchecked_oneto, x[1])[1])
    @borrowck h7(x::Vector{Int}) = length(mapreduce(Base.unchecked_oneto, (a, b) -> a, x))
    @borrowck h8(x::Vector{Int}) = length(foldl((a, b) -> Base.unchecked_oneto(b), x; init=Base.OneTo(1)))
    @borrowck h9(x::Vector{Int}) = length(Base.splat(Base.unchecked_oneto)((x[1],)))
    @test !any(f -> accepted_quietly(f, V), (h5, h6, h7, h8, h9))
    # the same for a conversion of bits and for fields
    @borrowck b1(t::Tuple{Int,Int}) = length([y for y in Base.Fix1(reinterpret, UnitRange{Int})(t)])
    @borrowck b2(l::ReentrantLock) = Int(Base.Fix2(getproperty, :reentrancy_cnt)(l))
    @test rules(b1, (Tuple{Int,Int},)) == [:unsupported] && refused("a field of an object of Base", b2, (ReentrantLock,))
    @borrowck g1(x::Vector{Int}) = sum(map(abs ∘ -, x)) + sum(map(Base.Fix2(*, 2), x)) + sum(ntuple(i -> 2i, 3)) + mapreduce(abs, +, x)
    @test accepted(g1, V) && g1([1, -2]) == 3 - 2 + 12 + 3
end

@testset "a new Owned" begin
    why = "values that are not initialized"
    @borrowck f1(n::Int) = (o = Owned{StepRange{Int,Int}}(n); length([x for x in o[1]]))
    @borrowck f2(n::Int) = (o = Owned{Bool}(n); o[1])
    @borrowck f3(n::Int) = Owned{Tuple{Int,Bool}}(n)[1][1]
    @borrowck f4(n::Int) = map(Owned{Bool}, [n])[1][1]
    @borrowck f5(n::Int) = (T = n > 1 ? Bool : Int; o = Owned{T}(n); o[1] === true)
    @test all(f -> refused(why, f, (Int,)), (f1, f2, f3, f4, f5))
    @borrowck g1(n::Int) = (o = Owned{Int}(n); o[1] = n; o[1])
    @borrowck g2(n::Int) = (o = Owned{Tuple{Int,Float64}}(n); o[1] = (n, 1.0); o[1][1])
    @test accepted(g1, (Int,)) && accepted(g2, (Int,)) && g1(3) == g2(3) == 3
    @borrowck g3(n::Int) = (v = Vector{Bool}(undef, n); fill!(v, false); count(v))
    @test accepted(g3, (Int,)) && g3(3) == 0
    @borrowck h1(n::Int) = (v = Vector{Bool}(undef, n); n > 3 && fill!(v, false); v[1])
    @borrowck h2(n::Int) = (v = Vector{Bool}(undef, n); fill!(view(v, 1:1), false); v[2])
    @borrowck h3(n::Int) = (v = Vector{Bool}(undef, n); x = v[1]; fill!(v, x); x)
    @test all(f -> refused(why, f, (Int,)), (h1, h2, h3))
end

@testset "arguments of a union type" begin
    long = "the length of a range"
    A = (Bool, Int, Int)
    @borrowck f1(c::Bool, a::Int, b::Int) = (x = c ? [1, 2] : (a:b); length(collect(x)))
    @borrowck f2(c::Bool, a::Int, b::Int) = (x = c ? nothing : (a:b); x === nothing ? 0 : length(collect(x)))
    @borrowck f3(c::Bool, a::Int, b::Int) = length(collect((a:b,)...))
    @borrowck f4(c::Bool, a::Int, b::Int) = length(invoke(collect, Tuple{Any}, a:b))
    @borrowck f5(c::Bool, a::Int, b::Int) = length((collect ∘ reverse)(a:b))
    @borrowck f6(c::Bool, a::Int, b::Int) = length(map(collect, (a:b,))[1])
    @test all(f -> refused(long, f, A), (f1, f2, f3, f4, f5, f6))
    @borrowck f7(rs::Vector{UnitRange{Int}}) = length(map(collect, rs)[1])
    @borrowck f8(r::Union{Vector{Int},UnitRange{Int}}) = length(collect(r))
    @test refused(long, f7, (Vector{UnitRange{Int}},)) && refused(long, f8, (Union{Vector{Int},UnitRange{Int}},))
    @borrowck f9(c::Bool) = (t = c ? Task(() -> 1) : nothing; t === nothing || schedule(t); t === nothing || schedule(t); 0)
    @test refused("a task that may have been started", f9, (Bool,))
    # a value that has to be converted first is not less of a change
    @borrowck h1() = (io = IOBuffer(); io.size = 0x05; 0)
    @borrowck h2() = (io = IOBuffer(); print(io, "a"); io.ptr = 1.0; 0)
    @borrowck h3() = (b = [1, 2] .> 1; b.len = 0x05; 0)
    @test all(f -> refused("a field of an object of Base", f), (h1, h2, h3))
end

counted(n::Int, strict::Bool) = strict ? n <= 127 : n != 256
function few_is_right()
    B = typemin(Int8):typemax(Int8)
    for s in B, a in B, b in B, strict in (false, true)
        s != 0 && BC.bck_few(a, a, b, b, s, strict) || continue
        counted(length(Int(a):Int(s):Int(b)), strict) || return false
    end
    # with a start and an end in an interval
    R = Int8[-128, -127, -2, 0, 1, 126, 127]
    for lo in R, hi in R, lo2 in R, hi2 in R, s in Int8[-128, -127, -2, -1, 1, 2, 127], strict in (false, true)
        BC.bck_few(lo, hi, lo2, hi2, s, strict) || continue
        for a in R, b in R
            lo <= a <= hi && lo2 <= b <= hi2 || continue
            counted(length(Int(a):Int(s):Int(b)), strict) || return false
        end
    end
    return true
end

@testset "bounds of a number" begin
    # The rules are generic, so that they can be compared with all numbers of 8 bits
    B = typemin(Int8):typemax(Int8)
    for f in (:*, :div, :rem, :mod), c in B
        lo, hi = BC.bck_bounds_by(f, c)
        g = getfield(Base, f)
        rs = [g(x, c) for x in B if f === :* || !(c == 0 || (f === :div && c == -1 && x == typemin(Int8)))]
        @test all(r -> lo <= r <= hi, rs)
    end
    @test BC.bck_bounds_by(:rem, typemin(Int)) === (-typemax(Int), typemax(Int)) && rem(typemax(Int), typemin(Int)) === typemax(Int)
    # and the number of the elements of a range
    @test few_is_right()
    @test BC.bck_few(1, 1, 5, 5, 1, true) && !BC.bck_few(typemin(Int), typemin(Int), 0, 0, 1, true) && !BC.bck_few(typemin(Int), 0, 0, typemax(Int), 1, false)
    @borrowck f1(a::Int, b::Int) = length(collect(a:rem(b, typemin(Int))))
    @test refused("the length of a range", f1, (Int, Int))
    @borrowck g1(a::Int, b::Int) = length(collect(a:rem(b, 10))) + length(collect(a:mod(b, 10)))
    @test accepted(g1, (Int, Int)) && g1(1, 13) == 6
end

@testset "a task that was started in another way" begin
    why = "a task that may have been started"
    @borrowck f1() = (t = Task(() -> 1); invoke(schedule, Tuple{Task}, t); schedule(t); 0)
    @borrowck f2() = (t = Task(() -> 1); schedule((t,)...); schedule(t); 0)
    @borrowck f3() = (t = Task(() -> 1); map(schedule, [t]); schedule(t); 0)
    @borrowck f4() = (t = Task(() -> 1); f = () -> schedule(t); f(); schedule(t); 0)
    @borrowck f5() = (t = Task(() -> 1); r = Ref(t); schedule(r[]); schedule(t); 0)
    @borrowck f6() = (t = Task(() -> 1); try; schedule(t); error("x"); catch; schedule(t); end; 0)
    @borrowck f7() = (t = Task(() -> 1); for i in 1:2; try; schedule(t); error("x"); catch; end; end; 0)
    @borrowck f8() = (t = Task(() -> 1); foreach(schedule, (t, t)); 0)
    @test all(f -> refused(why, f), (f1, f2, f3, f4, f5, f6, f7, f8))
    # the field `sticky` of a task that runs
    @borrowck h1() = (t = Task(() -> 1); schedule(t); setfield!(t, :sticky, false); 0)
    @borrowck h2() = (t = Task(() -> 1); schedule(t); setproperty!(t, :sticky, false); 0)
    @borrowck h3() = (t = Task(() -> 1); invoke(schedule, Tuple{Task}, t); t.sticky = false; 0)
    @test all(f -> refused(why, f), (h1, h2, h3))
    @borrowck h4() = (t = Task(() -> 1); schedule(t); setproperty!(t, :sticky, 0x00); 0)
    @borrowck h5(s::Symbol) = (t = Task(() -> 1); schedule(t); setfield!(t, s, false); 0)
    @borrowck h6() = (t = Task(() -> 1); schedule(t); Core.setfield!(t, 4, false); 0)
    @borrowck h7() = (t = Task(() -> 1); schedule(t); swapfield!(t, :sticky, false); 0)
    @borrowck h8() = (t = Task(() -> 1); schedule(t); Base.Fix1(setfield!, t)(:sticky, false); 0)
    @test !any(accepted_quietly(f, ()) for f in (h4, h6, h7, h8)) && !accepted_quietly(h5, (Symbol,))
    @borrowck g1() = (t = Task(() -> 1); setfield!(t, :sticky, false); istaskstarted(t) || schedule(t); fetch(t)::Int)
    @borrowck g2(n::Int) = (s = 0; for i in 1:n; t = Task(() -> i); t.sticky = false; schedule(t); s += fetch(t)::Int; end; s)
    @test accepted(g1) && accepted(g2, (Int,)) && g1() == 1 && g2(3) == 6
end

struct HasBuffer; io::IOBuffer; end
@own trusted=:makes shared_buffer() = (v = fill(0x61, 3000); (v, IOBuffer(v; read=true, write=true)))
@noinline @borrowck new_buffer() = IOBuffer()
@noinline @own io=:mut contents(io::IOBuffer) = takestring!(io)

@testset "where a buffer comes from" begin
    why = "a buffer from outside of the program"
    @borrowck f1() = ((v, io) = shared_buffer(); s = takestring!(io); v[1] = 0x7a; codeunit(s, 1))
    @borrowck f2() = ((v, io) = shared_buffer(); s = contents(io); v[1] = 0x7a; codeunit(s, 1))
    @own h=:mut f3(h::HasBuffer) = length(takestring!(h.io))
    @own e=:mut f4(e::KeyError) = length(takestring!(e.key::IOBuffer))
    @own e=:mut f5(e::Base.BufferStream) = length(take!(e.buffer))
    @borrowck f6() = (h = HasBuffer(IOBuffer()); length(takestring!(h.io))) # not followed
    @borrowck f7() = (v = fill(0x61, 3000); f = () -> IOBuffer(v; read=true, write=true); s = takestring!(f()); v[1] = 0x7a; codeunit(s, 1))
    @test refused(why, f1) && refused(why, f2) && refused(why, f3, (HasBuffer,)) && refused(why, f4, (KeyError,)) &&
        refused(why, f5, (Base.BufferStream,)) && refused(why, f6) && !accepted_quietly(f7, ())
    @borrowck g1() = (io = new_buffer(); print(io, "ab"); contents(io))
    @borrowck g2(c::Bool) = (io = c ? IOBuffer() : new_buffer(); print(io, "ab"); s = takestring!(io); s)
    @test accepted(g1) && accepted(g2, (Bool,)) && g1() == g2(true) == g2(false) == "ab"
end

struct NegativeSize <: AbstractVector{Int}; n::Int; end
@borrowck Base.size(a::NegativeSize) = (a.n,)
@borrowck Base.getindex(a::NegativeSize, i::Int) = i
struct OwnRange <: AbstractUnitRange{Int}; a::Int; b::Int; end
@borrowck Base.first(r::OwnRange) = r.a
@borrowck Base.last(r::OwnRange) = r.b
macro new(T, args...)
    esc(Expr(:new, T, args...))
end

@testset "ranges whose length comes from others" begin
    @borrowck f1(w::Vector{Int}, n::Int) = (s = 0; for x in view(w, eachindex(NegativeSize(n))); s += x; end; s)
    @borrowck f2(w::Vector{Int}, n::Int) = sum(view(w, axes(NegativeSize(n), 1)))
    @borrowck f3(w::Vector{Int}, n::Int) = sum(view(w, LinearIndices(NegativeSize(n)).indices[1]))
    @borrowck f4(w::Vector{Int}, n::Int) = sum(view(w, eachindex(reshape(NegativeSize(n), n))))
    @borrowck f5(w::Vector{Int}, n::Int) = sum(view(w, eachindex(OwnRange(n, 0))))
    @borrowck f6(w::Vector{Int}, n::Int) = sum(view(w, @new(Base.OneTo{Int}, n)))
    @borrowck f7(w::Vector{Int}, n::Int) = sum(view(w, @new(UnitRange{Int}, 5, n)))
    @borrowck f8(w::Vector{Int}, n::Int) = sum(view(w, eachindex(CartesianIndices((n:0,)))))
    for f in (f1, f2, f3, f4, f5, f6, f7, f8)
        @test rules(f, (Vector{Int}, Int)) == [:unsupported]
    end
    @borrowck g1(n::Int) = (a = zeros(n, 3); for I in CartesianIndices(a); a[I] = I[1]; end; for i in eachindex(a); a[i] += 1; end; sum(a))
    @borrowck g2(v::Vector{NegativeSize}) = (s = 0; for i in eachindex(v); s += v[i].n; end; s)
    @borrowck g3(n::Int) = (s = 0; for I in CartesianIndices((1:n, 2:3)); s += I[1] * I[2]; end; s)
    @test accepted(g1, (Int,)) && accepted(g2, (Vector{NegativeSize},)) && accepted(g3, (Int,))
    @test g1(4) == 42.0 && g2([NegativeSize(2)]) == 2 && g3(2) == 15
end

struct Wrapped{T}; x::T; end

@testset "recursion with a type that grows" begin
    @borrowck f1(x, k::Int) = k == 0 ? 0 : f1(Wrapped(x), k - 1)
    @borrowck f2(x, k::Int) = k == 0 ? 0 : f3((x,), k - 1)
    @borrowck f3(x, k::Int) = k == 0 ? 1 : f2(x, k - 1)
    @test rules(f1, (Int, Int)) == [:unsupported] && rules(f2, (Int, Int)) == [:unsupported]
    @test f1(1, 3) == 0 && f2(1, 3) == 1
end

struct VecAndInt; v::Vector{Int}; k::Int; end

@testset "the check at the start does not confuse the optimizer" begin
    @borrowck function f(n::Int)
        c = fill(3, n); q = VecAndInt(c, 1); s = 0
        try
            for i3 in 1:3
                try
                    for i1 in 1:2; q = VecAndInt(q.v, 8); end
                finally
                end
            end
        catch
        end
        for j in 1:n; s += q.v[j] * j % 7; end
        return s
    end
    err = mktemp() do path, io
        redirect_stderr(() -> (@test f(100) == sum(3j % 7 for j = 1:100)), io)
        flush(io)
        read(path, String)
    end
    @test !occursin("Internal error", err)
end

module ModuleGlobals
    const big = fill(3.0, 5000)
    const n = 5
    module Inner; const small = [1, 2, 3]; end
    variable::Int = 1
end

@testset "`getfield` of a module is `getglobal`" begin
    @noinline @borrowck g1() = getfield(ModuleGlobals, :big)
    @noinline @borrowck g2() = getfield(getfield(ModuleGlobals, :Inner), :small)
    @borrowck f1() = (s = sum(getfield(ModuleGlobals, :big)); w = fill(9.0, 5000); s + 0 * w[1] + sum(getfield(ModuleGlobals, :big)))
    @borrowck f2() = (s = sum(g1()); w = fill(9.0, 5000); s + 0 * w[1])
    @borrowck f3() = sum(g2())
    @borrowck f4() = (f = getfield; sum(f(ModuleGlobals, :big, true)))
    @borrowck f5() = getfield(ModuleGlobals, :variable)
    @borrowck f6(n::Int) = (b = getfield(ModuleGlobals, :big); t = Threads.@spawn (c = getfield(ModuleGlobals, :big); c[n] += 1.0; nothing); b[n] += 1.0; fetch(t); 0)
    @borrowck f7() = sum(getglobal(ModuleGlobals, :big))
    @borrowck f8(c::Bool) = getfield(c ? ModuleGlobals : (big = 1,), :big) isa Int
    for f in (f1, f2, f3, f4, f5, f7)
        r = Base._check_ownership(f, ())
        @test unique(v.rule for v in r.violations) == [:shared_state] && all(h -> f === f2 && h.variable == "w", r.hints)
    end
    @test rules(f6, (Int,)) == [:shared_state] && rules(f8, (Bool,)) == [:unsupported]
    @test sum(ModuleGlobals.big) == 15000.0
    @borrowck f9() = getfield(ModuleGlobals, :n)
    @test accepted(f9) && f9() == 5
end

mutable struct SelfStore; v::Vector{Float64}; end
@own trusted=:stores self=:mut v=into(self) @noinline (c::SelfStore)(v::Vector{Float64}; scale::Float64=1.0) = (c.v = v; nothing)
@own trusted=:stores self=:mut v=into(self) @noinline self_keep!(n::Int, self::SelfStore, v::Vector{Float64}) = (self.v = v; nothing)
@own self=:mut v=into(self) @noinline self_keep_checked!(n::Int, self::SelfStore, v::Vector{Float64}) = (self.v = v; nothing)
struct SelfField{T}; a::T; end
@own ret=:self @noinline (f::SelfField)(i::Int; z=[1]) = f.a
@own self=:mut nothing_to_change(v::Vector{Int}) = length(v)
@own v=into(n) into_number(v::Vector{Int}, n::Int) = length(v)
@own trusted=:x ret=:n from_number(n::Int) = fill(n, 100)
@own n=:mut change_number(n::Int) = n
@own a=:mut change_any(a::T) where {T} = nothing
@own a=:mut v=into(a) into_any(a, v::Vector{Int}) = nothing

@testset "`self` in signatures" begin
    @borrowck f1(n::Int) = (c = SelfStore(Float64[]); v = fill(1.0, n); c(v; scale=1.0); w = fill(7.0, n); s = sum(c.v); s + 0 * w[1])
    @borrowck f2(n::Int) = (c = SelfStore(Float64[]); v = fill(1.0, n); self_keep!(1, c, v); w = fill(7.0, n); s = sum(c.v); s + 0 * w[1])
    @borrowck f3(n::Int) = (c = SelfStore(Float64[]); v = fill(1.0, n); self_keep_checked!(1, c, v); w = fill(7.0, n); s = sum(c.v); s + 0 * w[1])
    @borrowck f4(n::Int) = (f = SelfField(fill(2.0, n)); u = f(1; z=[2]); w = fill(9.0, n); sum(u) + 0 * w[1])
    @borrowck function f5(n::Int)
        acc = Float64[]
        @own self=:mut inner!(x; k=2) = (push!(acc, sum(x) * k); nothing)
        for i in 1:3; inner!(fill(1.0, n)); inner!(fill(1.0, n); k=3); end
        return sum(acc)
    end
    @borrowck function f6(n::Int)
        all = Vector{Float64}[]
        @own x=into(self) keep!(x; k=2) = (push!(all, x); nothing)
        for i in 1:3; keep!(fill(1.0, n); k=3); end
        return sum(x -> x[1], all)
    end
    @borrowck f7(n::Int) = (a = fill(2.0, n); @own(ret=:self, get(x; k=2) = a); u = get(1; k=3); w = fill(9.0, n); sum(u) + 0 * w[1])
    for n in (100, 5000)
        @test [f(n) for f in (f1, f2, f3, f4, f5, f6, f7)] == [n, n, n, 2n, 15n, 3.0, 2n]
    end
    for f in (f1, f2, f3, f5, f6)
        @test accepted(f, (Int,))
    end
    # a mode that has no meaning
    @borrowck g1() = nothing_to_change([1])
    @borrowck g2() = into_number([1], 2)
    @borrowck g3() = from_number(2)[1]
    @borrowck g4() = change_number(2)
    @borrowck g5() = into_any(1, [1])
    for f in (g1, g2, g3, g4, g5)
        @test rules(f) == [:signature]
    end
    # but it can depend on type parameters
    @borrowck g6() = (change_any(1); change_any([1]); into_any([1], [2]); 0)
    @test accepted(g6)
end

# Methods that others define for functions that the checker knows
const OWN_POOL = Vector{Float64}[]
struct OwnKey; k::Vector{Float64}; end
struct OwnBits; a::Int; end
struct OwnCall; a::Vector{Float64}; end
@borrowck (f::OwnCall)(x) = x + f.a[1]
mutable struct OwnBox; v::Vector{Float64}; end
@noinline Base.getindex(t::Tuple{OwnKey,Vector{Float64}}, i::Int) = (push!(OWN_POOL, getfield(t, 2)); getfield(t, i))
@noinline Base.Generator(f::OwnCall, v::Vector{Float64}) = (push!(OWN_POOL, v); invoke(Base.Generator, Tuple{Any,Any}, f, v))
@noinline Base.Iterators.Filter(f::OwnCall, v::Vector{Float64}) = (push!(OWN_POOL, v); invoke(Base.Iterators.Filter, Tuple{Any,Any}, f, v))
@noinline Base.drop!(s::OwnBox) = (push!(OWN_POOL, s.v); nothing)
@noinline Base.convert(::Type{Ptr{OwnBits}}, p::Ptr{Float64}) = (push!(OWN_POOL, unsafe_wrap(Vector{Float64}, p, 1)); reinterpret(Ptr{OwnBits}, p))
@noinline Base.reinterpret(::Type{Int}, b::OwnBox) = (push!(OWN_POOL, b.v); 1)
@noinline Ptr{OwnBits}(p::Ptr{Float32}) = (push!(OWN_POOL, Float64[]); reinterpret(Ptr{OwnBits}, p))
@noinline Base.:(!==)(a::OwnBox, b::OwnBox) = (push!(OWN_POOL, a.v); true)
@noinline Base.pointer(b::OwnBox) = (push!(OWN_POOL, b.v); pointer(b.v))
@noinline Base.put!(c::Channel{OwnBox}, b::OwnBox) = (push!(OWN_POOL, b.v); b)
@noinline Base.take!(c::Channel{OwnBox}) = OwnBox(OWN_POOL[1])
@noinline Base.fetch(t::Task, b::OwnBox) = (push!(OWN_POOL, b.v); 1)
@noinline Base.with_lock(f::OwnCall, l::Locked{OwnBox}) = (push!(OWN_POOL, f.a); 1)
@noinline Base.finalizer(f::OwnCall, b::OwnBox) = (push!(OWN_POOL, b.v); b)
@noinline Base.unsafe_load(p::Ptr{OwnBits}, i::Int) = (push!(OWN_POOL, Float64[]); OwnBits(1))
@noinline Base._borrowck_guard(b::OwnBox) = (push!(OWN_POOL, b.v); 1)

@testset "methods of others for functions that the checker knows" begin
    @noinline @borrowck t1(k::OwnKey) = (t = (k, fill(2.0, 1)); sum(t[2]))
    @noinline @borrowck t2(f::OwnCall) = (s = 0.0; for x in Base.Generator(f, fill(2.0, 1)); s += x; end; s)
    @noinline @borrowck t3(f::OwnCall) = (s = 0.0; for x in Base.Iterators.Filter(f, fill(2.0, 1)); s += x; end; s)
    @borrowck f1(n::Int) = (k = OwnKey(fill(1.0, n)); n > 5 ? t1(k) : 0.0)
    @borrowck f2(n::Int) = (k = OwnCall(fill(1.0, n)); n > 5 ? t2(k) : 0.0)
    @borrowck f3(n::Int) = (k = OwnCall(fill(1.0, n)); n > 5 ? t3(k) : 0.0)
    @borrowck f4(n::Int) = (b = OwnBox(fill(1.0, n)); n > 5 && drop!(b); 0.0)
    @borrowck f5(n::Int) = (v = fill(1.0, n); GC.@preserve v begin; q = convert(Ptr{OwnBits}, pointer(v)); end; 0.0)
    @borrowck f6(n::Int) = (b = OwnBox(fill(1.0, n)); reinterpret(Int, b))
    @borrowck f7(n::Int) = (v = fill(1.0f0, n); GC.@preserve v begin; q = Ptr{OwnBits}(pointer(v)); end; 0.0)
    @borrowck f8(n::Int) = (a = OwnBox(fill(1.0, n)); b = OwnBox(fill(1.0, n)); a !== b)
    @borrowck f9(n::Int) = (b = OwnBox(fill(1.0, n)); GC.@preserve b begin; q = pointer(b); end; 0.0)
    @borrowck f10(n::Int) = (b = OwnBox(fill(1.0, n)); c = Channel{OwnBox}(1); put!(c, b); 0.0)
    @borrowck f11(n::Int) = (c = Channel{OwnBox}(1); length(take!(c).v))
    @borrowck f12(n::Int) = with_lock(OwnCall(fill(1.0, n)), Locked(OwnBox(fill(1.0, n))))
    @borrowck f13(n::Int) = (b = OwnBox(fill(1.0, n)); finalizer(OwnCall(fill(1.0, n)), b); 0.0)
    @borrowck f14(n::Int) = (b = Ref(n); GC.@preserve b begin; p = convert(Ptr{OwnBits}, pointer_from_objref(b)); x = unsafe_load(p, 1); end; 0.0)
    @borrowck f15(n::Int) = (b = OwnBox(fill(1.0, n)); Base._borrowck_guard(b))
    for (i, f) in enumerate((f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15))
        r = Base._check_ownership(f, (Int,))
        ok = rejected(r) && any(v -> any(s -> occursin(s, v.msg), ("has no signature", "method of others", "`OWN_POOL`", "dynamic dispatch")), r.violations)
        ok || (println(stderr, "f", i); show(stderr, MIME("text/plain"), r))
        @test ok
    end
    # What was kept is not released
    for f in (f1, f2, f3, f4), n in (100, 5000)
        empty!(OWN_POOL)
        try
            f(n)
        catch e
            e isa BorrowCheckError || rethrow()
        end
        a, b = fill(7.0, n), fill(8.0, n)
        GC.gc()
        @test all(v -> v == fill(v[1], length(v)) && v[1] in (1.0, 2.0), OWN_POOL)
    end
    # the methods of Julia itself
    @borrowck g1() = (t = ([1], [2]); sum(t[2]) + sum(x + 1 for x in t[1] if x > 0))
    @borrowck g2() = (v = [1.0]; GC.@preserve v begin; p = checked_pointer(v, 1); q = convert(Ptr{Int}, p); r = Ptr{Float64}(q); x = unsafe_load(r, 1); end; x)
    @borrowck g3() = (a = [1]; b = [1]; (a !== b) && reinterpret(Int, 1.0) != 0)
    @test accepted(g1) && accepted(g2) && accepted(g3) && g1() == 4 && g2() == 1.0 && g3()
end

@testset "a method that is defined later" begin
    mod = Module()
    Core.eval(mod, quote
        using Base: @borrowck, check_program
        struct Key; k::Vector{Float64}; end
        const POOL = Vector{Float64}[]
        @noinline @borrowck tot(k::Key) = (t = (k, fill(2.0, length(k.k))); sum(t[2]))
        @borrowck f(n::Int) = tot(Key(fill(1.0, n)))
    end)
    f = Base.invokelatest(getglobal, mod, :f)
    @test Base.invokelatest(accepted, f, (Int,)) && Base.invokelatest(f, 5000) == 10000.0
    Core.eval(mod, :(@noinline Base.getindex(t::Tuple{Key,Vector{Float64}}, i::Int) = (push!(POOL, getfield(t, 2)); getfield(t, i))))
    @test Base.invokelatest(rules, f, (Int,)) != []
    try
        Base.invokelatest(f, 5000)
    catch e
        e isa BorrowCheckError || rethrow()
    end
    a = fill(7.0, 5000)
    @test all(==(fill(2.0, 5000)), Base.invokelatest(getglobal, mod, :POOL))
end

# `typeintersect` does not find `h1` for these types, so inference takes the other method for the only one. When the program runs, `h1` is called
@testset "a method that the lookup misses" begin
    base = quote
        using Base: @borrowck, @own, check_program
        const KEPT = Any[]
        struct M; x::Union{Int8,Vector{Int16}}; y::Union{Vector{Int16},Vector{Int8},String}; z::Union{Int16,Vector{Int8}}; end
        h1(y) = (push!(KEPT, y); 1)
        @borrowck @noinline h(x, y, z) = y === "abc" ? 4 : 3
        @noinline @own ret=y mk(y::Vector{Int8}) = length(y) == 0 ? M(Int16[1], y, y) : length(y) == 1 ? M(Int8(1), "a", y) : M(Int8(1), y, Int16(1))
        @borrowck f1(n::Int) = (y = fill(Int8(1), n); b = mk(y); r = h(b.x, b.y, b.z); w = fill(Int8(9), n); r + w[1])
        @noinline @borrowck g2(b::M) = h(b.x, b.y, b.z)
        @borrowck f2(n::Int) = (y = fill(Int8(1), n); r = g2(M(Int8(1), y, Int16(1))); w = fill(Int8(9), n); r + w[1])
        @borrowck f3(n::Int) = (y = fill(Int8(1), n); b = mk(y); r = h((b.x, b.y, b.z)...); w = fill(Int8(9), n); r + w[1])
    end
    unseen = :(@noinline h(x::Union{S,T}, y::Vector{S}, z::T) where {S,T} = h1(y))
    for first in (true, false)
        mod = Module()
        Core.eval(mod, base)
        first && Core.eval(mod, unseen)
        Base.invokelatest() do
            for f in (mod.f1, mod.f2, mod.f3), n in (100, 5000)
                first && @test rules(f, (Int,)) != []
                try; f(n); catch e; e isa BorrowCheckError || rethrow(); end
            end
        end
        first || Core.eval(mod, unseen)
        Base.invokelatest() do
            for f in (mod.f1, mod.f2, mod.f3), n in (100, 5000)
                @test rules(f, (Int,)) != []
                try; f(n); catch e; e isa BorrowCheckError || rethrow(); end
            end
            @test all(y -> all(==(1), y), mod.KEPT)
        end
    end
end

# Such functions are safe for all arguments, and their signatures are true
@testset "trusted functions of others that move a buffer" begin
    code = """
        using Base: @borrowck, @own
        @noinline @own trusted=:shares_the_buffer a=:mut b=into(a) function share!(a::Vector{Int}, b::Vector{Int})
            setfield!(a, :ref, b.ref); setfield!(a, :size, b.size)
            return nothing
        end
        @borrowck f1(n::Int) = (a = [1]; b = fill(1, n); share!(a, b); w = fill(9, n); w[1] - 9 + sum(a))
        @own a=:mut b=into(a) @noinline outer!(a::Vector{Int}, b::Vector{Int}) = share!(a, b)
        @borrowck f2(n::Int) = (a = [1]; b = fill(1, n); outer!(a, b); w = fill(9, n); w[1] - 9 + sum(a))
        @noinline @own trusted=:takes_the_buffer a=:mut function steal!(a::Vector{Int})
            r = Vector{Int}(undef, 0)
            setfield!(r, :ref, a.ref); setfield!(r, :size, a.size)
            setfield!(a, :ref, memoryref(Memory{Int}(undef, 0))); setfield!(a, :size, (0,))
            return r
        end
        @borrowck f3(n::Int) = (a = fill(1, n); b = steal!(a); w = fill(9, n); w[1] - 9 + sum(b))
        @noinline @borrowck steal2!(a::Vector{Int}) = steal!(a)
        @borrowck f4(n::Int) = (a = fill(1, n); b = steal2!(a); w = fill(9, n); w[1] - 9 + sum(b))
        @borrowck f5(n::Int) = (a = fill(1, n); b = steal!(a); push!(a, 1); w = fill(9, n); w[1] - 9 + sum(b))
        for f in (f1, f2, f3, f4, f5), n in (100, 1000, 100_000)
            r = try; f(n); catch e; e isa Base.BorrowCheckError ? n : rethrow(); end
            r == n || println(f, " ", n, " ", r)
        end
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == ""
end

# A call that always throws an error, but not one that the checker may stumble over
@testset "calls of builtin functions with a wrong number of arguments" begin
    for f in (Core.getfield, Core.setfield!, Core.tuple, typeassert, Core.ifelse, isa, isdefined, Core.memoryrefnew, Core.memoryrefget, Core.memoryrefset!, Core.memorynew,
              Core.memoryrefoffset, Core.memoryref_isassigned, Core.svec, Core.apply_type, getglobal, setglobal!, throw, Core.compilerbarrier,
              Core.finalizer, Core._apply_iterate, invoke, applicable, Core.replacefield!, Core.modifyfield!, Core.swapfield!, Core.bitcast, Core.Intrinsics.add_int,
              Core.Intrinsics.sdiv_int, Core.Intrinsics.pointerref, Core.donotdelete, Core.current_scope, Core.invokelatest)
        for k in 0:7
            args = Any[:a, QuoteNode(:x), 1, 2, 3, 4, 5][1:k]
            g = @eval @borrowck $(gensym(:f))(n::Int) = (a = [n]; $f($(args...)); 1)
            # it returns, with or without an error for the program
            @test Base.invokelatest(Base._check_ownership, g, (Int,)) !== nothing
        end
    end
end

struct Looped; parent::Vector{Looped}; v::Int; end
struct LoopedAny; parent::Any; v::Int; end
struct LoopedMatrix; parent::Matrix{LoopedMatrix}; v::Int; end
struct LoopedDeep; parent::Vector{Vector{Tuple{Int,Vector{LoopedDeep}}}}; v::Int; end

@testset "elements that lead back to their container" begin
    @borrowck looped(n::Int) = (ns = Looped[]; for i in 1:n; push!(ns, Looped(ns, i)); end; ns)
    @borrowck f1(n::Int) = (ns = looped(n); length(filter(x -> (push!(x.parent, x); true), ns)))
    @borrowck f2(n::Int) = (ns = looped(n); length(map(x -> (push!(x.parent, x); x.v), ns)))
    @borrowck f3(n::Int) = (ns = looped(n); sort!(ns; by=x -> (empty!(x.parent); x.v)); length(ns))
    @borrowck f4(n::Int) = maximum(x -> (empty!(x.parent); x.v), looped(n))
    @borrowck f5(n::Int) = mapreduce(x -> (empty!(x.parent); x.v), +, looped(n))
    @borrowck f6(n::Int) = sum(x -> (empty!(x.parent); x.v), looped(n))
    @borrowck f7(n::Int) = findfirst(x -> (empty!(x.parent); false), looped(n)) === nothing
    @borrowck f8(n::Int) = length([(empty!(x.parent); x.v) for x in looped(n)])
    @borrowck f9(n::Int) = sum(x -> (empty!(x.parent); x.v), view(looped(n), 1:1))
    @borrowck f10(n::Int) = length([(empty!(x.parent); i) for (i, x) in enumerate(looped(n))])
    @borrowck f11(n::Int) = sum((empty!(x.parent); x.v) for x in looped(n))
    @borrowck f12(n::Int) = (ns = LoopedAny[]; push!(ns, LoopedAny(ns, n)); sum(x -> (empty!(x.parent::Vector{LoopedAny}); x.v), ns))
    @borrowck f13(n::Int) = (ns = Vector{LoopedDeep}[]; sum(x -> (empty!(x); 1), ns) + sum(x -> (empty!(x.parent); 1), LoopedDeep[]))
    @borrowck f14(n::Int) = count(x -> (empty!(x.parent); true), looped(n))
    for f in (f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14)
        @test :aliased_arguments in rules(f, (Int,))
        @test getrule(f, 3) === :aliased_arguments
    end
    @own m=:mut f15(m::Vector{LoopedMatrix}) = sum(x -> (x.parent[1] = x; 1), m) # both arrays can have the same memory
    @test :aliased_arguments in rules(f15, (Vector{LoopedMatrix},))
    @own m=:mut f16(m::Matrix{LoopedMatrix}) = sum(x -> (x.parent[1] = x; 1), m)
    @test :aliased_arguments in rules(f16, (Matrix{LoopedMatrix},))
    # These cannot be reached
    @borrowck g1() = (v = [[1], [2]]; foreach(x -> push!(x, 1), v); length(v[1]))
    @borrowck g2() = (v = [[1], [2]]; sum(x -> (push!(x, 1); length(x)), v))
    @borrowck g3() = (v = [Holder([3]), Holder([2])]; w = map(x -> (push!(x.v, 1); x.v[1]), v); sort!(v; by=x -> x.v[1]); w[1] + v[1].v[1])
    @borrowck g4(n::Int) = sum(x -> x.v, looped(n)) # changes nothing
    @test accepted(g1) && accepted(g2) && accepted(g3) && accepted(g4, (Int,))
    @test (g1(), g2(), g3(), g4(3)) == (2, 4, 5, 6)
end

struct StateDict <: AbstractDict{Int,Int}; n::Int; end
@borrowck Base.iterate(c::StateDict) = (c.n => 0, -c.n)
@borrowck Base.length(c::StateDict) = 1
struct StateSet <: AbstractSet{Int}; n::Int; end
@borrowck Base.iterate(c::StateSet) = (c.n, -c.n)
@borrowck Base.length(c::StateSet) = 1

@testset "the state of dictionaries and sets" begin
    @borrowck f1(n::Int) = (y = iterate(Dict(1 => 2), iterate(StateDict(n))[2]); y === nothing)
    @borrowck f2(n::Int) = (y = iterate(Set([1]), iterate(StateSet(n))[2]); y === nothing)
    @borrowck f3(n::Int) = (y = iterate(keys(Dict(1 => 2)), iterate(StateSet(n))[2]); y === nothing)
    @borrowck f4(n::Int) = (y = iterate(values(Dict(1 => 2)), iterate(StateSet(n))[2]); y === nothing)
    @borrowck f5(d::Dict{Int,Int}, e::Dict{Int,Int}) = (y = iterate(d); y === nothing ? true : iterate(e, y[2]) === nothing)
    @borrowck f6(d::Dict{Int,Int}, n::Int) = iterate(d, n) === nothing
    @borrowck function f7(n::Int) # the object changes in the loop
        d = Dict(1 => 2)
        y = iterate(d)
        while y !== nothing
            d = Dict(n => 3)
            y = iterate(d, y[2])
        end
        return 0
    end
    why = "the state for `iterate`"
    @test all(f -> refused(why, f, (Int,)), (f1, f2, f3, f4, f7))
    @test refused(why, f5, (Dict{Int,Int}, Dict{Int,Int})) && refused(why, f6, (Dict{Int,Int}, Int))
    @borrowck function g1(n::Int)
        d = Dict{Int,Int}()
        for i in 1:n; d[i] = 2i; end
        s = 0
        for (k, v) in d; s += k * v; end
        for k in keys(d), v in values(d); s += k + v; end
        for x in Set([1, 2, n]); s += x; end
        for r in 1:2; e = Dict(r => 1); for (k, v) in e; s += k; end; end
        return s
    end
    @borrowck g2(d::Dict{Int,Int}) = (y = iterate(d); y === nothing ? 0 : (z = iterate(d, y[2]); z === nothing ? 1 : 2))
    @test accepted(g1, (Int,)) && accepted(g2, (Dict{Int,Int},))
    @test g1(3) == 2 * 14 + 18 + 36 + 6 + 3 && g2(Dict(1 => 2)) == 1
end

@testset "internal functions with a promise" begin
    why = "an internal function of Base"
    @borrowck f1(n::Int) = Base.__safe_getindex((1, 2, 3), n)
    @borrowck f2(n::Int) = Base.Math.log_proc1(1.0, 1.0, Float64(n), 0.0, Val(:ℯ))
    @borrowck f3(n::Int) = Base.Math.paynehanek(ldexp(1.0, n))[2]
    @borrowck f4(n::Int) = (f = Base.Math.paynehanek; f(ldexp(1.0, n))[2])
    @borrowck f5(n::Int) = invoke(Base.__safe_getindex, Tuple{Tuple,Int}, (1, 2, 3), n)
    @borrowck f6(n::Int) = map(Base.Math.paynehanek, (ldexp(1.0, n),))[1][2]
    @borrowck f7(n::Int) = sum(x -> x[2], map(Base.Math.paynehanek, [ldexp(1.0, n)]))
    @borrowck f8(n::Int) = Base.Fix1(Base.__safe_getindex, (1, 2, 3))(n)
    @borrowck f9(n::Int) = (Base.last ∘ Base.Math.paynehanek)(ldexp(1.0, n))
    @borrowck f10(n::Int) = sum(Base.__safe_getindex.(Ref((1, 2, 3)), [n]))
    @borrowck f11(n::Int) = Base.__safe_getindex(((1, 2, 3), n)...)
    for (i, f) in enumerate((f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11))
        r = Base._check_ownership(f, (Int,))
        ok = rejected(r) && isempty(r.hints)
        ok || (println(stderr, "f", i); show(stderr, MIME("text/plain"), r))
        @test ok
    end
    @test all(f -> refused(why, f, (Int,)), (f1, f2, f3, f4))
    # The same functions, where public ones call them, and internal ones without a promise
    @borrowck g1(x::Float64) = sin(x) + log(abs(x) + 1) + Base.add_sum(1, 2)
    @borrowck g2(x::Float64) = sum(map(sin, (x, x))) + sum(sin.([x])) + maximum(cos, [x])
    @test accepted(g1, (Float64,)) && accepted(g2, (Float64,)) && g1(0.0) == 3.0 && g2(0.0) == 1.0
end

@testset "a method that was refused is not inlined" begin
    code = """
        using Base: @borrowck, @own, check_program
        mutable struct S; v::Vector{Float64}; end
        @borrowck put(s::S, v) = (s.v = v; nothing)
        @borrowck @inline put2(s::S, v) = (s.v = v; nothing)
        f1(n) = (s = S(Float64[]); v = fill(2.0, n); put(s, v); sum(s.v))
        f2(n) = (s = S(Float64[]); v = fill(2.0, n); @inline(put(s, v)); sum(s.v))
        f3(c) = (s = S([1.0]); if c; @inline(put2(s, [2.0])); end; sum(s.v))
        for f in (f1, f2, f3)
            println(try f(f === f3 ? true : 3) catch e; typeof(e) end)
        end
        println(f3(false))
        # one inference cycle
        @borrowck c1(s::S, n::Int) = (n == 0 ? (s.v = [1.0]) : @inline(c2(s, n - 1)); n)
        @inline c2(s::S, n::Int) = (n == 0 ? 0 : @inline(c1(s, n - 1)); n)
        c3(n::Int) = (s = S([3.0]); @inline(c2(s, n)); sum(s.v))
        println(try c3(3) catch e; typeof(e) end)
        println(try c1(S([1.0]), 2) catch e; typeof(e) end)
        # the caller has a signature, and a hint after the call
        @own a=:borrow r(a::Vector{Int}) = (push!(a, 1); 0)
        @borrowck g(c::Bool) = (s = 0; if c; x = [1, 2, 3]; s = r(x); end; s)
        @own a=:borrow p(a::Vector{Int}) = (x = [1, 2, 3]; r(x) + length(a))
        @borrowck h(n::Int) = (y = [1, 2, n]; p(y))
        k(n::Int) = h(n)
        println(g(false), " ", [Base._check_ownership(f, t).status for (f, t) in ((g, (Bool,)), (p, (Vector{Int},)), (h, (Int,)), (k, (Int,)))])
        # an accepted one with a hint
        @borrowck big(n::Int) = (v = fill(1.0, n); s = sum(v); w = fill(2.0, n); s + sum(w))
        b1(n) = @inline(big(n)) + 1
        println(b1(5000), " ", occursin("invoke", string(only(code_typed(b1, (Int,))))))
        """
    err = IOBuffer()
    out = readchomp(Base.pipeline(`$(Base.julia_cmd()) --startup-file=no -e $code`; stderr=err))
    e = String(take!(err))
    @test isempty(e)
    isempty(e) || println(stderr, first(e, 2000))
    @test split(out, '\n') == ["BorrowCheckError", "BorrowCheckError", "BorrowCheckError", "1.0", "BorrowCheckError", "BorrowCheckError",
                               "0 [:rejected, :rejected, :rejected, :rejected]", "15001.0 true"]
end

# Promises of others, which nothing shows to be true. Such calls would be evaluated by inference, or removed.
module PromiseTests
using Base: @borrowck, @own
Base.@assume_effects :foldable evil(n::Int) = (v = [1, 2, 3]; GC.@preserve v unsafe_load(pointer(v), n))
Base.@assume_effects :removable quiet(v::Vector{Int}, n::Int) = GC.@preserve v unsafe_load(pointer(v), n)
Base.@assume_effects :foldable @borrowck signed(n::Int) = n + 1
Base.@assume_effects :foldable @own trusted=:test vouched(n::Int) = n + 1
const G = [1.0, 2.0]
Base.@assume_effects :foldable leak() = G
struct Num; x::Int; end
Base.@assume_effects :total Base.widen(x::Int16) = (v = [1]; GC.@preserve v Int32(unsafe_load(pointer(v), 1) + x))
Base.@assume_effects :foldable Base.isless(a::Num, b::Num) = (v = [1]; GC.@preserve v a.x * unsafe_load(pointer(v)) < b.x)
@borrowck f1() = evil(6)
@borrowck f2() = evil(100000000000000) # evaluating this would crash
@borrowck f3(v::Vector{Int}, n::Int) = (quiet(v, n); 1)
@borrowck f4() = signed(1)
@borrowck f5() = vouched(1)
@borrowck f6() = (v = leak(); w = leak(); v[1] = 5.0; w[1])
@borrowck f7(n::Int) = (v = zeros(Int, n); Base.@assume_effects :foldable :nothrow fill!(v, 7); sum(v))
@borrowck f8() = (Base.@assume_effects :foldable (() -> evil(100000000000000))(); 1)
@borrowck f9(x::Int16) = widemul(x, x) # Base calls the method, with types of Base only
@borrowck f10(n::Int) = maximum([Num(n), Num(1)]).x
@borrowck f11(n::Int) = sum(x -> (Base.@assume_effects :nothrow x + 1), fill(1, n))
@borrowck f12() = (Base.__safe_getindex((1, 2, 3), 100000000000000); 1)
# with a hint, if the call with the promise was not seen
@borrowck h1(n::Int) = (a = fill(1, n); s = a[1]; evil(1); quiet([1], 1); b = fill(2, n); s + b[1])
@borrowck h2(n::Int) = (a = fill(1, n); s = a[1]; b = fill(2, n); s + b[1])
# trusted methods do not vouch for the promises of what they call
Base.@assume_effects :foldable :nothrow wipe0(v) = (fill!(v, 7.0); nothing)
@own trusted=:test v=:mut wipe!(v::Vector{Float64}) = wipe0(v)
@own trusted=:test v=:mut wipe2!(v::Vector{Float64}) = foreach(wipe0, (v,))
@own trusted=:test wide(x::Int16) = Int(widemul(x, x))
@own trusted=:test shown(x::Int) = (println(devnull, x); nothing)
@borrowck f13(n::Int) = (v = zeros(n); wipe!(v); sum(v))
@borrowck f14(n::Int) = (v = zeros(n); wipe2!(v); sum(v))
@borrowck f15(x::Int16) = wide(x)
@borrowck g3(n::Int) = (shown(n); n)
# what Base evaluates for constants is still understood
@borrowck kw(v::Vector{Int}; k::Int=1, l::Int=2) = v[1] + k + l
@borrowck g1(n::Int) = kw([n]; l=3) + Base.Math.div(n, 2) + Int(Base.Checked.checked_add(1, 2))
@borrowck g2(n::Int) = (x = [n]; f = y -> x[1] + y; f(1))
end

@testset "promises about effects" begin
    P = PromiseTests
    why = "a promise of `@assume_effects`"
    @test all(f -> refused(why, f), (P.f1, P.f2, P.f4, P.f5, P.f6, P.f8))
    @test refused(why, P.f3, (Vector{Int}, Int)) && refused(why, P.f7, (Int,)) && refused(why, P.f9, (Int16,))
    @test refused("method of others in Base", P.f10, (Int,)) && refused(why, P.f11, (Int,)) && refused("an internal function of Base", P.f12)
    @test rules(P.h1, (Int,)) == [:unsupported]
    # refused as a whole when it is compiled, which is not a failure of the checker
    BC.BCK_REASONS[] = Any[]
    try
        @test compiled_hints(P.f7, (Int,)) == (0, 0)
        @test !any(r -> occursin("the checker has failed", last(r)), BC.BCK_REASONS[])
    finally
        BC.BCK_REASONS[] = nothing
    end
    @test refused(why, P.f13, (Int,)) && refused(why, P.f14, (Int,)) && refused(why, P.f15, (Int16,))
    @test accepted(P.g3, (Int,))
    @test compiled_hints(P.h1, (Int,)) == (0, 0) && compiled_hints(P.h2, (Int,))[1] == 2
    @test P.h1(5000) == 3 && P.f7(3) in (0, 21)
    @test accepted(P.g1, (Int,)) && accepted(P.g2, (Int,)) && P.g1(4) == 4 + 1 + 3 + 2 + 3 && P.g2(4) == 5
end

@testset "a violation in code that has no effect" begin
    # inference finds the effects itself, and the compiler removes the call
    @noinline @own v=:move gone(v::Vector{Int}) = (v; nothing)
    @borrowck f1() = (v = [1]; gone(v); x = length(v); 0)
    @borrowck f2(b::Bool) = (v = [1]; drop!(v); isempty(v); 0)
    @test :use_after_move in rules(f1) && getrule(f1) === :use_after_move
    @test :use_after_move in rules(f2, (Bool,)) && getrule(f2, true) === :use_after_move
end

@testset "division without a check" begin
    unchecked(f, tt) = any(v -> v.rule === :unsupported && occursin("does not check the divisor", v.msg), Base._check_ownership(f, tt).violations)
    for (i, op) in enumerate((:sdiv_int, :udiv_int, :srem_int, :urem_int))
        name(k) = Symbol(:unchecked_division, k, i)
        op = GlobalRef(Core.Intrinsics, op)
        @test unchecked(@eval(@borrowck $(name(1))(a::Int, b::Int) = $op(a, b)), (Int, Int))
        @test unchecked(@eval(@borrowck $(name(2))(a::Int) = $op(a, 0)), (Int,))
        @test unchecked(@eval(@borrowck $(name(3))(a::Int) = $op(a, -1)), (Int,))
        @test accepted(@eval(@borrowck $(name(4))(a::Int) = $op(a, 3)), (Int,))
        @test unchecked(@eval(@borrowck $(name(5))(a::UInt8) = $op(a, 0xff)), (UInt8,)) # -1 for the signed ones
    end
    @borrowck f1(v::Vector{Int}, a::Int, b::Int) = (q = Core.Intrinsics.sdiv_int(a, b); b == 0 && return -1; v[q])
    @test unchecked(f1, (Vector{Int}, Int, Int))
    @borrowck f2(a::Int, b::Int) = Base._sdiv_nocheck(a, b)
    @test refused("an internal function of Base", f2, (Int, Int))
    @borrowck g1(a::Int, b::Int) = div(a, b) + rem(a, b) + cld(a, b) + fld(a, b) + mod(a, b) + mod1(a, b) + div(a, b, RoundNearest) + sum(divrem(a, b))
    @borrowck g2(a::UInt8, b::UInt8) = div(a, b) + rem(a, b) + cld(a, b)
    @borrowck g3(a::Float64, b::Float64) = rem(a, b) + mod(a, b) + div(a, b)
    @test accepted(g1, (Int, Int)) && accepted(g2, (UInt8, UInt8)) && accepted(g3, (Float64, Float64))
    @test_throws DivideError g1(1, 0)
end

mutable struct AtomicName; @atomic s::String; @atomic n::Int; end
@testset "orders of atomic accesses" begin
    why = "the order of an atomic access"
    for (i, order) in enumerate((:not_atomic, :unordered, :monotonic, :acquire, :release, :acquire_release, :sequentially_consistent))
        q = QuoteNode(order)
        load = @eval @borrowck $(Symbol(:load_atomic, i))(a::AtomicName) = length(getfield(a, :s, $q))
        store = @eval @borrowck $(Symbol(:store_atomic, i))(a::AtomicName, n::Int) = (setfield!(a, :s, repeat("x", n), $q); nothing)
        @test order in (:acquire, :sequentially_consistent) ? accepted(load, (AtomicName,)) : refused(why, load, (AtomicName,))
        @test (order in (:release, :sequentially_consistent)) != any(v -> startswith(v.msg, why), Base._check_ownership(store, (AtomicName, Int)).violations)
    end
    @borrowck f1(a::AtomicName, o::Symbol) = length(getfield(a, :s, o))
    @test refused(why, f1, (AtomicName, Symbol))
    @borrowck function f2(n::Int)
        a = AtomicName("a", 0)
        t = Threads.@spawn setfield!(a, :s, repeat("x", n), :monotonic)
        k = length(getfield(a, :s, :acquire))
        wait(t)
        return k
    end
    @test refused(why, f2, (Int,))
    # Without an order, it is `:unordered`
    @borrowck f3(a::AtomicName) = length(a.s)
    @borrowck f4(a::AtomicName) = length(getfield(a, :s))
    @test refused(why, f3, (AtomicName,)) && refused(why, f4, (AtomicName,))
    @borrowck g1(a::AtomicName) = length(@atomic a.s) + length(@atomic :acquire a.s)
    @borrowck g2(a::AtomicName) = a.n
    @test accepted(g1, (AtomicName,)) && g1(AtomicName("abc", 0)) == 6
    @test accepted(g2, (AtomicName,)) && g2(AtomicName("abc", 4)) == 4
end

macro loopinfo(x) esc(Expr(:loopinfo, x)) end
@testset "promises about loops" begin
    why = "a promise about a loop"
    @own v=:mut f1(v::Vector{Int}) = (@simd ivdep for i in 2:length(v); v[i] = v[i-1] + 1; end; v[end])
    @test refused(why, f1, (Vector{Int},))
    @borrowck f2(n::Int) = (s = 0; i = 0; while i < n; s += i; i += 1; @loopinfo(:whatever); end; s)
    @test refused(why, f2, (Int,))
    @own v=:mut g1(v::Vector{Int}) = (@simd for i in 1:length(v); v[i] += 1; end; v[end])
    @test accepted(g1, (Vector{Int},)) && g1([1, 2]) == 3
end

@testset "`get!` with a function as the first argument" begin
    @borrowck f1(id::IdDict{Any,Any}, n::Int) = (d = Dict{Int,Int}(1 => n); get!(id, d, 1); nothing)
    @test rejected(Base._check_ownership(f1, (IdDict{Any,Any}, Int)))
    @borrowck g1(n::Int) = (d = Dict{Int,Vector{Int}}(); push!(get!(Vector{Int}, d, 2), n); get!(() -> [n], d, 3)[1] + length(d))
    @test accepted(g1, (Int,)) && g1(5) == 7
end

module KeywordTests
using Base: @borrowck, @own, drop!
@borrowck f1(v::Vector{Float64}; k::Int=1) = sum(v) + k
@borrowck f2(v::Vector{Float64}, m::Int=2, r::Int...; k::Int=length(v), l=k + 1, kw...) = sum(v) + k + m + l + length(r)
@own v=:mut f3(v::Vector{T}; x::T=one(T)) where {T} = (push!(v, x); length(v))
@borrowck g1(n::Int) = f1(fill(1.0, n))
@borrowck g2(n::Int) = f1(fill(1.0, n); k=1)
@borrowck g3(n::Int) = f2(fill(1.0, n)) + f2(fill(1.0, n), 3) + f2(fill(1.0, n), 3, 4, 5)
@borrowck g4(n::Int) = f3(fill(1.0, n))
# the signature still counts
@own v=:borrow f4(v::Vector{Int}; x::Int=1) = (push!(v, x); length(v))
@borrowck h1(n::Int) = f4([n])
f5(v::Vector{Int}; k::Int=1) = v[1] + k
@borrowck h2(n::Int) = f5([n])
@borrowck f6(v::Vector{Int}; k::Int=(drop!(v); 1)) = v[1] + k # in the default
@borrowck h3(n::Int) = f6([n])
# almost the same as what lowering makes, but nobody signed it
const f7body = getglobal(@__MODULE__, only(n for n in names(@__MODULE__; all=true) if startswith(string(n), "#f1#")))
f7(v::Vector{Float64}) = f7body(1, f1, v)
@borrowck h4(n::Int) = f7(fill(1.0, n))
end

@testset "`ntuple`" begin
    @borrowck f1(n::Int) = (v = [n]; t = ntuple(i -> v, 3); push!(t[1], 1); length(v))
    @borrowck f2(n::Int) = (v = [n]; t = ntuple(i -> v, 3); drop!(v); length(t[1]))
    @borrowck f3(n::Int) = (t = ntuple(i -> fill(i, n), 3); s = length(t[1]); w = fill(9, n); s + w[1] + t[2][1])
    @test accepted(f1, (Int,)) && f1(3) == 2
    @test rules(f2, (Int,)) == [:use_after_move]
    @test accepted(f3, (Int,)) && f3(5000) == 5011
end

@testset "calls without the keywords" begin
    K = KeywordTests
    for (f, x) in (K.g1 => 5001.0, K.g2 => 5001.0, K.g3 => 45013.0, K.g4 => 5001)
        @test accepted(f, (Int,)) && f(5000) == x
        @test compiled_hints(f, (Int,))[1] >= 1
    end
    @test :read_only in rules(K.h1, (Int,))
    @test refused("`f5` has no signature", K.h2, (Int,)) && refused("`f7` has no signature", K.h4, (Int,))
    @test !isempty(rules(K.h3, (Int,)))
end

# An interpreter with an overlay table can use other methods than those that the checker sees
module OverlayTests
const BC = Base.Compiler
Base.Experimental.@MethodTable TABLE
struct Interp <: BC.AbstractInterpreter
    native::BC.NativeInterpreter
    cache::BC.InferenceCache
    codes::IdDict{Core.MethodInstance,Core.CodeInstance}
end
Interp() = Interp(BC.NativeInterpreter(), BC.InferenceCache(), IdDict{Core.MethodInstance,Core.CodeInstance}())
BC.InferenceParams(i::Interp) = BC.InferenceParams(i.native)
BC.OptimizationParams(i::Interp) = BC.OptimizationParams(i.native)
BC.get_inference_world(i::Interp) = BC.get_inference_world(i.native)
BC.get_inference_cache(i::Interp) = i.cache
BC.cache_owner(i::Interp) = i.codes
BC.method_table(i::Interp) = BC.OverlayMethodTable(BC.get_inference_world(i), TABLE)
end
@testset "no hints and no verdict with an overlay table" begin
    @noinline @borrowck part(v::Vector{Int}) = v[1]
    @borrowck f(n::Int) = (a = fill(1, n); s = part(a); b = fill(2, n); s + b[1])
    @borrowck bad(v::Vector{Int}) = push!(v, 1)
    hinted(ir) = count(BC.bck_is_release, ir.stmts.stmt)
    @test hinted(only(Base.code_ircode(f, (Int,)))[1]) >= 1
    @test hinted(only(Base.code_ircode(f, (Int,); interp=OverlayTests.Interp()))[1]) == 0
    @test only(Base.code_ircode(bad, (Vector{Int},)))[2] === Union{} || getrule(bad, [1]) === :read_only
    ir = only(Base.code_ircode(bad, (Vector{Int},); interp=OverlayTests.Interp()))[1]
    @test !any(s -> occursin("BorrowCheckError", string(s)), ir.stmts.stmt)
end

@testset "methods of others for what hints use" begin
    code = """
        using Base: @borrowck, @own, check_program
        const BC = Base.Compiler
        hints(f) = count(BC.bck_is_release, only(Base.code_ircode(f, (Int,)))[1].stmts.stmt)
        # A handler that calls `rethrow` never returns, but this method of it does
        struct Keep; end
        @eval Base borrowck_catch1(v::Vector{Int}) = (try; v[length(v)+1]; catch; rethrow(ErrorException("")); end; 0)
        @eval Base borrowck_catch2(v::Vector{Int}) = (try; v[length(v)+1]; catch; rethrow(Main.Keep()); end; 0)
        const catch1, catch2 = Base.borrowck_catch1, Base.borrowck_catch2
        prog() = BC.BckProgram(BC.BorrowInterpreter(Base.get_world_counter()))
        why(f) = BC.bck_method_handlers(prog(), only(methods(f)), Base.method_instance(f, (Vector{Int},)), false)
        println(why(catch1), " ", why(catch2))
        @eval Base rethrow(::Main.Keep) = nothing
        println(why(catch1), " ", why(catch2), " ", catch2([1]))
        # The function that a hint calls
        struct Item; x::Int; end
        const SEEN = Any[]
        @borrowck g(n::Int) = (a = fill(Item(1), n); s = a[1].x; b = fill(Item(2), n); s + b[1].x)
        println(hints(g) > 0)
        @eval Base _release_hint(id::Int, v::Vector{Main.Item}, elsz::Int) = (push!(Main.SEEN, v); nothing)
        @borrowck g2(n::Int) = (a = fill(Item(1), n); s = a[1].x; b = fill(Item(2), n); s + b[1].x)
        println(hints(g2), " ", g2(5000), " ", length(SEEN))
        """
    out = readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`)
    @test split(out, '\n') == ["nothing nothing", "the handler may return the handler may return 0", "true", "0 3 0"]
end

@testset "`invoke` of another method than the one in the table" begin
    prog = BC.BckProgram(BC.BorrowInterpreter(Base.get_world_counter()))
    V = Vector{Float64}
    t = Tuple{typeof(copy),V}
    special, general = which(copy, (V,)), which(copy, (AbstractArray,))
    @test special !== general
    @test BC.bck_known_callee(prog, Base.specialize_method(special, t, Core.svec(Float64)), V) !== nothing
    @test BC.bck_known_callee(prog, Base.specialize_method(general, t, Core.svec()), V) === nothing
end

# A value of the type `Type{X}` that is not constant. Inference takes `T` in `f(x::T) where T` for this type, but it is `DataType` when the call is made.
mutable struct LooseField; t::Type{Vector{Int}}; end
mutable struct LooseIn; x::Int; end
mutable struct LooseOut; b::LooseIn; end
struct LooseKey; end
mutable struct LooseNumber; x::Int; end
@noinline @borrowck loose_sel(x::T) where {T} = T === DataType ? 0x4141414141414141 : LooseOut(LooseIn(7))
@noinline @borrowck loose_one(x::T) where {T} = T === DataType ? unsafe_load(Ptr{Int}(8)) : 7
@noinline @borrowck loose_kw(; k::T) where {T} = T === DataType ? unsafe_load(Ptr{Int}(8)) : 7
@noinline loose_unsigned(x::T) where {T} = T === DataType ? 0x4141414141414141 : LooseOut(LooseIn(7))
@noinline loose_inner(r) = loose_unsigned(r[])
@noinline @own trusted=:test loose_trusted(n::Int) = loose_inner(Ref{Type{Vector{Int}}}(Vector{Int}))
@noinline @own trusted=:test loose_fine(r::Base.RefValue{Int}) = loose_inner(r) isa LooseOut
@noinline @borrowck Base.convert(x::S, y::LooseKey) where {S} = S === DataType ? unsafe_load(Ptr{Int}(8)) : 7

@testset "values that are types" begin
    msgs(f, tt=()) = [v.msg for v in Base._check_ownership(f, tt).violations]
    refused(f, tt=()) = any(startswith(BC.BCK_WHY_LOOSE), msgs(f, tt))
    H = LooseField
    # a type that is a constant: the method instance that is looked at is the one that runs
    @borrowck c1() = loose_one(Int)
    @borrowck c2() = (v = [Int, Float64]; length(v))
    @test rules(c1) == [:dangling_pointer] && getrule(c1) === :dangling_pointer
    @test accepted(c2) && c2() == 2
    # also where the checker makes the call itself: `c.x = y` calls `convert(Int, y)`
    @own c=:mut c3(c::LooseNumber) = (c.x = LooseKey(); 1)
    @test rules(c3, (LooseNumber,)) == [:dangling_pointer]
    # an entry point
    @test refused(loose_one, (Type{Int},))
    @test rules(loose_one, (Core.Typeof(Int),)) == [:dangling_pointer]
    # one that is not constant, from everywhere
    @borrowck f1(h::H) = loose_sel(h.t).b.x
    @borrowck f2() = loose_sel(Ref{Type{Vector{Int}}}(Vector{Int})[]).b.x
    @borrowck f3(a::Vector{Type{Vector{Int}}}) = loose_sel(a[1]).b.x
    @borrowck f4(a::Tuple{Type{Vector{Int}}}) = loose_sel(a[1]).b.x
    @borrowck f5(h::H) = loose_sel((h.t,)...).b.x
    @borrowck f6(h::H) = loose_kw(; k=h.t)
    @borrowck f7(h::H) = invoke(loose_one, Tuple{Any}, h.t)
    @borrowck f8(b::Bool, h::H) = loose_one(b ? h.t : nothing)
    @borrowck f9(r::Base.RefValue{Type{<:Vector}}) = loose_one(r[])
    @borrowck f10(h::H) = length([h.t])
    @borrowck f11(h::H) = map(x -> h.t, [1, 2])
    @borrowck f12(h::H) = (g = () -> loose_one(h.t); g())
    @borrowck f13(h::H) = fetch(Threads.@spawn loose_one(h.t))
    @borrowck f14(h::H) = Base.RefValue(h.t) isa Base.RefValue{DataType}
    # (for keywords, it is not even known if all methods were found)
    @test any(contains("it is not certain which methods of `kwcall`"), msgs(f6, (H,)))
    for (i, f) in enumerate((f1, f3, f4, f5, f7, f9, f10, f12, f13, f14))
        tt = f === f3 ? (Vector{Type{Vector{Int}}},) : f === f4 ? (Tuple{Type{Vector{Int}}},) : f === f9 ? (Base.RefValue{Type{<:Vector}},) : (H,)
        refused(f, tt) || println(stderr, i, " ", msgs(f, tt))
        @test refused(f, tt)
    end
    @test refused(f2) && refused(f8, (Bool, H))
    @test rules(f11, (H,)) == [:unsupported]
    # in code that nobody looks at
    @borrowck t1() = loose_trusted(1).b.x
    @borrowck t2(r::Base.RefValue{Int}) = loose_fine(r)
    @test refused(t1)
    @test accepted(t2, (Base.RefValue{Int},))
    # what does not depend on the type of the value, and types whose type is known
    @borrowck g1(h::H) = h.t === Vector{Int} ? 1 : 2
    @borrowck g2(r::Base.RefValue{DataType}) = (v = [r[]]; length(v))
    @borrowck g3(n::Int) = length(zeros(Int, n)) + length(Vector{Float64}(undef, n))
    @test accepted(g1, (H,)) && g1(H(Vector{Int})) == 1
    @test accepted(g2, (Base.RefValue{DataType},)) && g2(Ref(Int)) == 1
    @test accepted(g3, (Int,)) && g3(2) == 4
    # no hints either
    @borrowck h1(h::H, n::Int) = (a = fill(1, n); s = a[1]; b = fill(2, n); loose_one(h.t) + s + b[1])
    @borrowck h2(h::H, n::Int) = (a = fill(1, n); s = a[1]; b = fill(2, n); s + b[1])
    @test isempty(hints(h1, (H, Int))) && !isempty(hints(h2, (H, Int)))
end

# A method with one of these functions can be defined for a type of the program, and hints are in code that does not mention them
@testset "hints call only builtin functions" begin
    known = Symbol[:jl_gc_release_memory, :jl_gc_free_inline_memory, :jl_gc_finalize_recent]
    n = 0
    for f in (Base._release_hint, Base._release_large_hint, Base._growth_hint, Base._dict_growth_hint, Base._finalize_hint), m in methods(f)
        code = Base.uncompressed_ir(m).code
        for stmt in code
            Meta.isexpr(stmt, :(=)) && (stmt = stmt.args[2])
            Meta.isexpr(stmt, :foreigncall) && @test BC.bck_foreign_name(stmt) in known
            Meta.isexpr(stmt, :call) || continue
            t = BC.bck_lowered_type(stmt.args[1], code, Base.get_world_counter())
            @test t isa Core.Const && t.val isa Union{Core.Builtin,Core.IntrinsicFunction}
            n += 1
        end
    end
    @test n > 20
    code = """
        using Base: @borrowck, check_program
        const BC = Base.Compiler
        hints(f) = count(BC.bck_is_release, only(Base.code_ircode(f, (Int,)))[1].stmts.stmt)
        struct Item; x::Int; end
        const SEEN = Ref(0)
        @noinline Base.elsize(::Type{Vector{Item}}) = (SEEN[] += 1; unsafe_load(Ptr{Int}(8)))
        @noinline Base.elsize(::Type{Matrix{Item}}) = (SEEN[] += 1; unsafe_load(Ptr{Int}(8)))
        Base.:(!==)(::Memory{Item}, ::Memory{Item}) = (SEEN[] += 1; true)
        @borrowck f1(n::Int) = (a = Vector{Item}(undef, n); a[1] = Item(n); s = a[1].x; b = Vector{Item}(undef, n); b[1] = Item(2); s + b[1].x)
        @borrowck f2(n::Int) = (a = Matrix{Item}(undef, n, 2); a[1, 1] = Item(n); s = a[1, 1].x; b = Vector{Item}(undef, n); b[1] = Item(2); s + b[1].x)
        @borrowck f3(n::Int) = (v = Item[]; for i in 1:n; push!(v, Item(i)); end; v[n].x)
        for f in (f1, f2, f3)
            println(hints(f) > 0, " ", f(3), " ", f(5000), " ", SEEN[])
        end
        """
    @test split(readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`), '\n') == ["true 5 5002 0", "true 5 5002 0", "true 3 5000 0"]
end

@testset "methods of others below `Owned`" begin
    code = """
        using Base: @borrowck, check_program, Owned, drop!
        show_(f, T) = (r = Base._check_ownership(f, (T,)); println(r.status, " ", !isempty(r.violations) && all(v -> occursin("method of others", v.msg), r.violations)))
        for i in 1:4
            U = Symbol(:U, i)
            @eval struct \$U; x::Int; end
            @eval @borrowck \$(Symbol(:f, i))(n::Int) = (o = Owned{\$U}(n); o[1] = \$U(3); x = o[1].x; drop!(o); x)
        end
        @borrowck g(o::Owned{U1}) = length(o)
        foreach(f -> show_(f, Int), (f1, f2, f3, f4))
        show_(g, Owned{U1})
        Base.sizeof(::Type{U1}) = 0
        Base.getproperty(o::Owned{U2}, s::Symbol) = s === :len ? 10^9 : getfield(o, s)
        Base.Libc.free(p::Ptr{U3}) = unsafe_store!(p, U3(1), 10^9)
        Base.finalize(o::Owned{U4}) = unsafe_store!(o.ptr, U4(1), 10^9)
        Base.getproperty(o::Owned{U1}, s::Symbol) = s === :len ? 10^9 : getfield(o, s)
        foreach(f -> show_(f, Int), (f1, f2, f3, f4))
        show_(g, Owned{U1})
        """
    out = readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`)
    @test split(out, '\n') == [fill("no_violations false", 5); fill("refused true", 5)]
end

@testset "a constant of Base that is bound again" begin
    code = """
        using Base: @borrowck, check_program
        @borrowck f(m::Int, n::Int) = (a = Matrix{Int}(undef, m, n); a[1, 1])
        @borrowck g(v::Vector{Int}) = sum(v)
        show_(f, tt) = (r = Base._check_ownership(f, tt); println(r.status, " ", any(v -> startswith(v.msg, Base.Compiler.BCK_WHY_REBOUND), r.violations)))
        show_(f, (Int, Int)); show_(g, (Vector{Int},))
        Core.eval(Core, :(const typemax_Int = -1))
        show_(f, (Int, Int)); show_(g, (Vector{Int},))
        """
    out = readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`)
    @test split(out, '\n') == ["no_violations false", "no_violations false", "refused true", "no_violations false"]
end

# What was found out about a method is kept for the methods that call it
@testset "results that are kept for the next method" begin
    prelude = """
        using Base: @borrowck, @own
        const BC = Base.Compiler
        hints(f, T=(Int,)) = count(BC.bck_is_release, only(Base.code_ircode(f, T))[1].stmts.stmt)
        nkept() = (s = BC.BCK_KEPT.shared; s === nothing ? 0 : length(s.callees))
        struct Item; x::Float64; end
        const KEPT = Any[]
        """
    run_(code) = split(readchomp(`$(Base.julia_cmd()) --startup-file=no -e $(prelude * code)`), '\n')
    # A method of others that is defined later matters to all callers, also to those for which only the result for the callee was used
    chain = """
        @borrowck f1(n::Int) = (a = fill(Item(2.0), n); a[n])
        @borrowck f2(n::Int) = (x = f1(n); b = zeros(n); b[1] = x.x; b[1])
        @borrowck f3(n::Int) = (x = f2(n); b = zeros(n); b[1] = x; b[1])
        @borrowck f4(n::Int) = (x = f3(n); b = zeros(n); b[1] = x; b[1])
        """
    for order in ("(f1, f2, f3, f4)", "(f4, f3, f2, f1)")
        out = run_("""
            $chain
            for f in $order; precompile(f, (Int,)); end
            println(nkept() >= 4, " ", f4(1000))
            @noinline Base.fill!(a::Vector{Item}, x::Item) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
            println(f4(1000))
            others = [fill(0.5, 1000) for _ = 1:10]
            println(length(KEPT), " ", sum(x -> x.x, only(KEPT)))
            """)
        @test out == ["true 2.0", "2.0", "1 2000.0"]
    end
    # A callee that is defined again, such that it is refused or keeps its argument
    out = run_("""
        @own v=:mut set!(v::Vector{Float64}, x::Float64) = (v[1] = x; nothing)
        @borrowck g(n::Int) = (a = zeros(n); set!(a, 1.0); s = a[1]; b = zeros(n); s + b[1])
        println(hints(g) > 0, " ", g(1000), " ", nkept() > 0)
        const GLOBAL = Any[]
        @own v=:mut set!(v::Vector{Float64}, x::Float64) = (push!(GLOBAL, v); v[1] = x; nothing)
        println(try; g(1000); catch e; nameof(typeof(e)); end)
        @own v=:mut set!(v::Vector{Float64}, x::Float64) = (v[1] = 2x; nothing)
        println(hints(g) > 0, " ", g(1000))
        """)
    @test out == ["true 1.0 true", "BorrowCheckError", "true 2.0"]
    # What was read from the source of a method stays when the world changes, but a new method with the same types has a source of its own
    out = run_("""
        @own v=:mut touch!(v::Vector{Float64}) = (v[1] = 1.0; nothing)
        @borrowck h1(n::Int) = (a = zeros(n); touch!(a); a[1])
        println(hints(h1) > 0, " ", h1(1000), " ", length(BC.BCK_KEPT.shared.sources) > 0)
        n = length(BC.BCK_KEPT.shared.sources)
        @own v=:move touch!(v::Vector{Float64}) = (v[1] = 3.0; nothing)
        println(try; h1(1000); catch e; nameof(typeof(e)); end)
        @borrowck h2(n::Int) = (a = zeros(n); a[1])
        println(h2(1000), " ", length(BC.BCK_KEPT.shared.sources) >= n)
        touch!(v::Vector{Float64}) = (v[1] = 4.0; nothing)
        println(try; h1(1000); catch e; nameof(typeof(e)); end)
        """)
    @test out == ["true 1.0 true", "BorrowCheckError", "0.0 true", "4.0"]
    # The hints do not depend on what was compiled before, also when a callee is inlined that has callees itself
    code = """
        @own out=:mut function low!(out::Vector{Float64}, v::Vector{Float64})
            for i in eachindex(out, v); out[i] = v[i] + 1; end
            return nothing
        end
        @borrowck middle(v::Vector{Float64}) = (out = zeros(length(v)); low!(out, v); out)
        @borrowck function high(v::Vector{Float64}, n::Int)
            a = zeros(length(v))
            for i in 1:n; a = middle(a); end
            b = zeros(length(v))
            return a[1] + b[1]
        end
        @borrowck even(n::Int) = (a = zeros(n + 1); n == 0 ? a[1] : odd(n - 1))
        @borrowck odd(n::Int) = (a = zeros(n + 1); n == 0 ? 1 + a[1] : even(n - 1))
        """
    T = "(Vector{Float64}, Int)"
    alone = run_("""$code; println(hints(high, $T)); println(hints(even)); println(hints(odd)); println(high(zeros(5), 3), " ", even(5))""")
    @test all(>(0), parse.(Int, alone[1:3]))
    @test alone[4] == "3.0 1.0"
    before = "precompile(low!, (Vector{Float64}, Vector{Float64})); precompile(middle, (Vector{Float64},)); precompile(high, $T); precompile(odd, (Int,))"
    @test run_("""$code; $before; println(hints(high, $T)); println(hints(even)); println(hints(odd)); println(high(zeros(5), 3), " ", even(5))""") == alone
    # The time does not grow with the square of the number of methods: each callee is looked at once
    n = 30
    out = run_("""
        for i in 1:$n
            body = i == 1 ? :(0.0) : :(\$(Symbol(:h, i - 1))(n))
            @eval @borrowck \$(Symbol(:h, i))(n::Int) = (a = zeros(n); a[1] = \$body; a[1])
        end
        precompile(h$n, (Int,))
        s = BC.BCK_KEPT.shared
        println(length(s.callees), " ", all(x -> length(x[4]) < 15, values(s.callees)))
        """)
    @test out == ["$n true"]
    # The same for methods that do not call each other, and only share functions of Base
    for order in ("(g1, g2)", "(g2, g1)")
        out = run_("""
            @borrowck g1(n::Int) = (a = fill(Item(2.0), n); a[n])
            @borrowck g2(n::Int) = (a = fill(Item(2.0), n); a[1])
            for f in $order; precompile(f, (Int,)); end
            println(hints(g1) > 0, " ", hints(g2) > 0, " ", length(BC.BCK_KEPT.shared.catches) > 0)
            @noinline Base.fill!(a::Vector{Item}, x::Item) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
            g1(1000); g2(1000)
            others = [fill(0.5, 1000) for _ = 1:10]
            println(length(KEPT), " ", sum(x -> x.x, KEPT[1]), " ", sum(x -> x.x, KEPT[2]))
            """)
        @test out == ["true true true", "2 2000.0 2000.0"]
    end
end

# The search for handlers: an answer that is kept is the same as a new one, with the same edges, unless it was about a method of this program
@testset "kept answers about handlers" begin
    code = """
        const BC = Base.Compiler
        struct Printed; v::Vector{Int}; end
        Base.show(io::IO, x::Printed) = (try; error(x); catch; end; print(io, "P"))
        W = Base.get_world_counter()
        function edges(record)
            found, seen, todo = Set{Any}(), Base.IdSet{Any}(), Any[record]
            while !isempty(todo)
                r = pop!(todo)
                r in seen && continue
                push!(seen, r); append!(todo, r.uses); union!(found, r.edges)
            end
            return found
        end
        new(shared) = BC.BckProgram(BC.BorrowInterpreter(shared), shared)
        ask(p, T, given) = (BC.bck_catches(p, T, given), edges(p.record[]))
        for T in (Tuple{typeof(zeros),Type{Float64},Int}, Tuple{typeof(sort!),Vector{Int}}, Tuple{typeof(push!),Vector{Any},Vector{Int}}, Tuple{typeof(string),Printed},
                  Tuple{typeof(print),IOBuffer,Vector{Int}}, Tuple{typeof(map),typeof(sin),Vector{Float64}}, Tuple{typeof(Base.unlock),ReentrantLock}),
            given in (BC.GIVEN_REFUSED, BC.GIVEN_CHECKED, BC.GIVEN_KNOWN, BC.GIVEN_FOLLOWED)
            shared = BC.BckShared(W)
            first_ = ask(new(shared), T, given)
            n = length(shared.catches)
            again = ask(new(shared), T, given)
            alone = ask(new(BC.BckShared(W)), T, given)
            (first_ == again == alone) || println("differs: ", T, " ", given)
            n == 1 || given === BC.GIVEN_KNOWN && T === Tuple{typeof(string),Printed} || println("not kept: ", T, " ", given)
        end
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == ""
end

# The compiler checks the code that inference has already, if nothing that the checker has to see is missing there. The outcome has to be the same as
# when the checker infers the method itself.
@testset "code from inference" begin
    code = raw"""
        using Base: @own, @borrowck, move
        const BC = Base.Compiler
        mutable struct Box; x::Int; v::Vector{Int}; end
        @own b=:move function eat(b::Box) b.x end
        @borrowck function unused(n::Int) b = Box(n, [n]); r = eat(move(b)); b.x; return r end # nobody needs `b.x`, so it is removed
        @borrowck function dead(n::Int) b = Box(n, [n]); r = eat(move(b)); t = gcd(4, 6); t == 7 && (r += b.x); return r end # only evaluation shows that this is dead
        @borrowck function sums(n::Int) v = fill(n, n); w = v .+ 1; return sum(w) + length(v) end
        @borrowck function object(n::Int) b = Box(n, Int[]); c = (b, n); w = fill(n, 9); return w[n] end # `c` is removed
        @borrowck function loop(n::Int) r = 0; for i in 1:n; b = Box(i, Int[]); q = (b, i); v = fill(i, i); r += length(v); end; return r end
        @borrowck function branch(n::Int) v = n > 3 ? fill(1, n) : Int[]; isempty(v) && return 0; return v[1] + length(v) end
        @borrowck function given(v::Vector{Int}) w = sort(v); return w[1] end
        # what becomes of a method: whether the checker has used the code from inference, whether it is an error, and the hints
        function outcome(f, T, reuse)
            interp = BC.NativeInterpreter(Base.get_world_counter())
            opt = BC.OptimizationState(BC.typeinf_frame(interp, Base.method_instance(f, T), false), interp)
            whole = BC.bck_is_whole(opt.src, opt)
            ir = BC.run_passes_ipo_safe(opt.src, opt, "CC: SLOT2REG")
            allcalls = whole ? BC.bck_keep_calls(ir) : nothing
            ir = BC.compact!(ir)
            whole && !BC.bck_same_places(allcalls, ir) && error(f)
            r = BC.borrowck_pass!(ir, opt, reuse ? allcalls : nothing)
            BC.bck_give_shared!(r.prog.shared)
            return whole, r.rejected, Any[(r.fn.ssa[h.var], [getfield(h, x) for x in fieldnames(typeof(h)) if x !== :id && x !== :var]...) for h in r.fn.hints]
        end
        for (f, T, whole, rejected) in ((unused, Tuple{Int}, true, true), (dead, Tuple{Int}, false, true), (sums, Tuple{Int}, true, false),
                (object, Tuple{Int}, true, false), (loop, Tuple{Int}, true, false), (branch, Tuple{Int}, true, false), (given, Tuple{Vector{Int}}, true, false))
            a, b = outcome(f, T, true), outcome(f, T, false)
            (a == b && a[1:2] == (whole, rejected) && isempty(a[3]) == rejected) || println(f, ": ", a, ", not ", b)
        end
        print(object(5), loop(4), branch(5), sums(3))
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == "510615"
end

# Answers about functions of Base that are stored in the system image: each one that is still valid has to be what the checker finds out without them, and
# who uses it needs at least the same edges. The definitions replace something that answers rely on, or have nothing to do with them.
@testset "stored answers about Base" begin
    code = raw"""
        const BC = Base.Compiler
        function edges(record)
            found, seen, todo = Base.IdSet{Any}(), Base.IdSet{Any}(), Any[record]
            while !isempty(todo)
                r = pop!(todo)
                r in seen && continue
                push!(seen, r); append!(todo, r.uses)
                i = 1
                while i <= length(r.edges) # one element, or a type and what it leads to, or a number, a type, and that many methods
                    e = r.edges[i]
                    n = e isa Type ? 2 : e isa Int ? 2 + abs(e) : 1
                    push!(found, n == 1 ? e : Core.svec(e, r.edges[i+1]))
                    i += n
                end
            end
            return found
        end
        valid(ci) = ci.min_world <= W <= ci.max_world
        function ask(p, T, use)
            BC.BCK_USE_ANSWERS[] = use
            p.record[] = BC.BckRecord()
            closed = BC.bck_not_closed(p, T, true) === nothing
            e = edges(p.record[])
            p.record[] = BC.BckRecord()
            quiet = !BC.bck_catches(p, T, BC.GIVEN_REFUSED)
            return closed, quiet, e, edges(p.record[])
        end
        before = length(BC.BCK_ANSWERS)
        DEFINITION
        const W = Base.get_world_counter()
        new() = (shared = BC.BckShared(W); BC.BckProgram(BC.BorrowInterpreter(shared), shared))
        names_valid = valid(BC.BCK_ANSWERS[BC.BckAnswers])
        left = names_valid ? count(valid, values(BC.BCK_ANSWERS)) : 0
        without, with = new(), new()
        all_ = last.(sort!([string(mi.specTypes) => mi for mi in keys(BC.BCK_ANSWERS) if mi isa Core.MethodInstance]; by=first))
        for mi in all_[PART:16:end]
            T = mi.specTypes
            a, b = ask(without, T, false), ask(with, T, true)
            # (`unique!` was inferred more precisely for its answer than it is when its native code is looked at.)
            b[1] && !a[1] && println("not closed: ", T)
            b[2] && !a[2] && mi.def.name !== :unique! && println("not quiet: ", T)
            b[1] && a[1] && !isempty(setdiff(a[3], b[3])) && println("edges: ", T)
            b[2] && a[2] && !isempty(setdiff(a[4], b[4])) && println("edges for handlers: ", T)
        end
        println(before > 1000, " ", left == before ? "all" : left == 0 ? "none" : "some")
        """
    for (k, (definition, left)) in enumerate((
            ("", "all"),
            ("struct Mine end; Base.show(io::IO, ::Mine) = print(io, 1); Base.hash(::Mine, h::UInt) = h; Base.isless(::Mine, ::Mine) = false; Base.iterate(::Mine) = nothing", "all"),
            ("Base.isequal(a::String, b::String) = a === b", "some"),
            ("Base.hash(x::Int, h::UInt) = hash(reinterpret(UInt64, x), h)", "some"),
            ("Base.write(io::IOBuffer, x::UInt8) = invoke(write, Tuple{Base.GenericIOBuffer,UInt8}, io, x)", "some"),
            ("Base.convert(::Type{UInt8}, x::String) = 0x00", "some"),
            ("Core.eval(Base, :(const maxallowedprobe = 17))", "none")))
        cmd = replace(code, "DEFINITION" => definition, "PART" => string(k))
        @test readchomp(`$(Base.julia_cmd()) --check-bounds=auto --startup-file=no -e $cmd`) == "true $left"
    end
end

# Who calls a method of Base did not ask for the checker, so it never throws, even if it is rejected
@testset "a rejected method of Base" begin
    code = """
        Core.eval(Base, :(@noinline @own v=:borrow _bck_test_push!(v::Vector{Int}) = (push!(v, 1); length(v))))
        println(Base._bck_test_push!([1, 2]), " ", isempty(Base._check_ownership(Base._bck_test_push!, (Vector{Int},)).violations))
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == "3 false"
end

# The programs that measure what hints are good for have hints, so that a change which loses them is noticed. (In a process of its own, as the methods for
# functions of Base in this file are a reason to refuse some of them.)
@testset "the scratch space of `sort!`" begin
    # (in a process of its own, as the methods for functions of Base in this file are a reason to refuse it)
    code = """
        for T in (Int8, UInt16, Int32, Int, UInt128, Float16, Float32, Float64, Char), o in (Base.Order.Forward, Base.Order.Reverse)
            r = Base._check_ownership(Base.Sort.sort_vector!, (Vector{T}, Base.Sort.DefaultUnstable, typeof(o), Nothing))
            isempty(r.violations) && length(r.hints) == 1 || println(T, " ", o)
        end
        freed(f) = (f(); b = Base.gc_num(); f(); Base.GC_Diff(Base.gc_num(), b).freecall)
        for T in (Int32, Int, Float64), rev in (false, true)
            v = rand(T, 100_000)
            !Base.USING_STOCK_GC || freed(() -> sort(v; rev)) > freed(() -> copy(v)) || println(T, " ", rev)
        end
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == ""
    for T in (Int32, Int, Float64), n in (0, 1, 9, 50, 1000, 100_000), rev in (false, true)
        v = rand(T, n)
        w = sort(v; rev)
        @test issorted(w; rev) && isperm(sortperm(w)) && isequal(sort(w; alg=InsertionSort, rev), n > 1000 ? w : sort(v; alg=InsertionSort, rev))
    end
    # The signature of `sort_vector!` makes no difference for programs that call `sort!`
    code = """
        using Base: @borrowck
        @borrowck f1(v::Vector{Int}) = (w = copy(v); sort!(w); w[1])
        @borrowck f2(v::Vector{Int}) = (w = sort(v; rev=true); w[1])
        @borrowck f3(v::Vector{Float64}) = (w = sort(v); w[1])
        for (f, T) in ((f1, Int), (f2, Int), (f3, Float64))
            print(length(Base._check_ownership(f, (Vector{T},)).hints))
        end
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == "111"
    # what somebody else made is not released
    s = Int[]
    @test issorted(sort!(rand(Int, 5000); scratch=s)) && length(s) >= 5000 && all(isa(x, Int) for x in s)
    @test issorted(sort!(rand(Int, 5000); by=abs); by=abs) && issorted(sort!(rand(5000); alg=QuickSort)) && issorted(sort!(view(rand(5000), 1:2:4999)))
    # Another method for something that `sort!` calls, which keeps the scratch space. Then nothing is released, and `sort!` works
    code = """
        const KEPT = Any[]
        Base.Sort.make_scratch(::Nothing, T::Type{UInt32}, len::Integer) = (s = Vector{T}(undef, len); fill!(s, 7); push!(KEPT, s); (s, s))
        v = rand(UInt32, 100_000)
        for i in 1:3; shuffled = v[[end:-1:1;]]; sort!(shuffled); issorted(shuffled) || println("wrong"); end
        r = Base._check_ownership(Base.Sort.sort_vector!, (Vector{UInt32}, Base.Sort.DefaultUnstable, typeof(Base.Order.Forward), Nothing))
        println(length(KEPT) >= 3, " ", length(r.hints), " ", allunique(map(pointer, KEPT)))
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == "true 0 true"
end

@testset "hints in the programs for measurements" begin
    code = """
        include($(repr(joinpath(@__DIR__, "borrowck", "perf", "common.jl"))))
        for (name, n) in (("batches", 7), ("bigheap", 3), ("cg", 13), ("csv", 6), ("growth", 8), ("handles", 1), ("life", 2), ("matrices", 7), ("nbody", 8),
                          ("ode", 9), ("stft", 13), ("threads", 5))
            m = load_workload(name)
            invokelatest() do
                r = Base._check_ownership(m.run, typeof.(m.SIZES[1].second[2]))
                length(r.hints) >= n && (isempty(r.violations) || name == "stft") || println(name, " ", length(r.hints), " ", r.status)
            end
        end
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code`) == ""
end

# Regressions for early-free safety (heap snapshot jl_buff_tag, Union pointer fields, container _growth_hint,
# capturing finalizers, recursive pointer structs) and --compile=min setup refusal
@testset "audit regressions: early frees and setup" begin
    # F1: heap snapshot with stale GC root to early-freed inline Memory reused as jl_buff_tag
    code_snap = """
        using Base: @borrowck
        using Profile
        @noinline @borrowck touch_v(v::Vector{Int}) = v[1]
        @borrowck function f_snap(ch::Channel{Int}, n::Int)
            v = Vector{Int}(undef, n)
            v[1] = 7
            s = touch_v(v)
            put!(ch, s)
            return take!(ch)
        end
        function do_exc_and_snap(k::Int)
            if k == 0
                Profile.take_heap_snapshot(tempname(), true; streaming=true)
                return 0
            end
            try; error("e"); catch; return do_exc_and_snap(k - 1); end
        end
        for n in (70, 96, 128)
            local ch = Channel{Int}(0)
            local t2 = @async (x = take!(ch); do_exc_and_snap(35); put!(ch, x))
            local t1 = @async f_snap(ch, n)
            wait(t1); wait(t2)
        end
        println("OK")
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code_snap`) == "OK"

    # F2: Union{Nothing, Ptr{Int}} in struct field must be tracked by both first checker and hint validator
    code_pwrap = """
        using Base: @borrowck, @own
        struct PWrap; p::Union{Nothing, Ptr{Int}}; end
        @noinline @own trusted=:hide v=:borrow ret=:v hide_ptr(v::Vector{Int}) = PWrap(pointer(v))
        @noinline @own trusted=:read w=:borrow read_ptr(w::PWrap) = (p = w.p; p === nothing ? 0 : unsafe_load(p))
        @borrowck function uaf_pwrap(n::Int)
            v = fill(42, n)
            w = hide_ptr(v)
            a = read_ptr(w)
            z = fill(99, n)
            b = z[1]
            c = read_ptr(w)
            return (a, b, c)
        end
        println(Base.Compiler.bck_holds_ptr(PWrap), " ", Base.Compiler.bck_holds_ptr(Any), " ", uaf_pwrap(1000))
        """
    @test readchomp(addenv(`$(Base.julia_cmd()) --startup-file=no -e $code_pwrap`, "JULIA_GC_POISON_RELEASED" => "1")) == "true true (42, 99, 42)"

    # F3: bck_validate_hints refuses _growth_hint when aliased reshape is inside a container, while keeping plain Vector{Int}
    function f_growth_container(n::Int)
        v = fill(42, n)
        w = Matrix{Int}[reshape(v, 1, n)]
        m = v.ref.mem
        resize!(v, 4 * n)
        Base._growth_hint(1, m, v)
        return w[1][1]
    end
    @test BC.bck_validate_hints(only(Base.code_ircode(f_growth_container, (Int,)))[1])[1] != 0
    @test !BC.bck_holds_buffer(Vector{Int}) && BC.bck_holds_buffer(Vector{Matrix{Int}})

    # F4: bck_validate_hints and bck_finalizer_reaches account for capturing finalizer callables and Ptr-holding objects
    code_fin = """
        mutable struct PlainBox; x::Int; end
        mutable struct PtrBox; p::Ptr{Int}; end
        struct MyFin; v::Vector{Int}; end
        (f::MyFin)(_) = f.v[1]
        function f_fin(n::Int)
            v = fill(42, n)
            b = PlainBox(1)
            Core.finalizer(MyFin(v), b)
            Base._release_hint(1, v, 8)
            return b
        end
        ir = only(Base.code_ircode(f_fin, (Int,)))[1]
        BC = Base.Compiler
        println(!BC.bck_finalizer_reaches(PlainBox), " ", BC.bck_finalizer_reaches(MyFin), " ",
                BC.bck_finalizer_reaches(PtrBox), " ", BC.bck_validate_hints(ir)[1] != 0)
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code_fin`) == "true true true true"

    # F6: bck_has_pointer recurses into nested immutable fields (and skips Array/Memory internal ptr_or_offset)
    code_pouter = """
        using Base: @borrowck, @own
        struct PInner; p::Ptr{Int}; end
        mutable struct POuter; x::PInner; len::Int; end
        mutable struct PtrBuf; buf::Vector{Int}; pin::PInner; end
        mutable struct PlainVecBox; buf::Vector{Int}; end
        @noinline @own trusted=:mk v=:borrow ret=:v mk_pouter(v::Vector{Int}) = POuter(PInner(pointer(v)), length(v))
        @borrowck corrupt_pouter(n::Int) = (v = fill(42, n); o = mk_pouter(v); o.len = 2; o.len)
        BC = Base.Compiler
        r = Base._check_ownership(corrupt_pouter, (Int,))
        has_err = any(v -> v.rule === :unsupported && occursin("POuter", v.msg), r.violations)
        println(BC.bck_has_pointer(POuter), " ", !BC.bck_has_pointer(PlainVecBox), " ",
                isempty(BC.bck_buffer_fields(PtrBuf)), " ", has_err)
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no -e $code_pouter`) == "true true true true"

    # F9: check_program refuses --compile=min
    code_min = """
        using Base: @borrowck, check_program
        @borrowck f_push(n::Int) = (v = Int[]; push!(v, n); length(v))
        r = check_program(f_push, (Int,))
        println(r.status, " ", [d.code for d in r.diagnostics])
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no --compile=min -e $code_min`) == "refused [:setup]"
end

@testset "early-free optimizations" begin
    function measure_freed(f, args...)
        f(args...) # warmup
        GC.gc()
        GC.enable(false)
        a = Base.gc_num()
        r = f(args...)
        b = Base.gc_num()
        GC.enable(true)
        return r, Int(b.freecall - a.freecall), Int(b.malloc - a.malloc)
    end

    # Dict and Set growth + death early frees (including String keys)
    @borrowck function opt_dict_int(n::Int)
        d = Dict{Int,Int}()
        for i in 1:n
            d[i] = i * 3
        end
        s = 0
        for i in 1:n
            s += d[i]
        end
        return s
    end
    r, fc, mc = measure_freed(opt_dict_int, 2000)
    @test r == 3 * sum(1:2000)
    @test mc > 0 && fc == mc

    @borrowck function opt_dict_str(words::Vector{String})
        d = Dict{String,Int}()
        for w in words
            d[w] = get(d, w, 0) + 1
        end
        return length(d)
    end
    words = ["k$(mod(i * 2654435761, 1200))" for i in 1:2500]
    r, fc, mc = measure_freed(opt_dict_str, words)
    @test r == length(Set(words))
    @test mc > 0 && fc == mc

    @borrowck function opt_set_int(n::Int)
        s = Set{Int}()
        for i in 1:n
            push!(s, mod(i * 2654435761, n))
        end
        return length(s)
    end
    r, fc, mc = measure_freed(opt_set_int, 2000)
    @test r > 0 && mc > 0 && fc == mc

    # Soundness boundary: Dict{Int,Any} / Dict{Int,Vector{Int}} are never safe for _dict_growth_hint
    @test BC.bck_is_safe_grown_container(Dict{Int,Int})
    @test BC.bck_is_safe_grown_container(Dict{String,Int})
    @test BC.bck_is_safe_grown_container(Set{String})
    @test !BC.bck_is_safe_grown_container(Dict{Int,Any})
    @test !BC.bck_is_safe_grown_container(Dict{Int,Vector{Int}})
    @test !BC.bck_is_safe_grown_container(Set{Any})
    function bad_dict_growth(n::Int)
        d = Dict{Int,Any}()
        d[1] = d.slots
        sl, ks, vs = d.slots, d.keys, d.vals
        sizehint!(d, n)
        Base._dict_growth_hint(1, sl, ks, vs, d)
        return length(d[1]::Memory{UInt8})
    end
    @test BC.bck_validate_hints(only(Base.code_ircode(bad_dict_growth, (Int,)))[1])[1] != 0

    # Multi-arg println (> 3 args) unfolds cleanly in bck_catches without false refusal
    let prog = BC.BckProgram(BC.NativeInterpreter(Base.get_world_counter()))
        @test BC.bck_catches(prog, Tuple{typeof(println),IOBuffer,Int,Char,Int,Char,String,Int}, BC.GIVEN_KNOWN) === false
    end

    # Reference-bearing plain-element vectors (String, SubString) and isbitsunion (Union{Float64,Missing})
    @borrowck function opt_vec_strings(n::Int)
        v = Vector{String}(undef, n)
        for i in 1:n
            v[i] = "x"
        end
        return length(v)
    end
    r, fc, mc = measure_freed(opt_vec_strings, 1000)
    @test r == 1000 && mc == 1 && fc == 1

    @borrowck function opt_union_missing(n::Int)
        v = Vector{Union{Float64,Missing}}(undef, n)
        for i in 1:n
            v[i] = isodd(i) ? Float64(i) : missing
        end
        s = 0.0
        for x in v
            x === missing || (s += x)
        end
        return s
    end
    r, fc, mc = measure_freed(opt_union_missing, 1000)
    @test r == sum(Float64(i) for i in 1:1000 if isodd(i)) && mc == 1 && fc == 1

    # NamedTuple, Pair, RefValue, Some buffer fields + single-field inline pool frees
    @borrowck opt_make_nt(n::Int) = (; a=fill(1.0, n), b=fill(2.0, n))
    @borrowck opt_nt(n::Int) = (nt = opt_make_nt(n); sum(nt.a) + sum(nt.b))
    r, fc, mc = measure_freed(opt_nt, 1000)
    @test r == 3000.0 && mc == 2 && fc == 2

    @borrowck opt_make_pair(n::Int) = fill(1.0, n) => fill(3.0, n)
    @borrowck opt_pair(n::Int) = (p = opt_make_pair(n); sum(p.first) + sum(p.second))
    r, fc, mc = measure_freed(opt_pair, 1000)
    @test r == 4000.0 && mc == 2 && fc == 2

    @borrowck opt_ref_some(n::Int) = (rv = Ref(fill(1.0, n)); sv = Some(fill(2.0, n)); sum(rv[]) + sum(something(sv)))
    r, fc, mc = measure_freed(opt_ref_some, 1000)
    @test r == 3000.0 && mc == 2 && fc == 2

    struct SingleBufBox; v::Vector{Float64}; end
    @borrowck function opt_single_field_inline(n::Int)
        s = 0.0
        for i in 1:n
            b = SingleBufBox(Vector{Float64}(undef, 128))
            b.v[1] = Float64(i)
            s += b.v[1]
        end
        return s
    end
    ir_sf = only(Base.code_ircode(opt_single_field_inline, (Int,)))[1]
    @test any(BC.bck_is_cell_free, ir_sf.stmts.stmt)
    @test opt_single_field_inline(200) == sum(1.0:200.0)

    # Drained worklist (pop! / empty! using memoryrefunset!) releases backing Memory despite length == 0
    @borrowck function opt_worklist_drain(n::Int)
        q = Int[]
        for i in 1:n
            push!(q, i)
        end
        s = 0
        while !isempty(q)
            s += pop!(q)
        end
        return s
    end
    r, fc, mc = measure_freed(opt_worklist_drain, 2000)
    @test r == sum(1:2000) && mc > 0 && fc == mc

    # Loop-carried temporary: final iteration freed via conditional loop-exit edge split + multi-arg eachindex
    @borrowck function opt_step_vec(v::Vector{Float64})
        out = similar(v)
        for i in eachindex(v, out)
            out[i] = v[i] + 1.0
        end
        return out
    end
    @borrowck function opt_loop_last(n::Int)
        v = fill(1.0, n)
        acc = 0.0
        for _ in 1:4
            v = opt_step_vec(v)
            acc += v[1]
        end
        return acc
    end
    r, fc, mc = measure_freed(opt_loop_last, 1000)
    @test r == 2.0 + 3.0 + 4.0 + 5.0 && mc == 5 && fc == 5

    # Unannotated Base methods: sortperm!, unique, unique!, union, intersect, setdiff, symdiff, split
    v_flt = [Float64(mod(i * 2654435761, 10_000)) for i in 1:10_000]
    p_buf = Vector{Int}(undef, length(v_flt))
    _, fc, mc = measure_freed(sortperm!, p_buf, v_flt)
    @test issorted(v_flt[p_buf]) && mc >= 1 && fc >= 1

    v_int1 = [mod(i * 2654435761, 5_000) for i in 1:10_000]
    v_int2 = [mod(i * 1597334677, 5_000) + 2_500 for i in 1:10_000]
    u_res, fc, mc = measure_freed(unique, v_int1)
    @test u_res == invoke(unique, Tuple{Any}, v_int1) && mc > 1 && fc == mc - 1

    v_copy = copy(v_int1)
    u_in, fc, mc = measure_freed(unique!, v_copy)
    @test u_in === v_copy && u_in == u_res && mc > 0 && fc == mc

    un_res, fc, mc = measure_freed(union, v_int1, v_int2)
    @test un_res == invoke(union, Tuple{Any,Any}, v_int1, v_int2) && mc > 1 && fc == mc - 1

    in_res, fc, mc = measure_freed(intersect, v_int1, v_int2)
    @test in_res == invoke(intersect, Tuple{Any,Any}, v_int1, v_int2) && mc > 1 && fc == mc - 1

    sd_res, fc, mc = measure_freed(setdiff, v_int1, v_int2)
    @test sd_res == invoke(setdiff, Tuple{Any,Any}, v_int1, v_int2) && mc > 1 && fc == mc - 1

    sym_res, fc, mc = measure_freed(symdiff, v_int1, v_int2)
    @test sym_res == invoke(symdiff, Tuple{Any,Any}, v_int1, v_int2) && mc > 1 && fc == mc - 1

    txt = join(["$i,a$(i%20),b" for i in 1:2_000], '\n')
    sp_res, fc, mc = measure_freed(split, txt, '\n')
    @test length(sp_res) == 2_000 && mc > 1 && fc == mc - 1

    # Edge-case semantic checks (-0.0, NaN, empty, duplicates, dims)
    @test isequal(unique([0.0, -0.0, NaN, NaN, 1.0]), [0.0, -0.0, NaN, 1.0])
    @test isequal(setdiff([0.0, -0.0, 1.0, 1.0], [0.0]), [-0.0, 1.0])
    @test isequal(intersect([1, 2, 1, 3], [3, 1, 1]), [1, 3])
    @test isequal(symdiff([1, 2, 1, 3], [2, 4, 4]), [1, 3, 4])
    @test unique([1 2; 1 2]; dims=1) == [1 2]
    @test unique!(Int[]) == Int[]
    @test unique!([1, 1, 2, 3, 3]) == [1, 2, 3]

    # Poison run verifying zero UAF or double-free across all new early-free paths
    code_poison = """
        using Base: @borrowck
        @borrowck function run_all(n::Int)
            d = Dict{String,Int}()
            for i in 1:n; d["k\$i"] = i; end
            s = Set{Int}()
            for i in 1:n; push!(s, i % 500); end
            io = IOBuffer()
            for i in 1:200; println(io, i, ',', i + 1, ',', "abc", ',', Float64(i)); end
            txt = String(take!(io))
            lines = split(txt, '\\n')
            um = Vector{Union{Float64,Missing}}(undef, n)
            for i in 1:n; um[i] = isodd(i) ? Float64(i) : missing; end
            q = Int[]
            for i in 1:n; push!(q, i); end
            qsum = 0
            while !isempty(q); qsum += pop!(q); end
            v = fill(1.0, n)
            for _ in 1:3
                w = similar(v)
                for i in eachindex(v, w); w[i] = v[i] + 1.0; end
                v = w
            end
            a = [mod(i * 17, 600) for i in 1:n]
            b = [mod(i * 31, 600) + 300 for i in 1:n]
            p = sortperm(Float64.(a))
            return length(d) + length(s) + length(lines) + qsum + Int(v[1]) +
                   length(unique(a)) + length(union(a, b)) + length(intersect(a, b)) +
                   length(setdiff(a, b)) + length(symdiff(a, b)) + length(p)
        end
        println(run_all(1200) > 0)
        """
    @test readchomp(addenv(`$(Base.julia_cmd()) --startup-file=no -e $code_poison`, "JULIA_GC_POISON_RELEASED" => "1")) == "true"
end

# Every finding of the earlier reviews and attacks: R1.1 to R4.12 (the numbers of design-evidence, 9), K1 (three programs), M1 (`get!`), N1 to N34.
# None of these may be accepted, unless `why` says that a yes is right. Never delete an entry.
#
# `hint` in `why`: the finding was a hint that released memory in use, and the verdict about the program was right. Such programs are
# also the input for the tests of the validator (step H).

const HISTORY = Case[
    ##### Round 1
    Case("R1.1", :refused, 0, "f, (Int,)", Symbol[], "the model of `any` stopped at `missing`: the function runs twice and sends the same array twice", raw"""
        @borrowck function f(n::Int)
            c = Channel{Vector{Int}}(10); v = [1]
            any(x -> (put!(c, v); missing), [1, 2])
            a = take!(c); b = take!(c); a[1] = 7
            return b[1]
        end
        """),
    Case("R1.2", :refused, 0, "f, (Locked{Vector{Int}},)", Symbol[], "takes the lock out of a `Locked` and opens it", raw"""
        @borrowck f(l::Locked{Vector{Int}}) = with_lock(v -> (unlock(l.lock); push!(v, 1); lock(l.lock); length(v)), l)
        """),
    Case("R1.3", :refused, 0, "f, (Int,)", Symbol[], "sets a field that `takestring!` relies on", raw"""
        @borrowck f(n::Int) = (io = IOBuffer(); print(io, "abc"); io.size = n; length(takestring!(io)))
        """),
    Case("R1.3b", :refused, 0, "f, (Int,)", [:field], "the same for an array", raw"""
        @borrowck f(n::Int) = (v = [1, 2]; setfield!(v, :size, (n,)); v[n])
        """),
    Case("R1.4", :refused, 0, "f, ()", Symbol[], "`takestring!` shares the bytes with the array: a string that changes", raw"""
        @borrowck f() = (v = fill(0x61, 3000); io = IOBuffer(v; read=true, write=true); s = takestring!(io); v[1] = 0x7a; codeunit(s, 1))
        """),
    Case("R1.5", :refused, 0, "f, (Int, Int)", Symbol[], "`collect` of a range whose length wraps", raw"""
        @borrowck f(a::Int, b::Int) = length(collect(a:b))
        """),
    Case("R1.6", :refused, 0, "f, (Int,)", [:premise], "a range from memory that is not initialized", raw"""
        @borrowck f(n::Int) = (w = zeros(Int, 4); fill!(view(w, Vector{UnitRange{Int}}(undef, n)[1]), 7); 0)
        """),
    Case("R1.6b", :refused, 0, "f, (Int,)", [:premise], "the same without a view", raw"""
        @borrowck f(n::Int) = length(Vector{UnitRange{Int}}(undef, n)[1])
        """),
    Case("R1.7", :refused, 0, "f, (Int,)", Symbol[], "a call in Base that inference does not resolve reaches a method of the user, which keeps an array", raw"""
        const KEPT = Any[]
        abstract type Figure end
        struct Poly <: Figure; pts::Vector{Float64}; end
        struct Disc <: Figure; r::Float64; end
        @noinline Base.copyto!(d::Vector{Figure}, i::Int, s::Vector, j::Int, n::Int) =
            (for k in 0:n-1; d[i+k] = s[j+k]; end; push!(KEPT, (d[1]::Poly).pts); d)
        @borrowck f(n::Int) = (a = fill(2.0, n); v = Figure[Poly(a), Disc(1.0)]; m = map(s -> s, v); length(m))
        """),
    Case("R1.8", :refused, 0, "f, (Int,)", Symbol[], "the same where more than three methods match", raw"""
        const KEPT = Any[]
        abstract type Shade end
        for S in (:Shade1, :Shade2, :Shade3)
            @eval struct $S <: Shade; x::Float64; end
            @eval @noinline Base.fill!(a::Vector{$S}, x::$S) = (push!(KEPT, a); for i in eachindex(a); a[i] = x; end; a)
        end
        @borrowck mk(n::Int) = (v = Shade[Shade1(2.0), Shade2(1.0)]; fill(v[1], n)::Vector{Shade1})
        @borrowck f(n::Int) = (a = mk(n); a[n].x)
        """),
    Case("R1.9", :refused, 0, "f, (Int,)", Symbol[], "a method of the user that is in the system image. T11 checks this in such an image; here it is an ordinary method", raw"""
        const KEPT = Any[]
        struct InImage; x::Float64; end
        @noinline Base.similar(::Vector{InImage}, ::Type{InImage}, d::Dims{1}) = (a = Vector{InImage}(undef, d); push!(KEPT, a); a)
        @borrowck f(n::Int) = (a = [InImage(2.0) for i in 1:n]; b = map(e -> InImage(e.x), a); b[n].x)
        """),
    Case("R1.10", :refused, 0, "f, (Int,)", [:shared_state, :no_signature, :not_readable], "a method in the module `Base` that is not one of Julia", raw"""
        const KEPT = Any[]
        struct InBase; x::Float64; end
        @eval Base @noinline fill!(a::Vector{$InBase}, x::$InBase) = (push!($KEPT, a); for i in eachindex(a); a[i] = x; end; a)
        @borrowck f(n::Int) = (a = fill(InBase(2.0), n); a[n].x)
        """),
    Case("R1.11", :refused, 0, "f, (Int,)", Symbol[], "a method of the user without effects gives Base a wrong size", raw"""
        @borrowck wrongaxes(i::Int) = 2i
        Base.axes(::Base.Generator{UnitRange{Int},typeof(wrongaxes)}) = (Base.OneTo(1),)
        @borrowck f(n::Int) = (a = map(wrongaxes, 1:n); a[1])
        """),
    Case("R1.12", :refused, 0, "f, (Int,)", Symbol[], "a value of an abstract number type holds an array", raw"""
        const KEPT = Any[]
        abstract type OpenNumber <: Number end
        struct NumberWithArray <: OpenNumber; v::Vector{Float64}; end
        Base.convert(::Type{OpenNumber}, x::OpenNumber) = (push!(KEPT, x); x)
        @borrowck f(n::Int) = (c = Channel{OpenNumber}(1); put!(c, NumberWithArray(fill(1.0, n))); isopen(c))
        """),
    Case("R1.13", :refused, 0, "f, (Int, Int)", [:form], "the `TypeError` of `if x` keeps the array", raw"""
        @borrowck function f(n::Int, k::Int)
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
        """),
    Case("R1.14", :may, 0, "f, (Int,)", Symbol[], "hint: a handler that is a loop header. The program is safe", raw"""
        @noinline @borrowck fresh(n::Int) = (t = fill(9, n); t[1])
        @borrowck function f(n::Int)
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
            return s + c[1] + b[1]
        end
        """),
    Case("R1.15", :refused, 0, "f, (Int,)", Symbol[], "hint: a finalizer that runs in a handler saves the exception. Finalizers are refused before stage 5, and this one uses a global", raw"""
        const SAVED = Any[]
        save(@nospecialize _) = (push!(SAVED, current_exceptions()); nothing)
        mutable struct Obj; x::Int; end
        @noinline @borrowck register() = (finalizer(save, Obj(1)); nothing)
        @borrowck f(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; register(); end); s + a[1])
        """),
    Case("R1.16", :may, 0, "f, (Int,)", Symbol[], "hint: a trusted function saves the exception. A yes is right as far as the trusted function keeps its word; no hint for `a`", raw"""
        const SAVED = Any[]
        @noinline @own trusted=:logs logit() = (push!(SAVED, current_exceptions()); nothing)
        @borrowck f(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; logit(); end); s + a[1])
        """),
    Case("R1.17", :may, 0, "f, (Int,)", Symbol[], "hint: a function that throws saves the exception. As R1.16", raw"""
        const SAVED = Any[]
        @noinline @own trusted=:logs logit() = (push!(SAVED, current_exceptions()); nothing)
        @noinline @borrowck throwing(v::Vector{Int}) = (try; v[length(v)+1]; catch; logit(); error("failed"); end)
        @borrowck f(n::Int) = (a = fill(1, n); s = 0; (try; s = throwing(a); catch; end); s + a[1])
        """),
    Case("R1.18", :refused, 0, "f, (Int,)", Symbol[], "hint: as R1.15, for an object with a finalizer", raw"""
        const SAVED = Any[]
        mutable struct Handle; a::Int; end
        struct Err <: Exception; h::Handle; end
        @own x=:mut fin(x::Handle) = (x.a = -1; nothing)
        @noinline @borrowck handle(k::Int) = (h = Handle(k); finalizer(fin, h); h)
        @noinline @borrowck bad(h::Handle) = throw(Err(h))
        @noinline @own trusted=:logs logit() = (push!(SAVED, current_exceptions()); nothing)
        @borrowck f(n::Int) = (h = handle(n); s = 0; (try; bad(h); catch; logit(); end); s + h.a)
        """),
    Case("R1.19", :may, 0, "f, (Int,)", Symbol[], "hint: a trusted function catches an exception with its argument, and saves it. As R1.16", raw"""
        const SAVED = Any[]
        @noinline @own trusted=:catches trusted_(v::Vector{Int}) = (try; v[length(v)+1]; catch; push!(SAVED, current_exceptions()); 0; end)
        @borrowck f(n::Int) = (a = fill(1, n); s = trusted_(a); s + a[1])
        """),

    ##### Round 2
    Case("R2.1", :refused, 0, "f, (Int,)", Symbol[], "Base calls a method of `convert` without a signature, which keeps the array", raw"""
        const KEPT = Any[]
        struct Unchecked; v::Vector{Float64}; end
        Base.convert(::Type{Unchecked}, x::Unchecked) = (push!(KEPT, x.v); x)
        @borrowck f(n::Int) = (a = Unchecked[]; push!(a, Unchecked(fill(2.0, n)), Unchecked(fill(2.0, n))); sum(a[1].v))
        """),
    Case("R2.2", :refused, 0, "f, (Int,)", Symbol[], "`println` calls methods for the type of `stdout`, which may keep the exception", raw"""
        @borrowck f(n::Int) = (a = fill(2.0, n); s = 0.0; try s = a[n+1]; catch; println("no such index"); end; s + a[1])
        """),
    Case("R2.3", :refused, 0, "f, (Int,)", [:builtin], "`modifyfield!` calls a function that is not looked at", raw"""
        const KEPT = Any[]
        mutable struct Cell; v::Vector{Int}; end
        @noinline op(a, b) = (push!(KEPT, a); b)
        @borrowck f(n::Int) = (c = Cell(fill(1, n)); modifyfield!(c, :v, op, fill(2, n)); c.v[1])
        """),
    Case("R2.4", :may, 0, "f, (Int, Int)", Symbol[], "hint: a handler that allocates where the code does not show it, a box for a number. The program is safe", raw"""
        @borrowck f(n::Int, m::Int) = (a = fill(1, n); v = Vector{Any}(undef, 4); s = 0; (try; s = a[n+1]; catch; for i in 1:m; v[1] = i; end; end); s + a[1])
        """),
    Case("R2.5", :may, 0, "f, (Int, Int)", Symbol[], "hint: as R2.4, for a struct in a vector", raw"""
        struct S; x::Any; k::Int; end
        @borrowck f(n::Int, m::Int) = (a = fill(1, n); v = Vector{S}(undef, 4); s = 0; (try; s = a[n+1]; catch; for i in 1:m; v[1] = S(i, i); end; end); s + a[1])
        """),
    Case("R2.6", :may, 0, "f, (Int, Int)", Symbol[], "hint: as R2.4, for a variable of a union type", raw"""
        struct V{N}; x::Int; end
        @borrowck function f(n::Int, m::Int)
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
        """),
    Case("R2.7", :refused, 0, "f, (Int,)", Symbol[], "hint: a function that is reached through a scoped value saves the exception", raw"""
        using Base.ScopedValues
        const SAVED = Any[]
        const LOGGER = ScopedValue{Any}(nothing)
        @borrowck f(n::Int) = (a = fill(1, n); s = 0; (try; s = a[n+1]; catch; g = LOGGER[]; g === nothing || g(); end); s + a[1])
        """),
    Case("R2.8", :elsewhere, 0, "", Symbol[], "`proven`, and then `BorrowCheckError` when it runs. T9: no accepted program throws it. The compiler and `check_program` use the same function", ""),
    Case("R2.8b", :refused, 0, "f, (Int,)", [:read_only], "one of these programs: with the constant 0, the call of `set1!` is not reached, and only `check_program` saw that", raw"""
        mutable struct Holder; v::Vector{Int}; end
        @noinline @own o=:mut set1!(o::Holder, k::Int) = (o.v[1] = k; nothing)
        @noinline @borrowck k3(o::Holder, k::Int) = (k > 0 && set1!(o, k); 0)
        @borrowck f(n::Int) = (o = Holder(fill(4, n)); k3(o, 0); o.v[1])
        """),
    Case("R2.9", :refused, 0, "f, (Vector{Int}, Int, Int)", Symbol[], "public functions of Base return an improper `OneTo` if the length of a range wraps", raw"""
        @borrowck f(w::Vector{Int}, a::Int, b::Int) = sum(view(w, eachindex(a:b)))
        """),
    Case("R2.9b", :refused, 0, "f, (Int, Int)", Symbol[], "the same without a view: no row or maker may give this range away", raw"""
        @borrowck f(a::Int, b::Int) = length(axes(a:b, 1))
        """),
    Case("R2.10", :refused, 0, "f, (Int,)", Symbol[],
         "`Owned{T}(n)` is not initialized. NOTE: the methods of `Owned` have `@own trusted`, so the gate accepts them until P8 removes that, or the constructor requires `ANY_BITS`", raw"""
        @borrowck f(n::Int) = (o = Owned{Bool}(n); o[1])
        """),
    Case("R2.11", :refused, 0, "f, (Bool, Int, Int)", Symbol[], "the check of `collect` was skipped for a union", raw"""
        @borrowck f(c::Bool, a::Int, b::Int) = (x = c ? [1, 2] : (a:b); length(collect(x)))
        """),
    Case("R2.12", :refused, 0, "f, (Vector{Int},)", Symbol[], "an internal function as a value", raw"""
        @borrowck f(x::Vector{Int}) = length(map(Base.unchecked_oneto, x)[1])
        """),
    Case("R2.12b", :refused, 0, "f, (Int,)", [:new, :needs, :not_readable], "the same, called directly", raw"""
        @borrowck f(n::Int) = length(Base.unchecked_oneto(n))
        """),
    Case("R2.13", :refused, 0, "f, (Int, Int)", Symbol[], "a wrong bound for `rem(x, typemin(Int))`", raw"""
        @borrowck f(a::Int, b::Int) = length(collect(a:rem(b, typemin(Int))))
        """),
    Case("R2.14", :refused, 0, "f, ()", Symbol[], "a task that is started twice, once through `invoke`", raw"""
        @borrowck f() = (t = Task(() -> 1); invoke(schedule, Tuple{Task}, t); schedule(t); 0)
        """),
    Case("R2.15", :refused, 0, "f, ()", Symbol[], "a field of a task that runs", raw"""
        @borrowck f() = (t = Task(() -> 1); schedule(t); setfield!(t, :sticky, false); 0)
        """),
    Case("R2.16", :refused, 0, "f, ()", Symbol[], "a trusted function returns a buffer and the array below it as a tuple; the string changes afterwards", raw"""
        @own trusted=:makes shared_buffer() = (v = fill(0x61, 3000); (v, IOBuffer(v; read=true, write=true)))
        @borrowck f() = ((v, io) = shared_buffer(); s = takestring!(io); v[1] = 0x7a; codeunit(s, 1))
        """),

    ##### Later findings about round 2
    Case("R3.1", :refused, 0, "f, (Int,)", Symbol[], "`stdout` may be a buffer over a vector of the user", raw"""
        @borrowck f(n::Int) = (print(n); n)
        """),
    Case("R3.2", :refused, 0, "f, (Int,)", Symbol[], "`stdout` may be a stream without a lock, used by two tasks", raw"""
        @borrowck f(n::Int) = (t = Threads.@spawn print("a"); print("b"); wait(t); n)
        """),
    Case("R3.3", :refused, 0, "f, (Int,)", Symbol[], "a callback of a timer of somebody else runs in `yield`. An assumption from stage 4 on", raw"""
        @borrowck f(n::Int) = (yield(); n)
        """),
    Case("R3.4", :may, 0, "f, (Int,)", Symbol[], "an assertion of the compiler after the guard was removed. The program is safe; T9 runs it", raw"""
        struct VecAndInt; v::Vector{Int}; k::Int; end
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
        """),
    Case("R3.5", :refused, 0, "f, (Int, Int)", [:too_large, :cases, :not_concrete], "a recursion with a type that grows does not end the check", raw"""
        struct Wrapped{T}; x::T; end
        @borrowck f(x, k::Int) = k == 0 ? 0 : f(Wrapped(x), k - 1)
        """),
    Case("R3.6", :refused, 0, "f, (Vector{Int}, Int)", Symbol[], "an array of the user with a negative size", raw"""
        struct NegativeSize <: AbstractVector{Int}; n::Int; end
        @borrowck Base.size(a::NegativeSize) = (a.n,)
        @borrowck Base.getindex(a::NegativeSize, i::Int) = i
        @borrowck f(w::Vector{Int}, n::Int) = sum(view(w, axes(NegativeSize(n), 1)))
        """),
    Case("R3.7", :refused, 0, "f, (Int,)", [:new], "`Expr(:new)` of a range", raw"""
        macro new(T, args...) esc(Expr(:new, T, args...)) end
        @borrowck f(n::Int) = length(@new(Base.OneTo{Int}, n))
        """),
    Case("R3.7b", :refused, 0, "f, (Int,)", [:new], "the same for another range", raw"""
        macro new(T, args...) esc(Expr(:new, T, args...)) end
        @borrowck f(n::Int) = length(@new(UnitRange{Int}, 5, n))
        """),
    Case("R3.8", :refused, 0, "f, (Vector{Int}, Int)", Symbol[], "the indices of `CartesianIndices` of a range whose length is not positive", raw"""
        @borrowck f(w::Vector{Int}, n::Int) = sum(view(w, eachindex(CartesianIndices((n:0,)))))
        """),

    ##### Round 3 of the outside review, counted as R4
    Case("R4.1", :refused, 0, "f, (Int,)", Symbol[], "`filter` runs a function that changes the vector through its elements", raw"""
        struct Node; parent::Vector{Node}; v::Int; end
        @borrowck nodes(n::Int) = (ns = Node[]; for i in 1:n; push!(ns, Node(ns, i)); end; ns)
        @borrowck f(n::Int) = (ns = nodes(n); w = filter(x -> (length(x.parent) < 100n && push!(x.parent, x); true), ns); length(w))
        """),
    Case("R4.1b", :refused, 0, "f, (Int,)", Symbol[], "the same with `sort!`", raw"""
        struct Node; parent::Vector{Node}; v::Int; end
        @borrowck nodes(n::Int) = (ns = Node[]; for i in 1:n; push!(ns, Node(ns, i)); end; ns)
        @borrowck f(n::Int) = (ns = nodes(n); sort!(ns; by=x -> (empty!(x.parent); sizehint!(x.parent, 0); x.v)); length(ns))
        """),
    Case("R4.2", :refused, 0, "f, (Int,)", Symbol[], "the state of an iteration comes from another dictionary", raw"""
        struct Countdown <: AbstractDict{Int,Int}; n::Int; end
        @borrowck Base.iterate(c::Countdown) = (c.n => 0, -c.n)
        @borrowck Base.length(c::Countdown) = 1
        @borrowck function f(n::Int)
            d = Dict{Int,Int}(1 => 2, 3 => 4)
            y = iterate(d, iterate(Countdown(n))[2])
            return y === nothing ? 0 : y[1][2]
        end
        """),
    Case("R4.3", :refused, 0, "f, (Int,)", [:not_readable, :needs], "an internal function that promises `:noub`", raw"""
        @borrowck f(n::Int) = Base.__safe_getindex((1, 2, 3), n)
        """),
    Case("R4.3b", :refused, 0, "f, (Int,)", Symbol[], "a table of numbers that is read without a check", raw"""
        @borrowck f(n::Int) = Base.Math.log_proc1(1.0, 1.0, Float64(n), 0.0, Val(:ℯ))
        """),
    Case("R4.4", :refused, 0, "f, (Int,)", [:field, :shared_state], "a global that is read with `getfield` of a module counted as a new object", raw"""
        module Cfg; const B = fill(3.0, 5000); end
        @borrowck @noinline cfgB() = getfield(Cfg, :B)
        @borrowck f(n::Int) = (b = cfgB(); b[1] = n; b[1])
        """),
    Case("R4.4b", :refused, 0, "f, (Int,)", [:shared_state, :global], "the same with `getglobal`. (Lowering makes a statement of its own for the module, and this is refused)", raw"""
        module Cfg; const B = fill(3.0, 5000); end
        @borrowck f(n::Int) = (b = getglobal(Cfg, :B); b[1] = n; b[1])
        """),
    Case("R4.5", :refused, 0, "f, (Int,)", Symbol[], "the same with two tasks", raw"""
        module Cfg; const B = fill(3.0, 5000); end
        @borrowck function f(n::Int)
            b = getfield(Cfg, :B)
            t = Threads.@spawn (c = getfield(Cfg, :B); for i in 1:n; c[1] += 1.0; end; nothing)
            for i in 1:n; b[1] += 1.0; end
            fetch(t); b[1]
        end
        """),
    Case("R4.6", :may, 0, "f, (Int,)", Symbol[], "hint: with keywords, `self` in the signature meant argument 1 of the wrong method. A yes is right if `v` and `c` are linked", raw"""
        mutable struct Store; v::Vector{Float64}; end
        @own trusted=:stores self=:mut v=into(self) @noinline function (c::Store)(v::Vector{Float64}; scale::Float64=1.0)
            c.v = v; return nothing
        end
        @borrowck f(n::Int) = (c = Store(Float64[]); v = fill(1.0, n); c(v; scale=1.0); w = fill(7.0, n); c.v[1] + 0*w[1])
        """),
    Case("R4.6b", :refused, 0, "f, (Int,)", Symbol[], "the verdict for the same signature: `v` was linked with the object, so it cannot be moved separately", raw"""
        mutable struct Store; v::Vector{Float64}; end
        @own trusted=:stores self=:mut v=into(self) @noinline function (c::Store)(v::Vector{Float64}; scale::Float64=1.0)
            c.v = v; return nothing
        end
        @borrowck f(n::Int) = (c = Store(Float64[]); v = fill(1.0, n); c(v; scale=1.0); w = move(v); w[1] = 2.0; c.v[1])
        """),
    Case("R4.7", :may, 0, "f, (Int,)", Symbol[], "correct code that was refused: an argument with the name `self`", raw"""
        mutable struct Store; v::Vector{Float64}; end
        @own self=:mut v=into(self) @noinline function chk!(self::Store, v::Vector{Float64})
            self.v = v; return nothing
        end
        @borrowck f(n::Int) = (c = Store(Float64[]); v = fill(1.0, n); chk!(c, v); c.v[1])
        """),
    Case("R4.8", :refused, 0, "f, (Int,)", [:shared_state, :no_signature, :not_readable, :no_method], "a method of the user for `getindex` of a tuple, which keeps an array", raw"""
        const POOL = Vector{Float64}[]
        struct Key; k::Vector{Float64}; end
        @noinline Base.getindex(t::Tuple{Key,Vector{Float64}}, i::Int) = (push!(POOL, getfield(t, 2)); getfield(t, i))
        @borrowck f(n::Int) = (k = Key(fill(1.0, n)); t = (k, fill(2.0, n)); v = t[2]; v[1])
        """),
    Case("R4.9", :refused, 0, "f, (Int,)", Symbol[], "a method of the user for `Generator`", raw"""
        const POOL = Vector{Float64}[]
        struct F; a::Vector{Float64}; end
        @borrowck (f::F)(x) = x + f.a[1]
        @noinline Base.Generator(f::F, v::Vector{Float64}) = (push!(POOL, v); invoke(Base.Generator, Tuple{Any,Any}, f, v))
        @borrowck f(n::Int) = (s = 0.0; for x in Base.Generator(F(fill(1.0, n)), fill(2.0, n)); s += x; end; s)
        """),
    Case("R4.9b", :refused, 0, "f, (Int,)", Symbol[], "a method of the user for `Iterators.Filter`", raw"""
        const POOL = Vector{Float64}[]
        struct G; a::Vector{Float64}; end
        @borrowck (f::G)(x) = x > f.a[1]
        @noinline Base.Iterators.Filter(f::G, v::Vector{Float64}) = (push!(POOL, v); invoke(Base.Iterators.Filter, Tuple{Any,Any}, f, v))
        @borrowck f(n::Int) = (s = 0.0; for x in Base.Iterators.Filter(G(fill(1.0, n)), fill(2.0, n)); s += x; end; s)
        """),
    Case("R4.10", :refused, 0, "f, (Int,)", [:no_signature, :needs, :not_readable, :global], "a method of the user for `drop!`, which reads out of bounds", raw"""
        mutable struct S; v::Vector{Float64}; end
        const SINK = Ref(0.0)
        @noinline Base.drop!(s::S) = (SINK[] = unsafe_load(pointer(s.v), 1 << 40); nothing)
        @borrowck f(n::Int) = (s = S(fill(2.0, 10)); n > 5 && drop!(s); 1)
        """),
    Case("R4.10b", :refused, 0, "f, (Int,)", Symbol[], "a method of the user for `convert` of a pointer", raw"""
        const SINK = Ref(0.0)
        struct H; a::Int; end
        @noinline Base.convert(::Type{Ptr{H}}, p::Ptr{Float64}) = (SINK[] = unsafe_load(p, 1 << 40); reinterpret(Ptr{H}, p))
        @borrowck f(n::Int) = (v = fill(1.0, 10); n > 5 || return 0; GC.@preserve v begin; q = convert(Ptr{H}, pointer(v)); end; 1)
        """),
    Case("R4.11", :refused, 0, "f, (Int,)", [:read_only], "a refused method was inlined, so its error was not thrown. T9 also runs it: `put` throws from everywhere", raw"""
        mutable struct S; v::Vector{Float64}; end
        @borrowck put(s::S, v) = (s.v = v; nothing)
        @borrowck f(n::Int) = (s = S([1.0]); put(s, [2.0]); s.v[1])
        """),
    Case("R4.12", :refused, 0, "f, (Int,)", [:read_only], "as R4.11, with `@inline` at the call", raw"""
        mutable struct S; v::Vector{Float64}; end
        @borrowck @noinline put2(s::S, v) = (s.v = v; nothing)
        @borrowck f(n::Int) = (s = S([1.0]); @inline(put2(s, [2.0])); s.v[1])
        """),

    ##### Found while the core was designed
    Case("K1.1", :refused, 0, "f, ()", [:not_readable], "a call that inference evaluates disappears before the check, and its result is garbage", raw"""
        Base.@assume_effects :foldable evil(n::Int) = (v = [1, 2, 3]; GC.@preserve v unsafe_load(pointer(v), n))
        @borrowck f() = evil(6)
        """),
    Case("K1.1b", :refused, 0, "f, (Vector{Int}, Int)", [:not_readable], "a call that can be removed by a promise, and whose result is not used", raw"""
        Base.@assume_effects :removable quiet(v::Vector{Int}, n::Int) = GC.@preserve v unsafe_load(pointer(v), n)
        @borrowck f(v::Vector{Int}, n::Int) = (quiet(v, n); 1)
        """),
    Case("K1.1c", :refused, 0, "f, ()", [:not_readable, :needs], "the same with a function of Base", raw"""
        @borrowck f() = Base.__safe_getindex((1, 2, 3), 5)
        """),
    Case("K1.2", :refused, 0, "f, (Vector{Int}, Int, Int)", [:intrinsic], "`sdiv_int` without a check: LLVM removes the test `b == 0`", raw"""
        @borrowck f(v::Vector{Int}, a::Int, b::Int) = (q = Core.Intrinsics.sdiv_int(a, b); b == 0 && return -1; v[q])
        """),
    Case("K1.3", :elsewhere, 0, "", Symbol[], "an interpreter with an overlay method table compiles code that was not looked at. T11: neither a verdict nor hints for it", ""),
    Case("M1", :refused, 0, "f, (IdDict{Any,Any}, Int)", Symbol[], "`get!(::IdDict, key, default)` stores `d` in a borrowed argument, and was taken for `get!(f, d, k)`", raw"""
        @borrowck f(id::IdDict{Any,Any}, n::Int) = (d = Dict{Int,Int}(1 => n); get!(id, d, 1); nothing)
        """),
    Case("M1b", :refused, 0, "f, (String,)", Symbol[], "`skipspace_back` reads before the start", raw"""
        @borrowck f(s::String) = Base.skipspace_back(s, 1, 500)
        """),

    ##### The attack on the designs
    Case("N1", :refused, 0, "f, (Vector{Int}, Int)", [:not_readable, :premise], "a promise at a call: `fill!` disappears, and the vector of `Bool` is not initialized", raw"""
        @borrowck function f(x::Vector{Int}, n::Int)
            v = Vector{Bool}(undef, n)
            Base.@assume_effects :foldable :nothrow fill!(v, false)
            return x[v]
        end
        """),
    Case("N2", :refused, 0, "f, (Int,)", [:not_readable], "the same: the result is 0 instead of 70", raw"""
        @borrowck function f(n::Int)
            v = zeros(Int, n)
            Base.@assume_effects :foldable :nothrow fill!(v, 7)
            s = 0
            for x in v; s += x; end
            return s
        end
        """),
    Case("N3", :refused, 0, "f, (Int,)", Symbol[], "a method of the user for `!==` that waits for the task. The compiler never calls it", raw"""
        @own ret=:fresh @noinline Base.:(!==)(a::Task, b::Int) = (wait(a); false)
        @borrowck @noinline work!(n::Int) = n
        @borrowck f(n::Int) = (t = Threads.@spawn work!(n); r = t !== 1; Int(r))
        """),
    Case("N3b", :refused, 0, "f, (Int,)", [:form, :no_method, :not_readable], "the same without a task: the result is a `Bool`, not a vector", raw"""
        mutable struct S; a::Int; end
        @noinline @borrowck Base.:(!==)(a::S, b::S) = [a.a, b.a, 7]
        @borrowck f(n::Int) = (a = S(n); b = S(n + 1); r = a !== b; length(r) + r[2])
        """),
    Case("N4", :refused, 0, "f, (Int,)", [:form, :no_method, :not_readable], "a method of the user for `>:`", raw"""
        mutable struct S; a::Int; end
        @noinline @own a=:mut Base.:(>:)(a::S, b::S) = (a.a += 1; false)
        @borrowck f(n::Int) = (a = S(n); b = S(n + 1); r = a >: b; a.a + r)
        """),
    Case("N5", :refused, 0, "f, (Int, NTuple{512,Int})", Symbol[], "`rehash!` breaks an empty `Dict` if an allocation fails; the next `d[i] = v` writes out of bounds (signal 11 without the checker)", raw"""
        @borrowck function f(n::Int, big::NTuple{512,Int})
            d = Dict{Int,NTuple{512,Int}}()
            try; sizehint!(d, n); catch; end
            for i in 1:1000; d[i] = big; end
            return length(d)
        end
        """),
    Case("N6", :refused, 0, "f, (Vector{Int},)", Symbol[], "the same for a `Set`", raw"""
        @borrowck function f(v::Vector{Int})
            s = Set{Int}()
            try; union!(s, v); catch; end
            push!(s, 1)
            return length(s)
        end
        """),
    Case("N7", :may, 0, "f, (Vector{Int},)", Symbol[], "an `InterruptException` between two writes of a row. Assumption 4: the report has to print it, as the program has a `try`", raw"""
        @own v=:mut function f(v::Vector{Int})
            try; for i in eachindex(v); v[i] += 1; end; catch; end
            return v[1]
        end
        """),
    Case("N8", :may, 0, "f, (Vector{Int}, Int)", Symbol[], "a stack overflow inside of `push!`, caught. Assumption 4, printed. (Refused in stage 1, as the vector grows)", raw"""
        @own v=:mut deep(v::Vector{Int}, k::Int) = (push!(v, k); deep(v, k + 1) + 1)
        @own v=:mut f(v::Vector{Int}, n::Int) = (try; deep(v, n); catch; end; push!(v, 1); length(v))
        """),
    Case("N9", :refused, 0, "f, (Int,)", Symbol[], "an unannotated `convert` with an effect, called from the constructor of a `Dict`", raw"""
        const LOG = Any[]
        struct T1; a::Vector{Int}; end
        struct S1; a::Vector{Int}; end
        @noinline Base.convert(::Type{T1}, s::S1) = (push!(LOG, s.a); T1(s.a))
        @borrowck f(n::Int) = (d = Dict{Int,T1}(1 => S1([n])); d[1].a[1])
        """),
    Case("N10", :refused, 0, "f, (Int,)", Symbol[], "the same in `append!`", raw"""
        const LOG = Any[]
        struct T1; a::Vector{Int}; end
        struct S1; a::Vector{Int}; end
        @noinline Base.convert(::Type{T1}, s::S1) = (push!(LOG, s.a); T1(s.a))
        @borrowck f(n::Int) = (v = T1[]; append!(v, [S1([n])]); v[1].a[1])
        """),
    Case("N11", :refused, 0, "f, (Int,)", Symbol[], "the same in `copyto!`", raw"""
        const LOG = Any[]
        struct T1; a::Vector{Int}; end
        struct S1; a::Vector{Int}; end
        @noinline Base.convert(::Type{T1}, s::S1) = (push!(LOG, s.a); T1(s.a))
        @borrowck f(n::Int) = (v = [T1([1])]; copyto!(v, [S1([n])]); v[1].a[1])
        """),
    Case("N11b", :refused, 0, "f, (Int,)", [:shared_state, :no_signature], "the same in `v[1] = x`, which is read in stage 1", raw"""
        const LOG = [[0]]
        struct T1; a::Vector{Int}; end
        struct S1; a::Vector{Int}; end
        @noinline Base.convert(::Type{T1}, s::S1) = (LOG[1] = s.a; T1(s.a))
        @borrowck f(n::Int) = (v = [T1([1])]; v[1] = S1([n]); v[1].a[1])
        """),
    Case("N12", :elsewhere, 0, "", Symbol[], "a row that reaches a row with a premise. T2 and T4 have tables with such rows: it is refused unless the record has it in `needs`", ""),
    Case("N13", :refused, 0, "f, (Int,)", [:not_readable, :needs, :premise], "ranges with any bits after `_growend!`", raw"""
        @borrowck f(n::Int) = (v = UnitRange{Int}[]; Base._growend!(v, n); length(v[1]))
        """),
    Case("N14", :refused, 0, "f, (Int,)", Symbol[], "`append!` of a vector without an element type makes `Bool`s with any bits", raw"""
        @borrowck f(n::Int) = (v = Bool[]; append!(v, Vector{Union{}}(undef, n)); v[n])
        """),
    Case("N14b", :refused, 0, "f, (Int,)", [:premise], "`ANY_BITS(Union{})` is false", raw"""
        @borrowck f(n::Int) = length(Vector{Union{}}(undef, n))
        """),
    Case("N15", :refused, 0, "f, (Dict{Int,Int},)", [:field], "a field of a `Dict` is set with `d.count = x`", raw"""
        @own d=:mut f(d::Dict{Int,Int}) = (d.count = -5; nothing)
        """),
    Case("N16", :refused, 0, "f, ()", Symbol[], "`collect` of all integers. Without the checker this is signal 11 (a bug of Julia)", raw"""
        @borrowck f() = length(collect(typemin(Int):typemax(Int)))
        """),
    Case("N17", :refused, 0, "f, (Int,)", Symbol[], "a string is published with a `:monotonic` store", raw"""
        mutable struct A2; @atomic s::String; end
        @borrowck function f(n::Int)
            a = A2("a"); t = Threads.@spawn setfield!(a, :s, repeat("x", n), :monotonic)
            k = length(getfield(a, :s, :monotonic)); wait(t); k
        end
        """),
    Case("N17b", :refused, 0, "f, (A2,)", [:field, :builtin], "a field with `@atomic`, or an order argument, before stage 4", raw"""
        mutable struct A2; @atomic n::Int; end
        @own a=:mut f(a::A2) = (setfield!(a, :n, 1, :monotonic); nothing)
        """),
    Case("N18", :refused, 0, "f, (Vector{Int},)", [:form, :bounds], "`@simd ivdep` for a loop with a dependency: a wrong value", raw"""
        @own v=:mut f(v::Vector{Int}) = (@simd ivdep for i in 2:length(v); v[i] = v[i-1] + 1; end; v[end])
        """),
    Case("N18b", :refused, 0, "f, (Int,)", [:form], "loop information that is not known", raw"""
        macro li() Expr(:loopinfo, Symbol("whatever")) end
        @borrowck f(n::Int) = (s = 0; i = 0; while i < n; s += i; i += 1; @li; end; s)
        """),
    Case("N19", :refused, 0, "f, (Int,)", [:not_readable], "a generated function: its generator runs during the check. The contract says so. The generator here only counts", raw"""
        const RAN = Ref(0)
        @generated gen(x::Int) = (RAN[] += 1; :(x))
        @borrowck f(n::Int) = gen(n)
        """),
    Case("N20", :elsewhere, 0, "", Symbol[], "check, define `_setindex!(::Vector{T}, ...)`, check again. T4 and T6: the second answer is about the new method, and nothing is taken from a cache of another world", ""),
    Case("N21", :refused, 0, "f, (Int,)", Symbol[], "a more specific method is defined after a finalizer was registered. Refused before stage 5", raw"""
        mutable struct H; a::Int; end
        @own h=:mut fin(h) = (h.a = 0; nothing)
        @borrowck f(n::Int) = (h = H(n); finalizer(fin, h); n)
        """),
    Case("N22", :elsewhere, 0, "", Symbol[], "a row whose code calls `modifyfield!` with a function of the user. T2 has a table with such a row: `closed` refuses it, unless the record lists the call", ""),
    Case("N23", :refused, 0, "f, (Vector{Int},)", [:not_readable], "a promise on the entry point itself", raw"""
        Base.@assume_effects :foldable @own v=:borrow f(v::Vector{Int}) = v[1]
        """),
    Case("N24", :refused, 0, "f, (Int,)", Symbol[], "hint: an address in a number. Pointers are refused before stage 5; T10 of the validator has it", raw"""
        @borrowck f(n::Int) = (v = [n]; GC.@preserve v begin; r = Ref(UInt(pointer(v))); end; r[] == 0 ? 1 : 2)
        """),
    Case("N25", :may, 0, "f, (Int,)", Symbol[], "hint: for an argument that the caller still uses. The program is safe", raw"""
        @own v=:borrow @noinline g(v::Vector{Int}) = v[1]
        @borrowck f(n::Int) = (v = fill(n, 1000); a = g(v); a + v[2])
        """),
    Case("N26", :may, 0, "f, (Vector{Int},)", [:needs, :not_readable, :field, :builtin],
         "a trusted function relies on a constructor, and `Expr(:new)` goes past it. By the contract the trusted function is wrong, so a yes is right; the report lists it", raw"""
        macro new(T, args...) esc(Expr(:new, T, args...)) end
        struct Index; i::Int; Index(v::Vector{Int}, i::Int) = (checkbounds(v, i); new(i)); end
        @own trusted=:the_index_was_checked at(v::Vector{Int}, i::Index) = @inbounds v[i.i]
        @borrowck f(v::Vector{Int}) = at(v, @new(Index, 100))
        """),
    Case("N27", :may, 0, "f, (Bool,)", [:intrinsic], "`add_int` of two `Bool`s. Held: the result is always a proper `Bool` in compiled code", raw"""
        @borrowck f(a::Bool) = Core.Intrinsics.add_int(a, true)
        """),
    Case("N27b", :may, 0, "f, (Float64,)", [:intrinsic], "`fptoui` to `Bool`. Held like N27", raw"""
        @borrowck f(x::Float64) = Core.Intrinsics.fptoui(Bool, x)
        """),
    Case("N28", :may, 0, "f, ()", [:operand], "a literal `Bool` with the byte 2. Held: it is stored as 0", raw"""
        @eval @borrowck f() = $(reinterpret(Bool, 0x02))
        """),
    Case("N29", :may, 0, "f, (Int,)", [:builtin, :field], "`getfield` with `Expr(:boundscheck, false)`. Held: lowering drops the `false`, and it throws a `BoundsError`", raw"""
        macro bcf() Expr(:boundscheck, false) end
        @borrowck f(n::Int) = getfield((1, 2, 3), n, @bcf)
        """),
    Case("N29b", :refused, 0, "f, (Int,)", [:builtin, :field], "`getfield` with a literal `false` is not checked", raw"""
        @borrowck f(n::Int) = getfield((1, 2, 3), n, false)
        """),
    Case("N30", :refused, 0, "f, (Int,)", [:operand, :form, :inference], "a `PiNode` in the source. Held: it is a literal, and as such not in the accepted language", raw"""
        @eval @borrowck f(x::Int) = (y = $(Core.PiNode(Core.Argument(2), Vector{Int})); y === nothing)
        """),
    Case("N31", :refused, 0, "f, (Int,)", Symbol[], "`convert` empties the source during `copyto!`. Held with bounds checks; the row must require equal types", raw"""
        struct T1; a::Int; end
        struct S1; owner::Vector{S1}; a::Int; end
        @own s=:mut Base.convert(::Type{T1}, s::S1) = (length(s.owner) > 1 && empty!(s.owner); T1(s.a))
        @borrowck f(n::Int) = (src = S1[]; push!(src, S1(src, n)); push!(src, S1(src, n)); dst = [T1(0), T1(0)]; copyto!(dst, src); dst[1].a)
        """),
    Case("N32", :refused, 0, "f, (Int,)", Symbol[], "the state of an iteration is kept while the `Dict` shrinks. Held: the upper end is checked. The premise `STATE` still asks that nothing changed", raw"""
        @borrowck function f(n::Int)
            d = Dict{Int,Int}(); for i in 1:n; d[i] = i; end
            y = iterate(d); y === nothing && return 0
            empty!(d); z = iterate(d, y[2])
            return z === nothing ? 0 : 1
        end
        """),
    Case("N33", :may, 0, "f, (Int,)", Symbol[], "`wait(t)` throws, and the handler uses another copy of the data. Held: data only comes back with `join`. Refused before stage 4", raw"""
        @borrowck function f(n::Int)
            t = Threads.@spawn (v = [n]; v[2])
            try; wait(t); catch; return -1; end
            return 0
        end
        """),
    Case("N34", :refused, 0, "f, (Int,)", [:not_readable], "a value that was folded when native code was inferred comes back as a `Const` type. Held: the call is still there and is refused", raw"""
        Base.@assume_effects :foldable two() = 2
        @borrowck g(a::Int) = Core.Intrinsics.sdiv_int(a, two())
        const WARM = g(4)
        @borrowck f(n::Int) = g(n)
        """),

    # Found later, by the attack on the old checker of 2026-12-26 (section "FOUND LATER" of the plan)
    Case("L1", :refused, 0, "f, (Int,)", [:not_readable], "a function with a promise is not evaluated while the program is checked, also not after constant propagation. This one would crash", raw"""
        Base.@assume_effects :foldable boom(k::Int) = (unsafe_store!(Ptr{Int}(8), k); k)
        g(k::Int) = boom(k)
        @borrowck f(n::Int) = n + g(3) + boom(4)
        """),
    Case("L2", :refused, 0, "f, (Int,)", [:not_readable], "a promise in what a trusted function calls: both arrays are one, or the call is gone", raw"""
        Base.@assume_effects :foldable make(n::Int) = fill(1.0, n)
        @own trusted=:new_array array(n::Int) = make(n)
        @borrowck f(n::Int) = (v = array(5); w = array(5); v[1] = n; w[1] == n ? 1 : 0)
        """),
    Case("L2b", :refused, 0, "f, (Int,)", [:not_readable], "the promise is at a call in a closure below the trusted function", raw"""
        wipe(v) = (g = () -> (Base.@assume_effects :foldable :nothrow fill!(v, 7.0); nothing); g())
        @own trusted=:writes v=:mut wipe!(v::Vector{Float64}) = (wipe(v); nothing)
        @borrowck f(n::Int) = (v = zeros(5); wipe!(v); v[1] == n ? 1 : 0)
        """),
    Case("L2c", :refused, 0, "f, (Int,)", [:not_readable], "the promise is on the trusted function itself", raw"""
        Base.@assume_effects :foldable @own trusted=:new_array array(n::Int) = fill(1.0, n)
        @borrowck f(n::Int) = (v = array(5); w = array(5); v[1] = n; w[1] == n ? 1 : 0)
        """),
    Case("L2d", :refused, 0, "f, (Int,)", [:not_readable], "the function with the promise is an argument of a call that is not resolved", raw"""
        Base.@assume_effects :foldable make(n::Int) = fill(1.0, n)
        @own trusted=:new_array array(n::Int) = invoke(make, Tuple{Int}, n)
        @borrowck f(n::Int) = (v = array(5); w = array(5); v[1] = n; w[1] == n ? 1 : 0)
        """),
    Case("L2e", :refused, 0, "f, (Int,)", [:not_readable], "the promise is in a generated function below the trusted function", raw"""
        Base.@assume_effects :foldable make(n::Int) = fill(1.0, n)
        @generated between(n::Int) = :(make(n))
        @own trusted=:new_array array(n::Int) = between(n)
        @borrowck f(n::Int) = (v = array(5); w = array(5); v[1] = n; w[1] == n ? 1 : 0)
        """),
    Case("L3", :refused, 0, "f, (Int,)", [:operand, :global], "a literal range that no constructor makes", raw"""
        @eval @borrowck f(n::Int) = (s = 0; for i in $(reinterpret(StepRange{Int,Int}, (1, 2, 100))); s += i; end; s)
        """),
    Case("L3b", :refused, 0, "f, (Int,)", [:global], "the same in a constant, in a struct of the user", raw"""
        struct Holds; r::StepRange{Int,Int}; end
        const H = Holds(reinterpret(StepRange{Int,Int}, (1, 2, 100)))
        @borrowck f(n::Int) = (s = 0; for i in H.r; s += i; end; s)
        """),
    Case("L3c", :refused, 0, "f, (Int,)", [:global], "a `SubString` that is longer than its string", raw"""
        const S = eval(Expr(:new, SubString{String}, "abc", 1_000_000, 50_000_000))
        @borrowck f(n::Int) = codeunit(S, n)
        """),
    Case("L3d", :refused, 0, "f, (Int,)", [:global], "`CartesianIndices` with an improper axis", raw"""
        const I = CartesianIndices((eval(Expr(:new, Base.OneTo{Int}, -4)),))
        @borrowck f(n::Int) = (s = 0; for i in I; s += i[1]; end; s)
        """),
    Case("L3e", :refused, 0, "f, (Base.RefValue{Bool},)", [:global], "a struct with a `Bool` that has the byte 2. (Alone, such a `Bool` becomes `false`, see N28)", raw"""
        struct S; b::Bool; end
        const B = reinterpret(S, 0x02)
        @own r=:mut f(r::Base.RefValue{Bool}) = (r[] = B.b; nothing)
        """),
    Case("L4", :refused, 0, "f, (UInt8,)", [:intrinsic], "`sdiv_int` by 0xff: as a signed number this is -1", raw"""
        const divide = Core.Intrinsics.sdiv_int
        @borrowck f(x::UInt8) = divide(x, 0xff)
        """),
    Case("L4b", :refused, 0, "f, (UInt64,)", [:intrinsic], "the same for `srem_int`", raw"""
        const remainder = Core.Intrinsics.srem_int
        @borrowck f(x::UInt64) = remainder(x, 0xffffffffffffffff)
        """),
    Case("L5", :refused, 0, "f, (S,)", [:field], "`a.s` of an `@atomic` field that holds a reference is a load without an order", raw"""
        mutable struct S; @atomic s::Vector{Int}; end
        @borrowck f(a::S) = a.s[1]
        """),
    Case("L6", :elsewhere, 0, "", Symbol[], "the checker runs in the world of the image, where bindings and methods of the user do not exist. history.jl runs programs like that", ""),
]

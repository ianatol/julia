# This file is a part of Julia. License is MIT: https://julialang.org/license

# Tests of the borrow checker, Compiler/src/ssair/borrowck.jl. Names of the form `cexN` refer to the holes that
# the Lean formalisation found in earlier versions of the rules.

using Test
using Core: @own

const BC = Base.Compiler

mutable struct Box; x::Any; end
mutable struct Node; next::Union{Nothing,Node}; v::Int; end
mutable struct MemBox; mem::Memory{Int}; end
mutable struct TwoMem; a::Memory{Int}; b::Memory{Int}; end
mutable struct Fin; x::Int; end
struct Imm; r::Base.RefValue{Int}; end
const GLOBAL = Box(nothing)
const GLOBALNODE = Node(nothing, 0)
@noinline opaque(@nospecialize x) = Base.inferencebarrier(identity)(x)
@noinline nodev(x::Node) = x.v

report(@nospecialize(f), @nospecialize(tt)) = only(code_borrowck(f, tt))
# statuses of the allocations of type `T`
statuses(@nospecialize(f), @nospecialize(tt), @nospecialize(T)) =
    [s.status for s in report(f, tt).sites if s.type <: T]
isdropped(s::Symbol) = s === :dropped || s === :dropped_deep
alldropped(f, tt, T) = (s = statuses(f, tt, T); !isempty(s) && all(isdropped, s))
# There may be no such allocation at all, if the optimizer got rid of it. That would test nothing.
nonedropped(f, tt, T) = (s = statuses(f, tt, T); !isempty(s) && !any(isdropped, s))
rules(f, tt) = Set(v.rule for v in report(f, tt).violations)
argflags(f, tt, i) = report(f, tt).args[i+1]
const ESC, RET, EXT, TAINT, MUT, MOVED = 0x01, 0x02, 0x04, 0x08, 0x10, 0x20
const FRESH, REXT, RTAINT = 0x01, 0x02, 0x04

old_debug = BC.BORROWCK_DEBUG[]
# Make it an error if the validator rejects a drop, or if the translation of a statement misses an operand
BC.BORROWCK_DEBUG[] = true

@testset "what is dropped" begin
    d1(n) = (v = Vector{Int}(undef, n); v[1] = 2; v[1])
    @test alldropped(d1, (Int,), Vector{Int})
    @test alldropped(d1, (Int,), Memory{Int})
    d2(n) = length(string(n))
    @test alldropped(d2, (Int,), String)
    @noinline mk(n) = zeros(n)
    @test report(mk, (Int,)).res & (FRESH | RTAINT) == FRESH
    d3(n) = (a = mk(n); b = copy(a); a[1] + b[1])
    @test alldropped(d3, (Int,), Vector{Float64})
    # on each branch
    d4(n) = (a = mk(n); n > 3 ? a[1] : a[2] + 1)
    @test alldropped(d4, (Int,), Vector{Float64})
    # in a loop, each instance
    d5(n) = (s = 0.0; for i in 1:n; a = mk(i); s += a[1]; end; s)
    @test alldropped(d5, (Int,), Vector{Float64})
    # nothing is dropped twice or after a move to the caller
    d6(n) = (a = mk(n); a[1] = 2; a)
    @test statuses(d6, (Int,), Vector{Float64}) == [:returned]
    # an argument belongs to the caller
    d7(a) = (a[1] = 1; nothing)
    @test isempty(report(d7, (Vector{Int},)).sites)
    @test argflags(d7, (Vector{Int},), 1) & (ESC | RET | EXT | TAINT) == 0
end

@testset "types that are never freed" begin
    t1() = (t = Task(() -> 1); t.sticky = false; nothing)
    @test nonedropped(t1, (), Task) || isempty(statuses(t1, (), Task))
    fin(n) = (x = Fin(n); finalizer(opaque, x); x.x)
    @test nonedropped(fin, (Int,), Fin)
    # immutable objects have no identity
    im(n) = (x = Ref(n); y = Imm(x); opaque(1); y.r[])
    @test !any(s -> s.type === Imm && isdropped(s.status), report(im, (Int,)).sites)
    sym(n) = Symbol(string(n)) === :a
    @test isempty(statuses(sym, (Int,), Symbol))
end

@testset "counterexamples" begin
    # 1: a callee stores an external reference into its argument
    @noinline c1f(x) = (x.x = GLOBAL; nothing)
    @test argflags(c1f, (Box,), 1) & EXT != 0
    c1(n) = (x = Box(nothing); c1f(x); v = x.x::Box; y = Node(nothing, n); v.x = y; nothing)
    @test nonedropped(c1, (Int,), Node)
    # 2: the result of a call, or of a load from an argument, may be external
    @noinline c2f(x) = GLOBAL
    c2(n) = (x = Box(nothing); v = c2f(x); y = Node(nothing, n); v.x = y; nothing)
    @test nonedropped(c2, (Int,), Node)
    c2b(b, n) = (v = b.x::Box; y = Node(nothing, n); v.x = y; nothing)
    @test nonedropped(c2b, (Box, Int), Node)
    # 3: the escape of an instance is not undone by the next one
    function c3(n)
        local x = Box(nothing)
        for i in 1:n
            GLOBAL.x = x
            y = x.x
            x = Box(y)
        end
        v = x.x
        z = Node(nothing, n)
        v isa Box && (v.x = z)
        nothing
    end
    @test nonedropped(c3, (Int,), Node)
    # 4a: two owners of one buffer
    c4a(n) = (m = Memory{Int}(undef, n); a = MemBox(m); b = MemBox(m); opaque(1);
              x = a.mem[1]; opaque(2); x + b.mem[2])
    @test count(==(:dropped_deep), statuses(c4a, (Int,), MemBox)) <= 1
    # 4b: a callee stores one buffer into both of its arguments
    @noinline c4bf(x, y, n) = (m = Memory{Int}(undef, n); x.mem = m; y.mem = m; nothing)
    @test argflags(c4bf, (MemBox, MemBox, Int), 1) & TAINT != 0
    @test argflags(c4bf, (MemBox, MemBox, Int), 2) & TAINT != 0
    # 4d: a buffer that is still in use
    c4d(n) = (m = Memory{Int}(undef, n); m[1] = 1; a = MemBox(m); opaque(1); a.mem = m; opaque(2); m)
    @test !(:dropped_deep in statuses(c4d, (Int,), MemBox))
    @test nonedropped(c4d, (Int,), Memory{Int})
    # 6: a callee rearranges the graph of its argument
    @noinline c6f(x) = ((x.x::Box).x = (x.x::Box).x::Node; nothing)
    @test argflags(c6f, (Box,), 1) & ESC != 0
    # 8: exception handlers
    c8(n) = (x = Node(nothing, n); try opaque(x) catch; end; x.v)
    r = report(c8, (Int,))
    @test r.args === nothing && isempty(r.sites)
    # 9: one object stored into two arguments
    @noinline c9f(x, y) = (b = Box(nothing); x.x = b; y.x = b; nothing)
    @test argflags(c9f, (Box, Box), 1) & EXT != 0
    @test argflags(c9f, (Box, Box), 2) & EXT != 0
    c9(n) = (x = Box(nothing); y = Box(nothing); c9f(x, y); c = Node(nothing, n); (x.x::Box).x = c;
             opaque(1); ((y.x::Box).x::Node).v)
    @test nonedropped(c9, (Int,), Node)
    # 10: one object stored into an argument and returned
    @noinline c10f(x) = (b = Box(nothing); x.x = b; b)
    f = argflags(c10f, (Box,), 1)
    @test f & RET != 0 || (f & EXT != 0 && report(c10f, (Box,)).res & REXT != 0)
    c10(n) = (x = Box(nothing); v = c10f(x); u = x.x::Box; c = Node(nothing, n); u.x = c; opaque(1); (v.x::Node).v)
    @test nonedropped(c10, (Int,), Node)
    # 11: the result is a new object around an argument
    @noinline c11f(x) = Box(x)
    c11(n) = (v = c11f(nothing); y = Node(nothing, n); v.x = y; opaque(1); (v.x::Node).v)
    @test c11(5) == 5
    @test all(s -> !isdropped(s.status) || occursin("after", s.reason), report(c11, (Int,)).sites)
end

@testset "aliasing" begin
    # through fields
    a1(n) = (x = Node(nothing, n); b = Box(x); y = b.x::Node; b.x = nothing; opaque(1); y.v)
    r = report(a1, (Int,))
    @test a1(3) == 3
    # through a view
    a2(n) = (a = zeros(n); v = view(a, 2:n); opaque(1); v)
    @test nonedropped(a2, (Int,), Vector{Float64})
    # reshape and wrap share the buffer
    a3(n) = (a = zeros(n); b = reshape(a, 1, n); b)
    @test nonedropped(a3, (Int,), Memory{Float64})
    a4(n) = (m = Memory{Int}(undef, n); a = Base.wrap(Array, m, (n,)); b = Base.wrap(Array, m, (n,)); a[1] = 1; opaque(1); b)
    @test nonedropped(a4, (Int,), Memory{Int})
    # closures
    a5(n) = (x = Node(nothing, n); () -> x.v)
    @test nonedropped(a5, (Int,), Node)
    a6(n) = (x = Node(nothing, n); GLOBAL.x = () -> x.v; nothing)
    @test nonedropped(a6, (Int,), Node)
    # a string from the memory of an array
    a7(n) = (v = Vector{UInt8}(undef, n); fill!(v, 0x61); String(v))
    @test a7(3) == "aaa"
    # `jl_genericmemory_to_string` may return an alias. (On the path that copies, the memory is dropped.)
    a7b(m::Memory{UInt8}) = ccall(:jl_genericmemory_to_string, Ref{String}, (Any, Int), m, length(m))
    @test argflags(a7b, (Memory{UInt8},), 1) & RET != 0
    a7c(n) = (m = Memory{UInt8}(undef, n); fill!(m, 0x61); ccall(:jl_genericmemory_to_string, Ref{String}, (Any, Int), m, n))
    @test nonedropped(a7c, (Int,), Memory{UInt8})
    # tasks run later
    a8(n) = (x = Node(nothing, n); t = @async x.v; t)
    @test nonedropped(a8, (Int,), Node)
    a9(n) = (x = Node(nothing, n); fetch(Threads.@spawn x.v)::Int)
    @test nonedropped(a9, (Int,), Node)
    # an exception carries it out
    a10(n) = (x = Node(nothing, n); n > 100 && throw(x); x.v)
    @test a10(1) == 1
    @test all(!=(:dropped), statuses(n -> throw(Node(nothing, n)), (Int,), Node))
end

@testset "loops" begin
    # the previous instance stays live
    function l1(n)
        a = Node(nothing, 0); s = 0
        for i in 1:n
            b = Node(nothing, i)
            opaque(1)
            s += a.v
            a = b
        end
        s + a.v
    end
    @test l1(10) == sum(0:9) + 10
    # swap
    function l2(n)
        a = Node(nothing, 1); b = Node(nothing, 2)
        for i in 1:n
            a, b = b, a
            a.v += i
        end
        a.v - b.v
    end
    @test l2(3) == (let a = 1, b = 2; for i in 1:3; a, b = b, a; a += i; end; a - b; end)
    # a list that keeps everything
    function l3(n)
        h = nothing
        for i in 1:n
            h = Node(h, i)
        end
        s = 0
        while h !== nothing
            s += h.v
            h = h.next
        end
        s
    end
    @test l3(10) == 55
    # a value from the iteration before
    function l4(n)
        local prev = zeros(1); s = 0.0
        for i in 1:n
            cur = fill(Float64(i), 2)
            s += prev[1]
            prev = cur
        end
        s
    end
    @test l4(4) == 6.0
end

@testset "raw pointers" begin
    p1(n) = (a = zeros(UInt8, n); GC.@preserve a (p = pointer(a); unsafe_store!(p, 0x07); opaque(1); unsafe_load(p)))
    @test p1(3) === 0x07
    for d in report(p1, (Int,)).sites
        @test !isdropped(d.status) || startswith(d.reason, "after")
    end
    # references copied as bytes
    @noinline readfirst(d) = (d[1]::Node).v
    for copyit in ((d, s) -> ccall(:memmove, Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t), pointer(d), pointer(s), sizeof(Int)),
                   (d, s) -> ccall(:memcpy, Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t), pointer(d), pointer(s), sizeof(Int)),
                   (d, s) -> ccall(:nosuchfunction, Cvoid, (Ptr{Cvoid}, Ptr{Cvoid}), pointer(d), pointer(s)),
                   (d, s) -> unsafe_copyto!(pointer(d), pointer(s), 1),
                   (d, s) -> unsafe_copyto!(d, 1, s, 1, 1),
                   (d, s) -> unsafe_store!(Ptr{Ptr{Cvoid}}(pointer(d)), unsafe_load(Ptr{Ptr{Cvoid}}(pointer(s)))))
        p3(n) = (x = Node(nothing, n); s = Memory{Node}(undef, 1); s[1] = x; d = Memory{Node}(undef, 1);
                 GC.@preserve s d copyit(d, s); readfirst(d))
        r = report(p3, (Int,))
        # nothing in `r` may free `x` before `readfirst` is done
        reads = findlast(st -> Base.isexpr(st, :invoke) && st.args[1].def.def.name === nameof(readfirst),
                         only(Base.code_ircode(p3, (Int,)))[1].stmts.stmt)
        for d in r.sites
            d.type === Node && isdropped(d.status) || continue
            @test parse(Int, match(r"%(\d+)", d.reason)[1]) >= reads
        end
    end
    # bytes that are not references do not tie the two buffers together
    p4(a) = copy(a)
    @test report(p4, (Vector{Int},)).res & (FRESH | RTAINT) == FRESH
    @test argflags(p4, (Vector{Int},), 1) == 0
    # the pointer itself keeps it, even without `GC.@preserve`
    p2(n) = (a = zeros(UInt8, n); pointer(a))
    @test nonedropped(p2, (Int,), Memory{UInt8})
end

# Found by review; each of these used to free something that was in use.
mutable struct LateMem; v::Int; m::Memory{Int}; LateMem(v) = new(v); end
@noinline latemem!(x::LateMem, n) = (x.m = Memory{Int}(undef, n); fill!(x.m, 7); nothing)
@noinline boxedsum(b::Box) = sum(b.x::Memory{Int})
keep_from_c(p::Ptr{Cvoid})::Ptr{Cvoid} = (GLOBAL.x = (unsafe_pointer_to_objref(p)::Box).x; C_NULL)
@testset "references that move behind the back of the analysis" begin
    # `unsafe_store!` puts an external object into a local buffer
    h1(g::Node, n) = (a = Memory{Any}(undef, 1); GC.@preserve a unsafe_store!(Ptr{Any}(pointer(a)), g);
                      v = a[1]::Node; v.next = Node(nothing, n); nodev(v))
    @test nonedropped(h1, (Node, Int), Node)
    # a buffer that a callee created has the loan of the argument it was stored in, and has two owners here
    h2(n) = (x = LateMem(n); latemem!(x, n); y = Box(x.m); s = boxedsum(y); s + sum(x.m))
    @test h2(3) == 42
    @test count(==(:dropped_deep), [statuses(h2, (Int,), LateMem); statuses(h2, (Int,), Box)]) <= 1
    # an integer can be the address of anything
    h3(u::UInt, c::Bool, n) = (a = Node(nothing, n); v = c ? unsafe_pointer_to_objref(Ptr{Cvoid}(u))::Node : a;
                               v.next = Node(nothing, n); nodev(v))
    @test count(isdropped, statuses(h3, (UInt, Bool, Int), Node)) <= 1
    # C code can copy references, or call back into Julia code that keeps them
    h4(n) = (s = Box(Node(nothing, n)); d = Box(nothing);
             GC.@preserve s d ccall(:bcopy, Cvoid, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t),
                                    pointer_from_objref(s), pointer_from_objref(d), sizeof(Int));
             opaque(1); nodev(d.x::Node))
    @test h4(9) == 9
    @test nonedropped(h4, (Int,), Node)
    h5(n) = (b = Box(Node(nothing, n)); f = @cfunction(keep_from_c, Ptr{Cvoid}, (Ptr{Cvoid},));
             p = pointer_from_objref(b);
             GC.@preserve b ccall(:bsearch, Ptr{Cvoid}, (Ptr{Cvoid}, Ptr{Cvoid}, Csize_t, Csize_t, Ptr{Cvoid}), p, p, 1, 8, f);
             nothing)
    h5(8)
    @test (GLOBAL.x::Node).v == 8
    @test nonedropped(h5, (Int,), Node)
    # but buffers and `Ref`s of plain bits are borrowed
    h6(n) = (v = zeros(UInt8, n); r = Ref{Cint}(0); o = Ref{Ptr{Cvoid}}(C_NULL);
             ccall(:nosuchfunction, Cvoid, (Ptr{UInt8}, Ref{Cint}, Ref{Ptr{Cvoid}}), v, r, o); v[1] + r[])
    @test alldropped(h6, (Int,), Union{Vector{UInt8},Memory{UInt8},Ref})
end

mutable struct ConstFlag; const flag::Bool; x::Int; end
@testset "last use in a branch" begin
    # `flag` cannot change, so it is only read by the branch itself
    @noinline mkflag(n) = ConstFlag(n > 3, n)
    k1(n) = (x = mkflag(n); f = x.flag; opaque(1); f ? n : -n)
    @test alldropped(k1, (Int,), ConstFlag)
    @test k1(3) == -3 && k1(4) == 4
end

struct Bits; a::Int; b::Bool; Bits(@nospecialize(a), b) = new(a, b); end
@testset "unboxing" begin
    # `new` reads its operand, even if the result holds no reference
    b1(r::Base.RefValue{Any}) = Bits(r[], true)
    @test b1(Ref{Any}(3)) === Bits(3, true)
    @test report(b1, (Base.RefValue{Any},)).args !== nothing
end

struct RecImm; parent::Union{Nothing,RecImm}; x::Int; end
@testset "recursive immutable types" begin
    r1(x::RecImm) = x.parent
    @test report(r1, (RecImm,)).args !== nothing
    @test BC.bck_holds_buf(RecImm)
    @test !BC.bck_holds_buf(Union{Nothing,Tuple{Node,Int}})
end

@testset "growth" begin
    g1(n) = (v = Int[]; for i in 1:n; push!(v, i); end; s = 0; for x in v; s += x; end; s)
    @test g1(100) == 5050
    g2(n) = (d = Dict{Int,String}(); for i in 1:n; d[i] = string(i); end; sum(length, values(d)))
    @test g2(100) == 192
    g3(n) = (v = Any[]; for i in 1:n; push!(v, Ref(i)); end; sum(x -> (x::Base.RefValue{Int})[], v))
    @test g3(100) == 5050
end

@testset "@own" begin
    @own x=:borrow ret=:fresh function o1(x) copy(x) end
    @test o1([1]) == [1]
    @test isempty(rules(o1, (Vector{Int},)))
    @own x=:borrow o2(x) = (GLOBAL.x = x; nothing)
    @test :own_signature in rules(o2, (Vector{Int},))
    @test report(o2, (Vector{Int},)).args === nothing
    @own x=:borrow function o3(x) x.x = Ref(1); nothing end
    @test :own_signature in rules(o3, (Box,))
    @own x=:mut function o4(x) x.x = Ref(1); nothing end
    @test isempty(filter(==(:own_signature), rules(o4, (Box,))))
    @own x=:mut y=:borrow function o5(x, y) x.x = y; nothing end
    @test :own_signature in rules(o5, (Box, Box))
    @own x=:borrow y=:borrow ret=:x function o6(x, y) y end
    @test :own_signature in rules(o6, (Box, Box))
    @own x=:borrow y=:borrow ret=:x function o7(x, y) x end
    @test isempty(rules(o7, (Box, Box)))
    @own x=:move function o8(x) GLOBAL.x = x; nothing end
    @test isempty(rules(o8, (Box,)))
    @test argflags(o8, (Box,), 1) & (ESC | MOVED) == ESC | MOVED
    @own x=:move function o9(x) nothing end
    @test argflags(o9, (Box,), 1) & ESC != 0 # as stated, even though it does not
    @own nosuch=:borrow function o10(x) nothing end
    @test :own_signature in rules(o10, (Box,))
    @own ret=:fresh o11(x) = GLOBAL
    @test :own_signature in rules(o11, (Box,))
    @own x=:borrow function o12(x) try opaque(x) catch; end; nothing end
    @test :own_signature in rules(o12, (Box,))
    @own x=:borrow ret=:x o13(x::T) where {T<:Box} = x
    @test isempty(rules(o13, (Box,)))
    for ex in (:(@own x=:borrow), :(@own), :(@own 1 f(x) = x), :(@own x=1 f(x) = x), :(@own x=:borrow @inline f(x) = x))
        @test_throws Exception macroexpand(Main, ex)
    end
end

# recursion
@noinline rec0(x, n) = n == 0 ? x.v : rec0(x, n - 1) + 1
u0(n) = rec0(Node(nothing, n), n)
@own x=:borrow function rec1(x, n) @noinline; n == 0 ? x.v : rec1(x, n - 1) + 1 end
u1(n) = rec1(Node(nothing, n), n)
# mutual recursion
@own x=:borrow function reca(x, n) @noinline; n == 0 ? x.v : recb(x, n - 1) + 1 end
@own x=:borrow function recb(x, n) @noinline; n == 0 ? x.v : reca(x, n - 1) + 1 end
u2(n) = reca(Node(nothing, n), n)
# one bad body discards the assumptions for all
@own x=:borrow function recc(x, n) @noinline; n == 0 ? x.v : recd(x, n - 1) + 1 end
@own x=:borrow function recd(x, n) @noinline; GLOBAL.x = x; n == 0 ? x.v : recc(x, n - 1) + 1 end
u3(n) = recc(Node(nothing, n), n)
# an unannotated member of the cycle gives no guarantee
@own x=:borrow function rece(x, n) @noinline; n == 0 ? x.v : recf(x, n - 1) + 1 end
@noinline recf(x, n) = (GLOBAL.x = x; n == 0 ? x.v : rece(x, n - 1) + 1)
u4(n) = rece(Node(nothing, n), n)
@testset "@own and recursion" begin
    @test nonedropped(u0, (Int,), Node)
    @test alldropped(u1, (Int,), Node)
    @test u1(3) == 6
    @test alldropped(u2, (Int,), Node)
    @test nonedropped(u3, (Int,), Node)
    @test nonedropped(u4, (Int,), Node)
end

@testset "@borrowck" begin
    getrule(f, args...) = try f(args...); :none catch e; e isa BorrowCheckError ? e.rule : rethrow() end
    @borrowck s_ok(n) = (a = zeros(n); a[1] = 3; x = a[1]; drop!(a); x)
    @test s_ok(2) == 3.0
    @borrowck s_ret(n) = (a = zeros(n); a[1] = 1; a)
    @test s_ret(2) == [1.0, 0.0]
    @borrowck s_uad(n) = (a = zeros(n); drop!(a); a[1])
    @test getrule(s_uad, 2) === :use_after_drop
    @borrowck s_uadalias(n) = (a = zeros(n); b = borrow(a); drop!(a); b[1])
    @test getrule(s_uadalias, 2) === :use_after_drop
    @borrowck s_dd(n) = (a = zeros(n); drop!(a); drop!(a); nothing)
    @test getrule(s_dd, 2) === :double_drop
    @borrowck s_retd(n) = (a = zeros(n); b = borrow(a); drop!(a); b)
    @test getrule(s_retd, 2) === :return_of_dropped
    @borrowck s_dropcond(n) = (a = zeros(n); n > 1 && drop!(a); a[1])
    @test getrule(s_dropcond, 1) === :use_after_drop
    @borrowck s_droparg(a) = (drop!(a); nothing)
    @test getrule(s_droparg, [1]) === :drop_not_owned
    @borrowck s_uam(n) = (a = zeros(n); GLOBAL.x = move(a); a[1])
    @test getrule(s_uam, 2) === :use_after_move
    @borrowck s_move(n) = (a = zeros(n); GLOBAL.x = move(a); nothing)
    @test getrule(s_move, 2) === :none
    @borrowck s_moveloop(n) = (a = zeros(3); for i in 1:n; GLOBAL.x = move(a); end; nothing)
    @test getrule(s_moveloop, 2) === :use_after_move
    @borrowck s_movefresh(n) = (for i in 1:n; a = zeros(i); GLOBAL.x = move(a); end; nothing)
    @test getrule(s_movefresh, 2) === :none
    @borrowck s_movearg(a) = (GLOBAL.x = move(a); length(a))
    @test getrule(s_movearg, [1]) === :use_after_move
    @borrowck s_esc(n) = (a = zeros(n); GLOBAL.x = a; nothing)
    @test getrule(s_esc, 2) === :escape
    @borrowck s_mut(n) = (a = zeros(n); m = borrow_mut(a); a[1] = 2; m[1] = 1; nothing)
    @test getrule(s_mut, 2) === :aliased_mut
    @borrowck s_mutok(n) = (a = zeros(n); m = borrow_mut(a); m[1] = 1; a[1] = 2; nothing)
    @test getrule(s_mutok, 2) === :none
    @borrowck s_shared(n) = (a = zeros(n); b = borrow(a); m = borrow_mut(a); m[1] = 1; b[1])
    @test getrule(s_shared, 2) === :aliased_mut
    @borrowck s_reborrow(n) = (a = zeros(n); m = borrow_mut(a); k = borrow_mut(m); k[1] = 1; m[1] = 2; a[1])
    @test getrule(s_reborrow, 2) === :none
    @borrowck s_reborrowbad(n) = (a = zeros(n); m = borrow_mut(a); k = borrow_mut(m); m[1] = 1; k[1] = 2; nothing)
    @test getrule(s_reborrowbad, 2) === :aliased_mut
    # a part of something that was moved
    @borrowck s_movepart(n) = (x = Node(nothing, n); b = Box(x); GLOBAL.x = move(b); x.v)
    @test getrule(s_movepart, 2) === :use_after_move
    @borrowck s_try(n) = try zeros(n) catch; zeros(0) end
    @test getrule(s_try, 2) === :unsupported
    @borrowck @own a=:borrow s_own(a) = (GLOBAL.x = a; nothing)
    @test getrule(s_own, [1]) === :own_signature
    # callers can handle the error, so inference must not have concluded that there is none
    s_caller(n) = try s_uad(n); 1 catch e; e::BorrowCheckError; 2 end
    @test s_caller(3) == 2
    # a rejected body can be inlined
    s_wrapped(n; kw=1) = s_kw(n; kw)
    @borrowck s_kw(n; kw=1) = (a = zeros(n); drop!(a); a[1] + kw)
    @test getrule(s_wrapped, 2) === :use_after_drop
    ir = only(Base.code_ircode(s_uad, (Int,)))[1]
    @test ir.cfg.blocks[1].preds == [0]
    # where it is
    e = try s_uad(3) catch e; e end
    @test e.line > 0
    @test occursin("use_after_drop", sprint(showerror, e))
    @test_throws ArgumentError macroexpand(Main, :(@borrowck x + 1))
    # without `@borrowck`, these do nothing
    plain(n) = (a = zeros(n); drop!(a); move(a); a[1])
    @test plain(1) == 0.0
end

@testset "validator" begin
    # It must reject drops that are not justified
    function state(f, tt)
        m = only(methods(f, tt))
        interp = BC._default_interp(Base.get_world_counter())
        mi = Base.method_instance(f, tt)
        return BC.bck_reflect(interp, mi).st
    end
    accepted(st, d) = (BC.BORROWCK_DEBUG[] = false; r = BC.bck_validated_drops(st, [d]); BC.BORROWCK_DEBUG[] = true; !isempty(r))
    v1(n) = (x = Node(nothing, n); opaque(1); y = nodev(x); opaque(2); y)
    st = state(v1, (Int,)); p = st.p
    site = only(p.sites)
    good = only(BC.bck_place_drops(st))
    @test accepted(st, good)
    a = site - p.nargs
    for pos in 1:p.nstmts
        # before the last use, or before the allocation
        pos < good.pos && @test !accepted(st, BC.BDrop(site, false, pos))
    end
    # twice
    BC.BORROWCK_DEBUG[] = false
    @test length(BC.bck_validated_drops(st, [good, BC.BDrop(site, false, good.pos + 1)])) <= 1
    BC.BORROWCK_DEBUG[] = true
    # something that escaped
    v2(n) = (x = Node(nothing, n); GLOBAL.x = x; opaque(1); nothing)
    st = state(v2, (Int,)); p = st.p; site = only(p.sites)
    @test isempty(BC.bck_place_drops(st))
    @test !any(pos -> accepted(st, BC.BDrop(site, false, pos)), 1:p.nstmts)
    # something that is returned
    v3(n) = (x = Node(nothing, n); nodev(x); x)
    st = state(v3, (Int,)); p = st.p; site = only(p.sites)
    @test !any(pos -> accepted(st, BC.BDrop(site, false, pos)), 1:p.nstmts)
    # not an allocation
    @test !accepted(st, BC.BDrop(1, false, 1))
end

@testset "reports and certificates" begin
    f(n) = (a = zeros(n); a[1])
    s = sprint(show, MIME("text/plain"), report(f, (Int,)))
    @test occursin("dropped", s)
    text = sprint(io -> BC.export_certificate(io, f, (Int,)))
    lines = split(text, '\n'; keepempty=false)
    @test first(lines) == "borrowck 1" && last(lines) == "end"
    @test any(startswith("drop "), lines)
    @test any(startswith("alloc "), lines)
    @test allunique(split(l)[2] for l in lines if startswith(l, "loans "))
end

BC.BORROWCK_DEBUG[] = old_debug

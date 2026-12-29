# From audit records to rows, by the parts of records.jl: which text a thing in the code has, what needs a reason, and what a record can say:
#
#     julia test/borrowck/core/record_parts.jl
#
# records.jl has whole records. Here is what none of them has, as mutants.jl had found a change that nothing noticed. The one method that is
# defined in Base is deleted again.
using Test
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
isassigned(BorrowCoreTest.CORE) || load_core()

module RecordParts
using Test
using ..BorrowCoreTest: BorrowCoreTest, C
const BC = BorrowCoreTest.CORE[]
const S, L, A = Core.SSAValue, Core.SlotNumber, Core.Argument
E(head, args...) = Expr(head, args...)
G(m, name) = GlobalRef(m, name)

module Names
const data = 0x07
const func = sin
const single = nothing
const mod = Base
global variable = 1
const NT = 5
struct Plain; x::Int; y::Vector; end
mutable struct Mut; x::Int; const y::Int; @atomic z::Int; end
primitive type Bits256 256 end
abstract type Abs end
struct NoFields end
f(x) = x
g(x::Vector{TT}, y::SS) where {TT,SS} = 1
inb(v) = (w = @inbounds v[1]; g(v); Core.memoryrefget)
gone(x) = 1
# constants whose names lowering could have made, with one value or two
for (name, value) in (("#1#k", 5), ("#2#k", 5), ("#3#k", 6), ("#1#l", 6)); Core.eval(@__MODULE__, Expr(:const, Expr(:(=), Symbol(name), value))); end
for (name, ks) in ((:k12, ("#1#k", "#2#k")), (:k13, ("#1#k", "#3#k")), (:k3, ("#3#k",)), (:k1l, ("#1#k", "#1#l"))); Core.eval(@__MODULE__, :($name() = ($((GlobalRef(@__MODULE__, Symbol(k)) for k in ks)...), 1))); end
plain(x) = x
calls_c(x) = ccall(:srand, Cvoid, (Cuint,), x)
calls_c2(x) = ccall(:srand, Cvoid, (Cuint,), x)
calls_c3(x) = ccall(:rand, Cint, ())
Base.@assume_effects :nothrow promised(x) = x
promise(x) = 1
@generated gen(x) = :x
Core.eval(@__MODULE__, Expr(:const, :later))    # a constant without a value
include_string(@__MODULE__, "file1() = 1", "/a/b/c.jl"); include_string(@__MODULE__, "file2() = 1", "a\\b\\d.jl"); include_string(@__MODULE__, "file3() = 1", "e.jl")
end
const N = "RecordParts.Names"

text(f, args...) = (w = BC.RecordWriter(); invokelatest(f, w, args...); BC.record_text(w))
value(x) = text(BC.record_value, x)
type(x) = text(BC.record_type, x)
"A source with this code"
function source(stmts...; flags=nothing)
    src = copy(only(code_lowered(Names.f, (Int,))))
    src.code = Any[stmts...]
    src.ssaflags = flags === nothing ? zeros(UInt32, length(stmts)) : UInt32[flags...]
    return src
end

@testset "the parts of records" begin

@testset "names" begin
    for c in " \"'(),{|}\x7f\x01\n"
        @test BC.record_word("a$(c)b") == "'61" * string(UInt8(c); base=16, pad=2) * "62'"
    end
    @test BC.record_word("") == "''" && BC.record_word("a!b#c%é~") == "a!b#c%é~" && BC.record_word("!") == "!" && BC.record_word("~") == "~"
    plain(x) = BC.record_plain_name(Symbol(x))
    @test plain("#1") == "#%" && plain("#s1") == "#%" && plain("#12#13#") == "#%#%#" && plain("#s") == "#s" && plain("a#") == "a#" && plain("#t1") == "#t1" && plain("#a1") == "#a1" && plain("s1") == "s1" &&
          plain("#0") == "#%" && plain("#9") == "#%" && plain("#/") == "#/" && plain("#:") == "#:" && plain("#sx") == "#sx" && plain("#s1x2") == "#%x2"
    w = BC.RecordWriter()
    foreach(s -> BC.record_name(w, Symbol(s)), ("a", "#1", "#2", "#1", "#3", "#2"))
    @test BC.record_text(w) == "a#%%1#%%2#%%1#%%3#%%2"
    @test BC.record_module(Base) == "Base" && BC.record_module(Core) == "Core" && BC.record_module(Core.Intrinsics) == "Core.Intrinsics" && BC.record_module(Base.Iterators) == "Base.Iterators" && BC.record_module(Main) == "Main" && BC.record_module(Names) == N
    # there is an end
    w = BC.RecordWriter()
    BC.record_put(w, "a"^4_000_000)
    @test_throws "too long" BC.record_put(w, "a")
end

@testset "types" begin
    T, W = TypeVar(:T), TypeVar(:W, Union{}, Integer)
    for (t, want) in Any[
        (Union{}, "Union{}"), (Int, "Core.Int64"), (Any, "Core.Any"), (T, "?T"), (Vector{Int}, "Core.Array{Core.Int64,1}"), (Vector, "Core.Array{T1,1} where T1"), (Array, "Core.Array{T1,T2} where T2 where T1"),
        (Vector{<:Integer}, "Core.Array{T1,1} where T1<:Core.Integer"), (Vector{>:Int}, "Core.Array{T1,1} where T1>:Core.Int64"), (Ref{T} where Int<:T<:Real, "Core.Ref{T1} where T1>:Core.Int64<:Core.Real"),
        (Pair{T,T} where T, "Core.Pair{T1,T1} where T1"), (Tuple{Vector{T} where T,T} where T, "Core.Tuple{Core.Array{T2,1} where T2,T1} where T1"), (Tuple{}, "Core.Tuple{}"), (Tuple, "Core.Tuple{Vararg{Core.Any}}"),
        (Vararg, "Vararg{}"), (Vararg{Int}, "Vararg{Core.Int64}"), (Vararg{Int,T}, "Vararg{Core.Int64,?T}"), (Vararg{Any,3}, "Vararg{Core.Any,3}"), (NTuple{2,Int}, "Core.Tuple{Core.Int64,Core.Int64}"), (Type{Int}, "Type{Core.Int64}"),
        (Core.TypeEgal{Int}, "TypeEgal{Core.Int64}"), (Type, "Type{T1} where T1"), (Val{:a}, "Base.Val{:a}"), (Val{0x01}, "Base.Val{Core.UInt8(1)}"), (Val{(1, true)}, "Base.Val{(1,true,)}"),
        (Union{Int,Vector{T}} where T, "Union{Core.Array{T1,1},Core.Int64} where T1"), (typeof(sin), "Base.#sin"), (Names.Plain, "$N.Plain")]
        @test type(t) == want
    end
    # the order of a union says nothing, and each type stays with its text
    for t in (Union{Int8,Int16,Int32,Int64,UInt8,String,Symbol}, Union{Vector{Int},Vector{Int8},Matrix{Int},Nothing})
        parts = Base.uniontypes(t)
        @test type(t) == "Union{" * join(sort!(map(type, parts)), ",") * "}"
    end
    keys, also = ["c", "a", "b", "a"], Any[1, 2, 3, 4]
    @test BC.record_sort!(keys, also) == ["a", "a", "b", "c"] && also == [2, 4, 3, 1]
    @test_throws "a type of the kind" type(1)
    # what a type was seen for
    w = BC.RecordWriter()
    BC.record_type(w, Tuple{Vector{Int},Type{Names.Plain}})
    @test w.seen == Core.TypeName[Tuple.name, Array.body.body.name, Int.name, Names.Plain.name]
end

struct Undef; x::Int; y::Any; Undef(x) = new(x); end
@testset "values" begin
    c = source(E(:call, G(Core, :isa), A(2), G(Core, :Int)), Core.ReturnNode(S(1)))
    undefs = Vector{Any}(undef, 2); undefs[1] = 5
    for (x, want) in Any[
        (1, "1"), (true, "true"), (nothing, "nothing"), (:a, ":a"), (Symbol("#1"), ":#%%1"), ("a\"b", "\"3:a\"b\""), ("é", "\"2:é\""), (Base, "module Base"), (S(3), "%3"), (L(3), "_3"), (A(3), "arg3"), (Core.GotoNode(3), "goto 3"),
        (Core.GotoIfNot(S(1), 3), "goto 3 if not %1"), (Core.ReturnNode(S(1)), "return %1"), (Core.ReturnNode(), "return "), (Core.NewvarNode(L(2)), "newvar 2"), (Core.EnterNode(5), "enter 5 "), (Core.EnterNode(5, S(2)), "enter 5 %2"),
        (QuoteNode(:a), "quote(:a)"), (QuoteNode(QuoteNode(1)), "quote(quote(1))"), (LineNumberNode(3), ""), (Core.svec(1, :a), "svec(1,:a,)"), (Core.svec(), "svec()"), ([1, 2], "Core.Array{Core.Int64,1}(2,)[1,2,]"),
        ([1 2], "Core.Array{Core.Int64,2}(1,2,)[1,2,]"), (undefs, "Core.Array{Core.Any,1}(2,)[5,undef,]"), (Memory{Int}([1]), "Core.GenericMemory{:not_atomic,Core.Int64,Core.AddrSpace{module Core}(0)}[1,]"), (Ptr{Int}(0), "Core.Ptr{Core.Int64}(null)"),
        (0x0f, "Core.UInt8(f)"), (0x0123, "Core.UInt16(123)"), ('a', "Core.Char(61000000)"), (1.0, "Core.Float64(3ff0000000000000)"), (-0.0, "Core.Float64(8000000000000000)"), (UInt128(1) << 100, "Core.UInt128(10000000000000000000000000)"),
        ((), "()"), ((1, :a), "(1,:a,)"), (1 => :a, "Core.Pair{Core.Int64,Core.Symbol}(1,:a,)"), (Undef(1), "RecordParts.Undef(1,undef,)"), ((; a=1), "Core.NamedTuple{(:a,),Core.Tuple{Core.Int64}}(1,)"),
        (G(Core, :Int), "Core.Int=Core.Int64"), (G(Names, :data), "$N.data=constant"), (G(Names, :func), "$N.func=Base.#sin"), (G(Names, :single), "$N.single=nothing"), (G(Names, :mod), "$N.mod=module Base"),
        (G(Names, :variable), "$N.variable=variable"), (G(Names, :no_such), "$N.no_such=undefined"), (E(:a, 1, E(:b)), "(a 1 (b))"),
        (c, "code nargs=2 isva=false purity=0 propagate_inbounds=false\nslots #self# x\n1 [0] (call Core.isa=Core.#isa arg2 Core.Int=Core.Int64)\n2 [0] return %1\n"),
        (which(Names.f, (Int,)), "method Core.Tuple{$N.#f,Core.Any}")]
        @test value(x) == want
    end
    @test_throws "a mutable object" value(Ref(1))
    @test_throws "the address" value(Ptr{Int}(8))
    @test_throws "a value of the type" value(reinterpret(Names.Bits256, (1, 2, 3, 4)))
    @test_throws "opaque closure" value((Base.Experimental.@opaque x -> x).source)
    nest(n, x=1) = foldl((x, _) -> (x,), 1:n; init=x)
    # each kind of value that has others in it counts
    @test value(nest(99)) isa String
    @test_throws "too deep" value(nest(100))
    for g in (x -> E(:a, x), x -> Core.svec(x), x -> Any[x], QuoteNode, x -> Core.GotoIfNot(x, 1), Core.ReturnNode, x -> Core.EnterNode(1, x), x -> source(x))
        @test_throws "too deep" value(g(nest(99)))
    end
    # `Base.x` is written with what it stands for, in the source of which it is a statement
    access = E(:call, G(Base, :getproperty), G(Names, :mod), QuoteNode(:sin))
    @test endswith(value(source(access)), "quote(:sin))Base.sin=Base.#sin\n") && endswith(value(access), "quote(:sin))")
    # and a source in a source has names of its own
    @test occursin("Base.sin=Base.#sin", value(source(source(1), access)))
end

@testset "what an operand is" begin
    src = source(G(Base, :getproperty), G(Core, :Intrinsics), QuoteNode(:add_int), S(2), E(:call, S(1), S(4), S(3)), E(:call, 1, 2, 3), E(:call, S(1), S(4)), E(:call, S(1), 1, S(3)), E(:call, S(1), S(4), 5), E(:new, S(1), S(4), S(3)),
                 E(:call, G(Base, :getfield), S(4), S(3)), E(:call, S(1), S(5), S(3)), G(Names, :variable), E(:call, S(1), S(4), S(13)), E(:call, S(1), S(13), S(3)), E(:call, S(1), G(Core, :Main), S(3)))
    access(i) = BC.record_module_access(src, src.code[i])
    @test access(5) == G(Core.Intrinsics, :add_int) && all(i -> access(i) === nothing, [1, 6, 7, 8, 9, 10, 11, 12, 14, 15])
    op(x) = BC.record_operand(src, x)
    @test op(S(5)) == (true, Core.Intrinsics.add_int) && op(S(4)) == (true, Core.Intrinsics) && op(S(6)) == op(S(13)) == op(A(2)) == op(L(2)) == op(E(:new, 1)) == (false, nothing) && op(5) == (true, 5) && op(QuoteNode(:a)) == (true, :a)
    @test op(G(Names, :data)) == (true, 0x07) && op(G(Names, :no_such)) == op(G(Names, :later)) == (false, nothing)
    # a statement that refers to itself is no operand that is known, and there is an end
    @test BC.record_operand(source(S(2), S(1)), S(1)) == (false, nothing)
    @test all(BC.record_is_name, Any[Int, Vector, Union{}, Base, sin, nothing, Names.NoFields()]) && !any(BC.record_is_name, Any[1, "a", :a, (), (1,)][[1, 2, 3, 5]])
end

@testset "layouts" begin
    layout(ts...) = (w = BC.RecordWriter(); foreach(t -> push!(w.seen, Base.unwrap_unionall(t).name), ts); invokelatest(BC.record_layouts, w); BC.record_text(w))
    P, M = "type $N.Plain struct x::Core.Int64 y::Core.Array{T1,1} where T1\n", "type $N.Mut mutable x::Core.Int64 const y::Core.Int64 @atomic z::Core.Int64\n"
    @test layout(Names.Plain) == P && layout(Names.Mut) == M && layout(Names.Mut, Names.Plain) == layout(Names.Plain, Names.Mut) == layout(Names.Plain, Names.Mut, Names.Plain) == M * P
    @test layout(Names.Bits256) == "type $N.Bits256 primitive 32\n" && layout(Names.NoFields) == "type $N.NoFields struct\n" && layout(Names.Abs, Tuple, NamedTuple, Integer) == ""
end

@testset "what needs a reason" begin
    src = source(G(Core, :memoryrefget), E(:boundscheck), true, 1, G(Base, :iterate), G(Core, :Intrinsics), G(Base, :isdefined), G(Core, :getfield), G(Core, :_apply_iterate), G(Names, :f), false, S(2))
    needs(x, inbounds=false) = BC.record_needs_reason(src, x, inbounds)
    call(args...) = E(:call, args...)
    gf, isd, app, isa_ = G(Core, :getfield), G(Core, :isdefined), G(Core, :_apply_iterate), G(Core, :isa)
    Ret, Cond = Core.ReturnNode, Core.GotoIfNot
    simd = Symbol("julia.simdloop")
    fine = Any[G(Names, :data), Ret(), Ret(S(4)), Ret(S(7)), Ret(S(8)), Ret(S(9)), Cond(S(4), 1), Core.EnterNode(1), S(1), L(1), A(1), Core.GotoNode(1), Core.NewvarNode(L(1)), QuoteNode(1), 1.0, 0x01, "a", 'a', :a, Int, Base, sin, nothing,
        LineNumberNode(1), (1, 2), E(:(=), L(1), 1), call(gf, 1, 2), call(gf, 1, 2, S(2)), call(gf, 1, 2, true), call(gf, 1, 2, S(3)), call(isd, 1, 2), call(app, S(5), S(10), 1), call(app, S(5), S(8)), call(isa_, 1, 2), call(isa_, S(1), 1), call(S(10), 1), call(S(10), S(8)),
        call(G(Core.Intrinsics, :add_int), 1, 2), E(:inbounds, false), E(:inbounds, :pop), E(:loopinfo, simd), E(:loopinfo, simd, nothing), E(:meta), E(:isdefined, 1), E(:static_parameter, 1), E(:gc_preserve_begin, 1), E(:copyast, 1)]
    for x in fine
        @test (x, needs(x)) == (x, false)
    end
    bad = Any[G(Names, :variable), G(Names, :no_such), Ret(S(1)), Ret(S(6)), Ret(G(Names, :variable)), Ret(G(Core, :memoryrefget)), Cond(G(Names, :variable), 1), Core.EnterNode(1, S(1)), Ref(1), [1], 1 => 2, E(:(=), L(1), S(1)), E(:(=), L(1), G(Names, :variable)),
        call(gf, 1), call(gf, 1, 2, 3), call(gf, 1, 2, false), call(gf, 1, 2, S(11)), call(gf, 1, 2, true, 4), call(isd, 1, 2, 3), call(app, S(10), S(10), 1), call(app, S(5)), call(app, S(5), S(1), 1), call(S(1), 1), call(S(10), S(1)), call(S(10), S(6)),
        call(S(10), G(Names, :variable)), call(G(Names, :variable), 1), call(G(Core.Intrinsics, :sdiv_int), 1, 2), call(G(Base, :getproperty), S(6), QuoteNode(:sdiv_int), 1), E(:inbounds, true), E(:inbounds), E(:inbounds, false, 1), E(:loopinfo),
        E(:loopinfo, simd, 1), E(:loopinfo, simd, nothing, nothing), E(:loopinfo, :other), E(:foreigncall), E(:new, Int), E(:splatnew, Int), E(:cfunction), E(:no_such_head)]
    for x in bad
        @test (x, needs(x)) == (x, true)
    end
    # with `@inbounds`, a call that is not a harmless builtin function
    @test needs(call(S(10), 1), true) && needs(E(:(=), L(1), call(S(10), 1)), true) && !needs(call(isa_, 1, 2), true) && !needs(E(:(=), L(1), 1), true) && !needs(G(Names, :data), true)
    @test needs(call(call(S(10), 1), 1), true) && !needs(call(S(10), call(S(10), 1)))
    # a harmless function is one of these
    for f in (===, isa, <:, typeof, nfields, Core.ifelse, typeassert, tuple, fieldtype, Core.apply_type, Core.sizeof, throw, Core.donotdelete, Core.compilerbarrier, Core.Intrinsics.xor_int)
        @test BC.record_harmless_function(f)
    end
    for f in (getfield, setfield!, isdefined, Core.svec, Core.bitsizeof, Core._apply_iterate, Core.memoryrefnew, Core.finalizer, invoke, Core.invokelatest, Core.Intrinsics.pointerref, Core.Intrinsics.bitcast, sin, 1)
        @test !BC.record_harmless_function(f)
    end
end

@testset "what the reader sees" begin
    p = only(methods(Names.g))
    src = source(1, E(:call, G(Core, :isa), S(1), G(Core, :Int)), E(:(=), L(2), S(2)), E(:call, G(Core, :tuple), S(3), S(2)), E(:call, G(Base, :f), S(4)), E(:call, G(Base, :g), S(5)), E(:call, G(Base, :h), S(6)))
    show_(x) = BC.record_show(p, src, x)
    fc = E(:foreigncall, E(:tuple, QuoteNode(:cos)), Int, Core.svec(Int, Int), 0, QuoteNode(:ccall), S(1), 2, 7)
    for (x, want) in Any[(S(1), "1"), (S(2), "isa(1, Int)"), (S(3), "%3"), (S(4), "tuple(%3, isa(1, Int))"), (S(7), "h(g(f(tuple(%3, %2))))"), (L(2), "x"), (L(1), "#self#"), (G(Names, Symbol("#1#a")), "#%#a"), (QuoteNode(:a), ":a"), (QuoteNode(Symbol("#1#a")), ":#%#a"), (QuoteNode(1), "1"), (E(:call, G(Base, :f), L(2), QuoteNode(:ref)), "f(x, :ref)"), (E(:call, G(Base, :getfield), L(2), QuoteNode(:ref)), "getfield(x, :ref)"),
                      (Core.ReturnNode(), "unreachable"), (Core.ReturnNode(S(2)), "return isa(1, Int)"), (Core.EnterNode(1), "try"), (Core.EnterNode(1, S(1)), "try with scope 1"), (Core.GotoIfNot(L(2), 4), "goto 4 if not x"),
                      (E(:(=), L(2), S(1)), "x = 1"), (E(:call, G(Base, :getproperty), G(Names, :mod), QuoteNode(:sin)), "sin"), (E(:call, G(Base, :getproperty), L(2), QuoteNode(:ref)), "x.ref"), (E(:call, G(Base, :getproperty), L(2), L(2)), "getproperty(x, x)"),
                      (E(:call, G(Base, :getproperty), L(2), 1), "getproperty(x, 1)"), (E(:call, G(Base, :getproperty), L(2)), "getproperty(x)"), (E(:call, G(Base, :getproperty), L(2), QuoteNode(:ref), 1), "getproperty(x, :ref, 1)"),
                      (E(:static_parameter, 1), "TT"), (E(:static_parameter, 2), "SS"), (fc, "ccall cos(1, 2)"), (E(:new, Int, 1), "new(Core.Int64, 1)"), (E(:boundscheck), "boundscheck()"), ("a", "\"1:a\"")]
        @test (x, show_(x)) == (x, want)
    end
    # the statements of a method that need a reason, and its promises
    @test BC.record_unsafe(only(methods(Names.inb))) == ["@inbounds val = getindex(v, 1)", "return memoryrefget"]
    c = E(:call, G(Base, :f), 1)
    bit = UInt32(1) << C.NUM_IR_FLAGS
    pm = only(methods(Names.promise))
    pm.source = source(1, c, E(:(=), L(2), 1), E(:(=), L(2), c), c; flags=(bit, bit, bit, 4bit, 1))
    @test BC.record_promises(pm) == ["purity consistent at f(1)", "purity nothrow at x = f(1)"]
    src.slotnames[2] = Symbol("")
    @test show_(L(2)) == "_2"
    # C functions
    name(f) = BC.record_foreign_name(E(:foreigncall, f))
    q = QuoteNode
    @test name(q(:a)) == name(q("a")) == name("a") == name(E(:tuple, q(:a))) == name(E(:tuple, "a")) == name((:a,)) == name(q((:a,))) == name(G(Base, :a)) == "a"
    @test name(E(:tuple, q(:a), "lib")) != name(E(:tuple, q(:b), "lib")) && occursin("lib", name(E(:tuple, q(:a), "lib"))) && name(E(:tuple, q(:a), G(Base, :lib))) != "?" && name(q((:a, "lib"))) != "?"
    @test name(L(2)) == name(E(:tuple, L(2))) == name(E(:tuple, q(:a), L(2))) == name(E(:tuple, q(:a), "b", "c")) == name(E(:tuple)) == name(1) == name(E(:call, 1)) == "?"
    f1(n, args...) = E(:foreigncall, q(n), args...)
    inner = source(f1(:c))
    @test BC.record_collect_foreign!(String[], source(f1(:a), E(:(=), L(2), f1(:b, f1(:d))), 1, inner, f1(:a))) == ["a", "b", "d", "c"]
    # promises
    names_of(bits) = BC.record_promise_names(String[], UInt32(bits), "!")
    @test names_of(0) == [] && names_of(5) == ["purity consistent!", "purity nothrow!"] && length(names_of(typemax(UInt32))) == C.NUM_EFFECTS_OVERRIDES == length(BC.RECORD_PROMISES)
end

@testset "methods" begin
    file(f) = BC.record_file(only(methods(f)))
    @test file(Names.file1) == "c.jl" && file(Names.file2) == "d.jl" && file(Names.file3) == "e.jl"
    @test BC.record_source(only(methods(Names.f))) isa Core.CodeInfo
    @test_throws "it is a generated function" BC.record_source(only(methods(Names.gen)))
    @test_throws "it is an opaque closure" BC.record_source((Base.Experimental.@opaque x -> x).source)
    m = only(methods(Names.gone))
    m.source = nothing
    @test_throws "it has no Julia source" BC.record_source(m)
    # a builtin function does not even have the field
    @test_throws "it has no Julia source" BC.record_source(first(methods(Core.svec)))
end

@testset "globals" begin
    one(f) = only(methods(f))
    # those of a method and of all methods below it. One without a source has none
    names(root, below...) = [(g.ref.name, g.known, g.value) for g in invokelatest(BC.row_globals, one(root), Method[below...])]
    k(i) = Symbol("#$i#k")
    svec = first(methods(Core.svec))
    @test issubset([(k(1), true, 5), (k(2), true, 5)], names(Names.k12)) && !any(g -> g[1] === k(3), names(Names.k12)) && issubset([(k(1), true, 5), (k(3), true, 6)], names(Names.k12, one(Names.k3))) &&
          names(Names.k12, one(Names.gone), svec, one(Names.k3)) == names(Names.k12, one(Names.k3)) && names(Names.gone) == []
    # the values of constants, each once. Two names that are the same without the numbers have to have the same value
    wants(root, below...) = invokelatest(BC.record_wants, one(root), Method[one(b) for b in below], Method[])
    @test wants(Names.calls_c, Names.calls_c2, Names.calls_c3).foreign == ["srand", "rand"] && wants(Names.plain).foreign == []
    env(f) = invokelatest(BC.record_env, one(f))
    @test env(Names.k12) == ["$N.#%#k" => BC.record_hash("5")] && env(Names.k1l) == ["$N.#%#k" => BC.record_hash("5"), "$N.#%#l" => BC.record_hash("6")]
    @test_throws "two constants are called $N.#%#k" env(Names.k13)
    # a method below a row can have promises, unsafe statements or nothing that needs a reason
    @test !BC.record_not_plain(one(Names.plain)) && BC.record_not_plain(one(Names.promised)) && BC.record_not_plain(one(Names.inb))
    src = source(G(Base, :a), E(:call, G(Base, :b), G(Base, :a), G(Core, :a)), Core.ReturnNode(G(Base, :c)), Core.ReturnNode(), Core.GotoIfNot(G(Base, :d), 1), Core.EnterNode(1, G(Base, :e)), Core.EnterNode(1), source(G(Base, :f)),
                 E(:call, G(Base, :getproperty), G(Names, :mod), QuoteNode(:sin)), 1, QuoteNode(G(Base, :g)))
    @test BC.record_collect_globals!(GlobalRef[], src, src) == [G(Base, :a), G(Base, :b), G(Core, :a), G(Base, :c), G(Base, :d), G(Base, :e), G(Base, :f), G(Base, :getproperty), G(Names, :mod), G(Base, :sin)]
end

@testset "reading" begin
    one(s) = only(BC.parse_records(s))
    r = one("audit(id = 1; name = :a)")
    @test r.kind === :audit && r.args[:id] == 1 && r.args[:name] == QuoteNode(:a) && one("needs(mod = :Base)").kind === :needs && one("maker()").kind === :maker
    for s in ("other(id = 1)", "audit", "Base.audit(id = 1)", "audit(1)", "audit(; id)", "audit(id = 1; id = 1)", "audit(x...)", "audit(a.b = 1)", "[audit()]", "1")
        @test_throws ArgumentError BC.parse_records(s)
    end
    @test_throws ArgumentError BC.record_from_expr(E(:call, :audit, E(:kw, :id)))
    @test_throws "is not a literal" BC.record_literal(QuoteNode(1))
    x = BC.RecordIndex(Base.get_world_counter())
    @test_throws "0 methods for `Base.sin`" BC.record_find(x, "Base.sin")
    @test BC.record_find(x, BC.record_key(which(sin, (Float64,)))) === which(sin, (Float64,)) && x.keys[which(sin, (Float64,))] == BC.record_key(which(sin, (Float64,)))
    lit(s) = BC.record_literal(Meta.parse(s))
    @test lit("1") === 1 && lit("0x0000000000000001") === UInt64(1) && lit("\"a\"") == "a" && lit(":a") === :a && lit("()") === () && lit("(1, (:a,))") === (1, (:a,)) && lit("\"a\" => 1") == Pair{Any,Any}("a", 1)
    for s in ("0x01", "1.0", "a", "a => 1", "f(1, 2)", "=>(1, 2, 3)", "[1]", "true", "1 + 2", "-1 + 2", ":(a + b)", "nothing")
        @test_throws "is not a literal" lit(s)
    end
    ty(s) = BC.record_eval_type(Meta.parse(s))
    for t in ("Int", "Vector{Int}", "Array{Int, 2}", "Tuple{typeof(sin), Int}", "Tuple{Type{T}, T} where T", "Pair{S, T} where {S, T<:S}", "Vector{T} where T>:Int", "Vector{T} where T<:Integer", "Val{:a}", "Val{(1, true)}", "Base.Iterators.Zip", "Tuple{Vector{T} where T, T} where T<:Real",
              "typeof(Core.memoryrefget)", "Union{}")
        @test (t, ty(t) == Core.eval(Base, Meta.parse(t))) == (t, true)
    end
    for (s, part) in (("no_such_name", "is not a constant"), ("Base.no_such_name", "is not a constant"), ("Int.x", "is not a module"), ("f(1)", "not allowed"), ("f(Int, 1)", "not allowed"), ("typeof(sin, 1)", "not allowed"), ("sizeof(Int)", "not allowed"), ("1.0", "not allowed"), ("\"a\"", "not allowed"),
                      ("[Int]", "not allowed"), ("Vector{T} where Int<:T<:Real", "not a type variable"), ("Vector{T} where f(T)", "not a type variable"), ("Vector{T} where T==Int", "not a type variable"), ("Vector{T} where 1", "not a type variable"),
                      ("Vector{T} where a.b<:Int", "not a type variable"))
        @test_throws part ty(s)
    end
    @test_throws "not allowed" BC.record_eval_type(E(:., :Base, :sin))
    @test_throws "not allowed" BC.record_eval_type(E(:., :Base))
    @test_throws "not allowed" BC.record_eval_type(QuoteNode(1))
    @test_throws "not allowed" BC.record_eval_type(E(:., :Base, QuoteNode(1)))
    # a reason
    @test all(BC.record_filled, ["a", " \n a", "TOD", "TODAY", "TOTO", "TADO", "XODO", "a TODO", " TOD"]) && !any(BC.record_filled, ["", " ", "\n\t ", "TODO", " TODO", "TODO a", "TODOS"])
    rec(; args...) = BC.Record(:audit, IdDict{Symbol,Any}(k => Meta.parse(v) for (k, v) in args))
    @test BC.record_get(rec(unsafe="(1,)"), :unsafe) == (1,) && all(k -> BC.record_get(rec(), k) === (), BC.RECORD_OPTIONAL)
    @test_throws "is missing" BC.record_get(rec(), :claim)
    @test BC.record_string(rec(claim="\"a\""), :claim) == "a"
    for v in ("1", "\"\"", "\"TODO\"")
        @test_throws "is not filled in" BC.record_string(rec(claim=v), :claim)
    end
    @test BC.record_reasons(rec(needs="(\"a\" => \"b\", \"c\" => \"d\")"), :needs) == ["a", "c"] && BC.record_hashes(rec(below="(\"a\" => 0x0000000000000001,)"), :below) == ["a" => UInt64(1)]
    for (v, part) in (("1", "not a tuple"), ("(1,)", "can only have pairs"), ("(1 => \"a\",)", "can only have pairs"), ("(\"a\" => 1,)", "can only have pairs"), ("(\"a\" => \"\",)", "has no reason"))
        @test_throws part BC.record_reasons(rec(needs=v), :needs)
    end
    for (v, part) in (("1", "not a tuple"), ("(1,)", "can only have pairs"), ("(1 => 0x0000000000000001,)", "can only have pairs"), ("(\"a\" => 1,)", "can only have pairs"), ("(\"a\" => 0x0000000000000001, \"a\" => 0x0000000000000001)", "twice"))
        @test_throws part BC.record_hashes(rec(below=v), :below)
    end
    cmp(a, b) = BC.record_compare(:x, a, b)
    @test cmp(["b", "a", "a"], ["a", "b", "a"]) === nothing && cmp(String[], String[]) === nothing
    for (a, b, part) in ((["a"], String[], "fits to nothing: `a`"), (String[], ["a"], "no line for `a`"), (["a", "a"], ["a"], "fits to nothing: `a`"), (["a"], ["a", "a"], "no line for `a`"), (["a", "c"], ["b", "c"], "fits to nothing: `a`"), (["b", "c"], ["a", "c"], "no line for `a`"),
                         (["a", "b"], ["a", "c"], "fits to nothing: `b`"), (["a"], ["b"], "fits to nothing: `a`"), (["b"], ["a"], "no line for `a`"))
        @test_throws part cmp(a, b)
    end
    ops(t) = BC.record_operands(t)
    @test ops(Tuple{Int}) == 0 && ops(Tuple{Int,Int,Int}) == 2 && ops(Tuple{Int,Vararg{Int}}) == 1 && ops(Tuple{T,T,T} where T) == 2 && ops(Union{Tuple{Int},Tuple{Int,Int}}) == ops(Union{Tuple{Int8,Int},Tuple{Int}}) == 1
    for t in (Tuple{}, Int, Union{Int,Tuple{Int}}, Type{Int}, Pair{Int,Int})
        @test_throws "not the type of a call" ops(t)
    end
    for t in ("Int", "1", "Union{}", "Tuple{}", ":a")
        @test_throws "not the type of a call" BC.record_types(rec(types=t))
    end
    @test_throws "`types` is missing" BC.record_types(rec())
    @test BC.record_types(rec(types="Tuple{Int}")) === Tuple{Int}
    @test [BC.record_lowering(x) for x in (:call, :read, :release, :move)] == [BC.L_CALL, BC.L_READ, BC.L_RELEASE, BC.L_MOVE] && [BC.record_premise(x) for x in (:any_bits, :in_handler, :length, :state)] == [BC.P_ANY_BITS, BC.P_IN_HANDLER, BC.P_LENGTH, BC.P_STATE]
    @test_throws "unknown" BC.record_lowering(:other)
    @test_throws "unknown" BC.record_premise(:other)
    m1, m2 = which(sin, (Float64,)), which(cos, (Float64,))
    @test BC.record_position([m1, m2], m2) == 2 && BC.record_position([m1], m2) == 0
end

# Whole records for methods that Julia has. Each time one thing is not as it should be
@testset "records" begin
    lit(x) = x isa Symbol ? QuoteNode(x) : x isa Tuple ? E(:tuple, map(lit, x)...) : x isa Pair ? E(:call, :(=>), lit(x.first), lit(x.second)) : x
    fp(m) = invokelatest(BC.fingerprint, m)
    key(m) = invokelatest(BC.record_key, m)
    file(m) = BC.record_file(m)
    identity_ = which(identity, (Int,))
    # `isempty(::Tuple{Any,Vararg{Any}})` and so on would do as well: any methods without unsafe statements
    place(m) = (; mod=nameof(m.module), name=m.name, file=file(m), line=1)
    readers = (; by="one", second="two")
    audit_(m, types; args...) = (:audit, merge((; id=1, stage=1, place(m)..., types, lowering=:call, modes=(:borrow,), ret=1, claim="c", visible="v", after_throw="a", fp=fp(m), readers...), args))
    IDT = :(Tuple{typeof(identity),Any})
    good(; args...) = audit_(identity_, IDT; args...)
    pm = which(Pair, (Int, Int))
    PT = :(Tuple{Type{Pair},Any,Any})
    maker(; args...) = (:maker, merge((; id=2, stage=1, place(pm)..., types=PT, makes=:Pair, invariant="i", fp=fp(pm), readers...), args))
    needs(; args...) = (:needs, merge((; place(identity_)..., types=IDT, text="t"), args))
    record((kind, args)) = BC.Record(kind, IdDict{Symbol,Any}(k => k === :types ? v : lit(v) for (k, v) in pairs(args) if v !== missing))
    function table(rs...)
        why = Any[]
        t = BC.row_table(Any[x isa Tuple ? record(x) : x for x in rs], Base.get_world_counter(), why)
        return t, why
    end
    dropped(rs...) = Any[p.first => p.second for p in table(rs...)[2]]
    says(r, part) = (d = dropped(r); length(d) == 1 && occursin(part, d[1].second) || (println(stderr, "expected ", part, ", got ", d); false))
    t, why = table(good(), maker(), needs())
    @test why == [] && length(t.rows) == length(t.makers) == length(t.needs) == 1 && t.makers[1].makes === Pair.body.body.name && t.needs[1].text == "t" && t.needs[1].method === identity_ === t.rows[1].method
    # the place
    for bad in (good(mod="Base"), good(name="identity"), good(file=:a), good(line="1"), needs(mod="Base"))
        @test says(bad, "the place of the method is not given")
    end
    @test says(good(line=missing), "`line` is missing") && says(needs(name=:no_such), "0 methods fit") && says(good(name=:no_such), "0 methods with this fingerprint, of 0 that fit") && says(good(fp=UInt64(1)), "0 methods with this fingerprint, of 1 that fit")
    @test says(good(stage="1"), "has a wrong type") && says(good(stage=0), "has a wrong type") && says(good(fp=1), "has a wrong type") && says(good(second="one"), "the second reader is the first one")
    @test says(good(makes=:Pair), "`makes` is unknown") && says(maker(claim="c"), "`claim` is unknown") && says(good(types=:(Tuple{typeof(identity)})), "0 methods") && says(good(types=1), "not the type of a call")
    # makers
    @test says(maker(makes="Pair"), "`makes` is not a name") && says(maker(makes=:throw), "`makes` is not a type") && says(maker(makes=:Type), "`makes` is not a type") && says(maker(makes=:no_such), "is not a constant") && says(maker(invariant=""), "`invariant` is not filled in")
    # rows
    for k in (:claim, :visible, :after_throw, :by, :second)
        @test says(good(; k => ""), "`$k` is not filled in")
    end
    ksin = key(which(sin, (Float64,)))
    @test says(good(inv=1), "`inv` is not a tuple") && says(good(inv=(1,)), "`inv` can only have names") && dropped(good(inv=(:a,))) == []
    abs_ = which(zero, (Int,))
    b = (key(abs_) => fp(abs_),)
    @test dropped(good(below=b)) == [] && only(table(good(below=b))[1].rows).below == [abs_] && only(table(good(below=b, needs=(key(abs_) => "r",)))[1].rows).needs == [abs_]
    @test says(good(below=(key(identity_) => fp(identity_),)), "`below` has the method itself") && says(good(below=(key(abs_) => UInt64(1),)), "has changed") && says(good(needs=(key(abs_) => "r",)), "in `needs`, but not in `below`")
    @test says(good(below=b, needs=(key(abs_) => "r", key(abs_) => "r")), "`needs` has") && says(good(unsafe=("a" => "b",)), "fits to nothing") && says(good(promises=("a" => "b",)), "fits to nothing") && says(good(foreign=("a" => "b",)), "fits to nothing") &&
          says(good(env=("a" => UInt64(1),)), "fits to nothing")
    @test says(good(lowering=:what), "`lowering` is unknown") && says(good(modes=1), "`modes` is not a tuple") && says(good(modes=()), "0 modes for 1 arguments") && says(good(modes=(:borrow, :borrow)), "2 modes for 1 arguments") && says(good(premises=1), "`premises` is not a tuple")
    for bad in ((1,), (:any_bits => 1,), ((:any_bits,),), ((:any_bits, 1, 1),), (("a", 1),), ((:any_bits, "1"),), ((:any_bits, -1),), ((:any_bits, 2),))
        @test says(good(premises=bad), "`premises` can only have pairs of a name and an argument")
    end
    @test only(table(good(premises=((:any_bits, 1), (:state, 0))))[1].rows).premises == [(BC.P_ANY_BITS, 2), (BC.P_STATE, 1)]     # the function is argument 1
    for (lowering, modes, ret, part) in ((:read, (:borrow,), :static, ""), (:read, (:borrow,), :none, ""), (:read, (:borrow,), :new, "only reads"), (:read, (:borrow,), 1, "only reads"), (:release, (:move,), :none, ""), (:release, (:move,), :static, "a row that releases"),
                                         (:release, (:move,), :new, "a row that releases"), (:move, (:move,), :new, ""), (:move, (:borrow,), :new, "a row that moves"), (:move, (:move,), :none, "a row that moves"), (:call, (:borrow,), :new, ""), (:call, (:borrow,), :none, ""))
        @test part == "" ? dropped(good(; lowering, modes, ret)) == [] : says(good(; lowering, modes, ret), part)
    end
    # varargs can have a mode, or take the last one
    va = which(Base.afoldl, (Any, Any, Any))
    vat = :(Tuple{typeof(afoldl),Any,Any,Any,Any})
    v(k) = audit_(va, vat; ret=:new, modes=ntuple(_ -> :borrow, k), promises=Tuple(x => "r" for x in invokelatest(BC.record_promises, va)), unsafe=Tuple(x => "r" for x in invokelatest(BC.record_unsafe, va)))
    @test says(v(2), "`modes` has 2 modes for 4 arguments") && dropped(v(3)) == dropped(v(4)) == [] && says(v(5), "`modes` has 5 modes for 4 arguments")
    # what depends on other records
    @test dropped(1) == [0 => "not a record"] && dropped() == [] && dropped(good(id="1")) == [0 => "`id` is not a positive number"] && dropped(good(id=0)) == [0 => "`id` is not a positive number"] && dropped(good(id=missing)) == [0 => "`id` is not a positive number"] &&
          dropped(good(id=2^31)) == [2^31 => "`id` is not a positive number"] && dropped(needs(text="")) == [0 => "needs :identity: `text` is not filled in"]
    @test dropped(good(), maker(id=1)) == [1 => "the id is not unique", 1 => "the id is not unique"] && dropped(needs(), needs()) == [] && dropped(needs(), good()) == []
    int, char = :(Tuple{typeof(identity),Int}), :(Tuple{typeof(identity),Char})
    @test dropped(good(types=int), good(id=2, types=char)) == [] && dropped(good(types=int), good(id=2)) == [1 => "it overlaps with record 2", 2 => "it overlaps with record 1"]
    m2 = (:maker, merge(maker()[2], (; id=5, types=IDT, place(identity_)..., fp=fp(identity_))))
    @test dropped(good(types=int), m2) == [1 => "record 5 is for the same method", 5 => "record 1 is for the same method"]
    # one that relies on another: that one has to have a row, for all its types
    n = which(unsafe_load, (Ptr{Int}, Int))
    bn, line = (key(n) => fp(n),), only(invokelatest(BC.record_unsafe, n))
    outer(; args...) = good(; below=bn, args...)
    T_ALL, T_INT = :(Tuple{typeof(unsafe_load),Ptr,Integer}), :(Tuple{typeof(unsafe_load),Ptr{Int},Integer})
    other(types=T_ALL; args...) = audit_(n, types; id=3, modes=(:value, :value), ret=:new, unsafe=(line => "r",), args...)
    @test dropped(other()) == [] && dropped(other(), outer()) == dropped(outer(), other()) == [] && says(outer(), "needs a reason: it is neither in `needs`, nor has a record for all its types")
    @test dropped(outer(needs=(key(n) => "r",), unsafe=("Base.unsafe_load|pointer.jl: $line" => "r",))) == [] && says(outer(needs=(key(n) => "r",)), "`unsafe` has no line for") && says(outer(unsafe=("Base.unsafe_load|pointer.jl: $line" => "r",)), "fits to nothing")
    @test dropped(other(T_INT), outer()) == [1 => "`$(key(n))` needs a reason: it is neither in `needs`, nor has a record for all its types"]
    # if that one is left out, so is this, in any order, and what relies on this one
    bad = other(by="")
    gone = 1 => "record 3, on which it relies, makes no row"
    @test dropped(bad, outer()) == [3 => "`by` is not filled in", gone] && dropped(outer(), bad) == [gone, 3 => "`by` is not filled in"]
    @test dropped(bad, outer(needs=(key(n) => "r",), unsafe=("Base.unsafe_load|pointer.jl: $line" => "r",))) == [3 => "`by` is not filled in", gone]
    abs2_ = which(one, (Int,))
    third = audit_(abs2_, :(Tuple{typeof(one),Number}); id=4, ret=:new, below=(key(identity_) => fp(identity_),))
    @test dropped(third, outer(), bad) == [4 => "record 1, on which it relies, makes no row", gone, 3 => "`by` is not filled in"] && dropped(third, outer(), other()) == []
    # a maker is good enough for the method below, if there is one in the end
    IT = :(Tuple{Type{Float16},Int64})
    f16 = which(Float16, (Int64,))
    makes16(; args...) = maker(; id=6, place(f16)..., types=IT, makes=:Float16, fp=fp(f16), args...)
    makes16_ = makes16()
    uses16 = good(; below=(key(f16) => fp(f16),))
    lacks16 = 1 => "`$(key(f16))` needs a reason: it is neither in `needs`, nor has a record for all its types"
    @test dropped(makes16_, uses16) == [] && dropped(makes16(invariant=""), uses16) == [6 => "`invariant` is not filled in", lacks16]
    same_id = audit_(which(one, (Int,)), :(Tuple{typeof(one),Number}); id=6, ret=:new)
    @test dropped(makes16_, uses16, same_id) == [6 => "the id is not unique", lacks16, 6 => "the id is not unique"]
    # a record for a more general method says nothing about this one
    general = which(Float16, (Integer,))
    row16 = audit_(general, :(Tuple{Type{Float16},Integer}); id=7, ret=:new, unsafe=Tuple(x => "r" for x in invokelatest(BC.record_unsafe, general)), promises=Tuple(x => "r" for x in invokelatest(BC.record_promises, general)))
    @test general !== f16 && dropped(row16) == [] && dropped(row16, uses16) == [lacks16]
    # a record that is bad does no harm to one that has a reason of its own for that method
    @test dropped(makes16(invariant=""), good(; below=(key(f16) => fp(f16),), needs=(key(f16) => "r",), unsafe=Tuple(string("Base.Float16|float.jl: ", x) => "r" for x in invokelatest(BC.record_unsafe, f16)))) == [6 => "`invariant` is not filled in"]
    # each constant with its own value
    re = which(Regex, (AbstractString,))
    consts = Tuple(invokelatest(BC.record_env, re))
    regex(env) = audit_(re, :(Tuple{Type{Regex},AbstractString}); id=8, ret=:new, env)
    @test length(consts) == 2 && dropped(regex(consts)) == [] && says(regex((consts[1], consts[2].first => UInt64(1))), "the value of `$(consts[2].first)` has changed") && says(regex(consts[1:1]), "`env` has no line for")
    # nobody can give a reason for a C function that is not known. No method of Julia has that without other statements that are unsafe
    dynamic = Core.eval(Base, :(_bckt_dynamic(p::Ptr{Cvoid}) = ccall(p, Cvoid, ()); only(methods(_bckt_dynamic))))
    @test invokelatest(BC.record_foreign, dynamic) == ["?"]
    @test says(audit_(dynamic, :(Tuple{typeof(_bckt_dynamic),Ptr{Cvoid}}); ret=:none, foreign=("?" => "r",), unsafe=Tuple(x => "r" for x in invokelatest(BC.record_unsafe, dynamic))), "a C function that is not known")
    Base.delete_method(dynamic)
    # a maker or `needs` for the method below
    @test dropped(good(below=(key(pm) => fp(pm),)), maker()) == [] && length(dropped(needs(; place(n)..., types=T_ALL), outer())) == 1
end

end
end

# From audit records to rows, by the parts of records.jl: which text a thing in the code has, what needs a reason, and what a record can say:
#
#     julia test/borrowck/core/record_parts.jl
#
# records.jl has whole records. Here is what none of them has, as mutants.jl had found a change that nothing noticed. Nothing is defined in Base.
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
    @test op(G(Names, :data)) == (true, 0x07) && op(G(Names, :no_such)) == (false, nothing)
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
        LineNumberNode(1), (1, 2), E(:(=), L(1), 1), call(gf, 1, 2), call(gf, 1, 2, S(2)), call(gf, 1, 2, true), call(gf, 1, 2, S(3)), call(isd, 1, 2), call(app, S(5), S(10), 1), call(app, S(5), S(8)), call(isa_, 1, 2), call(S(10), 1), call(S(10), S(8)),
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
    for f in (getfield, setfield!, isdefined, Core.svec, Core._apply_iterate, Core.memoryrefnew, Core.finalizer, invoke, Core.invokelatest, Core.Intrinsics.pointerref, Core.Intrinsics.bitcast, sin, 1)
        @test !BC.record_harmless_function(f)
    end
end

@testset "what the reader sees" begin
    p = only(methods(Names.g))
    src = source(1, E(:call, G(Core, :isa), S(1), G(Core, :Int)), E(:(=), L(2), S(2)), E(:call, G(Core, :tuple), S(3), S(2)), E(:call, G(Base, :f), S(4)), E(:call, G(Base, :g), S(5)), E(:call, G(Base, :h), S(6)))
    show_(x) = BC.record_show(p, src, x)
    fc = E(:foreigncall, E(:tuple, QuoteNode(:cos)), Int, Core.svec(Int, Int), 0, QuoteNode(:ccall), S(1), 2, 7)
    for (x, want) in Any[(S(1), "1"), (S(2), "isa(1, Int)"), (S(3), "%3"), (S(4), "tuple(%3, isa(1, Int))"), (S(7), "h(g(f(tuple(%3, %2))))"), (L(2), "x"), (L(1), "#self#"), (G(Names, Symbol("#1#a")), "#%#a"), (QuoteNode(:a), ":a"), (QuoteNode(1), "1"),
                      (Core.ReturnNode(), "unreachable"), (Core.ReturnNode(S(2)), "return isa(1, Int)"), (Core.EnterNode(1), "try"), (Core.EnterNode(1, S(1)), "try with scope 1"), (Core.GotoIfNot(L(2), 4), "goto 4 if not x"),
                      (E(:(=), L(2), S(1)), "x = 1"), (E(:call, G(Base, :getproperty), G(Names, :mod), QuoteNode(:sin)), "sin"), (E(:call, G(Base, :getproperty), L(2), QuoteNode(:ref)), "x.ref"), (E(:call, G(Base, :getproperty), L(2), L(2)), "getproperty(x, x)"),
                      (E(:call, G(Base, :getproperty), L(2), 1), "getproperty(x, 1)"), (E(:call, G(Base, :getproperty), L(2)), "getproperty(x)"), (E(:call, G(Base, :getproperty), L(2), QuoteNode(:ref), 1), "getproperty(x, :ref, 1)"),
                      (E(:static_parameter, 1), "TT"), (E(:static_parameter, 2), "SS"), (fc, "ccall cos(1, 2)"), (E(:new, Int, 1), "new(Core.Int64, 1)"), (E(:boundscheck), "boundscheck()"), ("a", "\"1:a\"")]
        @test (x, show_(x)) == (x, want)
    end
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

@testset "globals" begin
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
    for (s, part) in (("no_such_name", "is not a constant"), ("Base.no_such_name", "is not a constant"), ("Int.x", "is not a module"), ("f(1)", "not allowed"), ("typeof(sin, 1)", "not allowed"), ("sizeof(Int)", "not allowed"), ("1.0", "not allowed"), ("\"a\"", "not allowed"),
                      ("[Int]", "not allowed"), ("Vector{T} where Int<:T<:Real", "not a type variable"), ("Vector{T} where f(T)", "not a type variable"), ("Vector{T} where T==Int", "not a type variable"), ("Vector{T} where 1", "not a type variable"),
                      ("Vector{T} where a.b<:Int", "not a type variable"))
        @test_throws part ty(s)
    end
    @test_throws "not allowed" BC.record_eval_type(E(:., :Base, :sin))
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
    for t in (Tuple{}, Int, Union{Int,Tuple{Int}})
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

end
end

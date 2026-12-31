# Programs that two attackers wrote against the whole checker, each next to a program that is nearly the same and right:
#
#     julia test/borrowck/core/attacks.jl
#
# All of the wrong ones were accepted once. Their causes were rules, and not single entries of a table: what inference says was believed where it can be wrong, and
# the source where a macro can put anything. What they have in common stands above each group.
using Test
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
@isdefined(stage1_table) || include("corpus/rows1.jl")
@isdefined(Case) || include("corpus/corpus.jl")
isassigned(BorrowCoreTest.CORE) || load_core()

const BCA = BorrowCoreTest.CORE[]
attack(source, call) = run_check(load_case(Case("attack", :may, 1, call, Symbol[], "", source)), core_table())
# (A `try` is refused, whatever is in it. Then there is nothing to compare, and this is only about the wrong one)
function pair(name, call, wrong, right, call_right=call)
    r, s = attack(wrong, call), attack(right, call_right)
    @test (name, r.status in (:refused, :violations)) == (name, true)
    want = occursin(r"\btry\b", right) ? :refused : :accepted
    @test (name, s.status) == (name, want)
    s.status === want || println(name, ": ", s)
end

# The compiler does not know that a stack can overflow, or that there may be no memory. If inference does not know that a call can throw, or what, it leaves out a branch or a handler
@testset "exceptions that inference does not expect" begin
    DEEP = """
        evil() = unsafe_load(Ptr{Int}(16))
        @borrowck fine() = 3
        @own v=:move take(v::Vector{Int}) = nothing
        @borrowck deep(n::Int) = n <= 0 ? 0 : 1 + deep(n - 1)
        @borrowck app(g, n::Int) = g(n)
        """
    for (name, wrong, right) in (
        ("the type of the exception", "try; deep(n); catch e; e isa StackOverflowError ? evil() : 2; end", "try; deep(n); catch e; e isa StackOverflowError ? fine() : 2; end"),
        ("the other branch", "try; deep(n); catch e; e isa BorrowCheckError ? 1 : evil(); end", "try; deep(n); catch e; e isa BorrowCheckError ? 1 : fine(); end"),
        ("a function as an argument", "try; app(deep, n); catch e; e isa BorrowCheckError ? 1 : evil(); end", "try; app(deep, n); catch e; e isa BorrowCheckError ? 1 : fine(); end"),
        ("a value that was given away", "(v = [1]; take(v); try; deep(n); catch e; e isa BorrowCheckError ? 1 : v[1]; end)", "(v = [1]; try; deep(n); catch e; e isa BorrowCheckError ? 1 : v[1]; end)"),
        # `typeof(e)` as an operand of something else than a comparison
        ("the exception gets out", "(z = try; deep(n); catch e; e; end; z isa Int ? z : 0)", "(z = try; deep(n); catch e; 0; end; z isa Int ? z : 0)"))
        pair(name, "f, (Int,)", DEEP * "@borrowck f(n::Int) = " * wrong, DEEP * "@borrowck f(n::Int) = " * right)
    end
    pair("an unassigned variable in a handler", "f, (Int,)", "@borrowck f(x::Int) = (local y; try; x > 1 && (y = [5]); catch; end; evil(y[1]))\nevil(n) = unsafe_load(Ptr{Int}(n))",
         "@borrowck f(x::Int) = (y = [4]; try; x > 1 && (y[1] = 5); [1][x]; catch; end; y[1])")
end

# The same, where the types of all statements are right. `d(d, n)` uses up the stack, and `Vector{Int8}(undef, 1 << 46)` finds no memory, and the compiler takes both for something that never throws
@testset "what the compiler knows after an exception that it does not expect" begin
    F(body) = """
        struct E <: Exception; end
        struct S; x::Union{Int,Vector{Int}}; end
        @borrowck t(n::Int) = n == -7 ? throw(E()) : n
        @borrowck function f(x::Int, n::Int)
            d = (s, k) -> k <= 0 ? 0 : s(s, k - 1) + s(s, k - 2)
            $body
        end
        """
    II = "f, (Int, Int)"
    # is there a value?
    undefined(start, use, y="y") = F("$start; r = 0\n try; if x > 1; $y = [5]; throw(E()); end; r = d(d, n); $y = [6]; x == 1 && throw(E())\n catch; r = $use; end\n r")
    pair("a variable without a value", II, undefined("local y", "y[1]"), undefined("y = [7]", "y[1]", "z"))
    pair("`@isdefined`", II, undefined("local y", "@isdefined(y) ? y[1] : 77"), undefined("y = [7]", "@isdefined(y) ? y[1] : 77", "z"))
    # which type does it have where it is read?
    operand(use) = replace(F("x = s.x\n try; x isa Int ? d(d, n) : t(n)\n catch; return $use; end\n x[1]"), "f(x::Int," => "f(s::S,")
    pair("the type of an operand", "f, (S, Int)", operand("x[1]"), operand("n"))
    # The code that is inferred for the constants of a call, at once or below other calls. For another constant, or if it is only inferred for all values, it is right
    hidden(m, call="h(m, n)", inline="@noinline") = F("c($m, n)") * """
        @borrowck Base.@constprop :aggressive $inline function h(m::Int, n::Int)
            d = (s, k) -> k <= 0 ? 0 : s(s, k - 1) + s(s, k - 2)
            v = [5]
            try; m == 1 ? d(d, n) : throw(E()); return v
            catch; return 4096; end
        end
        @borrowck c(m::Int, n::Int) = (x = $call; x isa Int ? x : x[1])
        @borrowck c(s::Symbol, n::Int) = (x = h($(m == ":a" ? 1 : "n"), n); x isa Int ? x : x[1])
        """
    pair("constants", II, hidden("1"), hidden("x"))
    pair("constants, without a promise to use them", II, hidden("1", "(@noinline h(m, n))", "@inline"), hidden("x", "(@noinline h(m, n))", "@inline"))
    pair("constants, found again in a cache", II, hidden(":a"), hidden(":b"))
    # A number. The compiler puts it into the size of an array, and the length is that from run time
    big = "Vector{Int8}(undef, 70368744177664)"
    number(c, use, after="") = F("c = $c; y = $c\n try; y = n; m = $big; y = $c; n == m[1] && throw(E())\n catch; $use end\n $after\n 0")
    C = "1000000000"
    use(y) = "b = Vector{Int}(undef, $y); b[1000000000] = 5; return length(b);"
    pair("the size of an array", II, number(C, use("y")), number(C, use("c")))
    pair("the size of an array, after the `try`", II, number(C, "", use("y")), number(C, "", use("n")))
    pair("an index", II, number(C, "a = [1]; Base._setindex!(a, 5, y); return a[1];"), number(C, "a = [1]; Base._setindex!(a, 5, c); return a[1];"))
    # The call `u(1, n)` throws nothing if `m` is 1, but the compiler only finds this with the code after it was made faster, and `infer_ir` does not do that. So this cannot be found by asking what it thinks
    fast(y) = "struct E <: Exception; end\n@borrowck function f(x::Int, n::Int)\n l = (a, b, c) -> (a * b - c) * a\n u = (m, n) -> (r = Ref(m); r[] == 1 ? (@noinline l(n, n, n)) : throw(E()))\n y = $C\n try; y = n; k = u(1, n); y = $C; k == -7 && throw(E())\n catch; $(use(y)) end\n 0\nend"
    pair("code that was made faster", II, fast("y"), fast("n"))
    pair("a test of the exception as a value", II, F("try; n > 1 && throw(E()); d(d, n)\n catch e; b = e isa E; return b ? 1 : 2; end"), F("try; n > 1 && throw(E()); d(d, n)\n catch e; return e isa E ? 1 : 2; end"))
    # The compiler leaves out a handler, and nobody does what it has to do. A trusted method can rely on it, which is right as it is written. So it may have no `try` at all
    finally_(first, last="finally; RAN.n = 1; end; catch; end") = """
        mutable struct C; n::Int; end
        const RAN, L = C(0), C(0)
        @noinline th(x) = x == 5 ? throw(1) : nothing
        @own trusted=because function g(x::Int)
            RAN.n = 0
            $first L.n = length($big); $last
            return RAN.n != 0 ? 7 : unsafe_load(Ptr{Int}(8))
        end
        @borrowck f(x::Int) = g(x)
        """
    pair("a `finally`", "f, (Int,)", finally_("try; th(x); try;"), finally_("", "RAN.n = 1"))
    pair("a `catch`", "f, (Int,)", "@borrowck f(x::Int) = try; length($big); catch; 0; end", "@borrowck f(x::Int) = try; [1][x]; length($big); catch; 0; end")
end

# What a call runs is not always what dispatch finds, and an object is not always made by its constructor
@testset "calls and objects that go around the rules" begin
    OC = "Core.OpaqueClosure{Tuple{Vector{Int}},Nothing}"
    pair("an opaque closure", "f, ($OC, Vector{Int})", "@borrowck (o::$OC)(v::Vector{Int}) = nothing\n@borrowck f(o::$OC, v::Vector{Int}) = (a = v[1]; o(v); v[1] - a)",
         "@borrowck f(o::$OC, v::Vector{Int}) = (a = v[1]; v[1] - a)")
    V = """
        struct V; a::Int; i::Int
            @borrowck V(a::Int, i::Int) = i == 1 ? new(a, i) : throw(1)
            @borrowck V(a::Int; i::Int=1) = i == 1 ? new(a, i) : throw(1)
        end
        macro make(x...) esc(Expr(x...)) end
        """
    for make in ("@make(new, V, r, 100)", "@make(splatnew, V, (r, 100))")
        pair(make, "f, (Int,)", V * "@borrowck f(r::Int) = $make.i", V * "@borrowck f(r::Int) = V(r, 1).i")
        pair("$make in another constructor", "f, (Int,)", V * "@borrowck V(r::Int, a::Int, b::Int) = $make\n@borrowck f(r::Int) = V(r, 1, 2).i", V * "@borrowck V(r::Int, a::Int, b::Int) = V(r, a)\n@borrowck f(r::Int) = V(r, 1, 2).i")
    end
    # (calls with keywords are refused for other reasons, but the body of such a constructor may use `new`)
    @test !occursin("outside of its constructors", string(attack(V * "@borrowck f(r::Int) = V(r; i=1).i", "f, (Int,)")))
    # a type with parameters, and a function inside of a function, whose type has no constructor
    @test attack("struct P{T}; x::T; P{T}(x) where T = new{T}(x); P(x::T) where T = new{T}(x); end\n@borrowck f(x::Int) = (y = P(x); z = P{Int}(x); g = a -> a + x; g(y.x) + z.x)", "f, (Int,)").status === :accepted
end

# A macro can put any object into the source. Some are only made by lowering or by the compiler, and mean something else when they stand elsewhere
@testset "objects of the compiler in the source" begin
    G = "@own v=:move take(v::Vector{Int}) = (v[1] = 99; nothing)\nmacro obj(x) Core.eval(__module__, x) end\n"
    body(x) = G * "@borrowck function f(x::Int)\n v = [1]\n if x > 1\n $x\n end\n v[1]\nend"
    for x in ("Core.ReturnNode()", "Core.ReturnNode(5)", "Core.GotoNode(4)", "Core.EnterNode(3)", "Core.GotoIfNot(true, 3)")
        pair(x, "f, (Int,)", body("take(v); z = @obj($x)"), body("z = @obj((5, 4)[1])"))
        pair(x, "f, (Int,)", body("println(@obj($x))"), body("z = @obj(QuoteNode(:x))"))
    end
    pair("an argument that does not exist", "f, (Int,)", G * "@borrowck f(x::Int) = (z = @obj(Core.Argument(4)); w = 1; z)", G * "@borrowck f(x::Int) = (z = x; w = 1; z)")
    pair("a variable before it has a value", "f, (Int,)", G * "@borrowck f(x::Int) = (z = @obj(Core.Argument(3)); w = 1; x > 5 ? w : z)", G * "@borrowck f(x::Int) = (z = 2; w = 1; x > 5 ? w : z)")
    # the parts of `lowered`, with sources made by hand
    src(code...) = (c = copy(Base.uncompressed_ir(which(isone, (Int,)))); c.code = Any[code...]; c)
    S, A, R = Core.SSAValue, Core.SlotNumber, Core.ReturnNode
    for (wrong, right) in Any[((R(),), (R(1),)), ((Core.GotoNode(3), R(1)), (Core.GotoNode(2), R(1))), ((Core.GotoIfNot(true, 0), R(1)), (Core.GotoIfNot(true, 2), R(1))),
        ((Core.GotoIfNot(R(1), 2), R(1)), (Core.GotoIfNot(A(2), 2), R(1))), ((R(S(1)),), (nothing, R(S(1)))), ((R(A(9)),), (R(A(1)),)), ((Core.EnterNode(5), R(1)), (Core.EnterNode(2), R(1))),
        ((Core.EnterNode(2, S(1)), R(1)), (nothing, Core.EnterNode(3, S(1)), R(1))), ((Core.NewvarNode(A(9)), R(1)), (Core.NewvarNode(A(2)), R(1))),
        ((Expr(:(=), A(9), 1), R(1)), (Expr(:(=), A(2), 1), R(1))), ((Expr(:(=), S(1), 1), R(1)), (Expr(:(=), GlobalRef(Main, :x), 1), R(1))),
        ((Expr(:(=), A(2), Expr(:(=), A(2), 1)), R(1)), (Expr(:(=), A(2), Expr(:call, isone, 1)), R(1))), ((Expr(:call, isone, R(1)), R(1)), (Expr(:call, isone, QuoteNode(R(1))), R(1)))]
        @test !BCA.lowered(src(wrong...)) && BCA.lowered(src(right...))
    end
    for x in (Core.Argument(1), Core.PhiNode(Int32[], Any[]), Core.PhiCNode(Any[]), Core.PiNode(1, Int), Core.UpsilonNode(1), src(R(1)))
        @test !BCA.lowered(src(x, R(1))) && !BCA.lowered(src(R(x)))
    end
end

# `typeintersect` takes two type variables for one if they stand in a `Union`, and the type of a tested value can then be too small
@testset "intersections of types" begin
    B = "struct Bx; x::(Tuple{Any, Union{Int8, Pair{Int,T}},Any} where T); end\nstruct By; x::Tuple{Any,Any,Any}; end\n"
    # The types are constants. A type that is written in the function would be made there, and that is refused for another reason
    f(T, B1) = B * "const B1 = $B1\nconst B2 = Union{Tuple{Vector{Int},Pair,Vector{Vector{Int}}},Type{Int}}\n@borrowck f(b::$T) = (x = b.x; if x isa B1; if x isa B2; return 1; end; end; 0)"
    pair("two variables", "f, (Bx,)", f("Bx", "(Tuple{S,Any,Vector{S}} where S)"), f("Bx", "Tuple{Vector{Int},Pair{Int,Int},Vector{Vector{Int}}}"))
    # With so many cases that inference takes them at once, a method can be found for too few of them, also if all types are concrete. Here Julia calls the second method for `(Int8(1), Int8[1], Int8(1))`
    many(y) = """
        struct M; x::Union{Int8,Vector{Int}}; y::Union{Vector{Vector{Int}},Vector{Int8}}; z::Union{Int8,Int16}; end
        @borrowck @noinline h(x::Union{Nothing,S}, y::$y, z::Int8) where S = x isa Int8 ? 1 : 2
        @borrowck @noinline h(x, y, z) = 3
        @borrowck f(b::M) = h(b.x, b.y, b.z)
        """
    pair("many cases", "f, (M,)", many("Vector{S}"), many("Vector"))
    # four cases are looked at one by one
    @test attack(replace(many("Vector{S}"), "z::Union{Int8,Int16}" => "z::Int8"), "f, (M,)").status === :accepted
    # right, wrong: (a, b, the claim). Each wrong claim leaves out a value of both types
    for (a, b, right, wrong) in Any[(Integer, Union{Int,String}, Int, Union{}), (Tuple{Integer,Any}, Tuple{Any,String}, Tuple{Integer,String}, Tuple{Int,String}),
        (Union{Int,Vector{Int}}, AbstractVector, Vector{Int}, Union{}), (Core.TypeEgal{Int}, DataType, Core.TypeEgal{Int}, Union{}), (Core.TypeEgal{Int}, Union{Number,DataType}, Core.TypeEgal{Int}, Union{}),
        (Tuple{Any,Core.TypeEgal{Int}}, Tuple{T,Type{T}} where T<:Integer, Tuple{Int,Core.TypeEgal{Int}}, Tuple{Bool,Core.TypeEgal{Int}}),
        (Tuple{Int,Vararg{Any}}, Tuple{Any,String}, Tuple{Int,String}, Tuple{Int,Symbol}), (Vector{Int}, Vector{T} where T<:Real, Vector{Int}, Vector{Bool})]
        @test BCA.meets(a, b, right) && BCA.meets(b, a, right) && !BCA.meets(a, b, wrong) && !BCA.meets(b, a, wrong)
    end
    for (a, b) in Any[(Int, String), (Int, Type), (Tuple{Int,Int}, Type), (Tuple{Int}, Tuple{Int,Int}), (Tuple{Int,Any}, Tuple{String,Any}), (Vector{Int}, Vector{Bool}), (Core.TypeEgal{Int}, Union), (Core.TypeEgal{Vector}, DataType),
                      (AbstractString, Vector{Int}), (Tuple{Vararg{Int}}, Tuple{String}), (Tuple, Vector)]
        @test BCA.disjoint(a, b) && BCA.disjoint(b, a) && typeintersect(a, b) === Union{}
    end
    # these have a common value, or it is not known
    for (a, b) in Any[(Int, Any), (Type, DataType), (Type{Int}, DataType), (Type, Any), (Vector, Vector{Int}), (Tuple{Vararg{Int}}, Tuple{Vararg{String}}), (AbstractVector, Vector), (Core.TypeEgal{Int}, DataType), (Integer, Real),
                      (Vector{T} where T<:Integer, Vector{T} where T<:Real), (Type{Vector}, UnionAll), (Tuple{Any}, Tuple{Any,Vararg{Any}})]
        @test !BCA.disjoint(a, b) && !BCA.disjoint(b, a)
    end
end

# A type as an element of a tuple has the type `DataType`, so for `(Int,)` there is no `T` in `x::Tuple{Type{T}}`. Inference takes it for defined
@testset "type parameters that are not defined" begin
    bad = "@noinline BAD() = unsafe_load(Ptr{Int}(8))\n"
    for (name, sig) in (("a tuple", "x::Tuple{Type{T},Any}"), ("only one element", "x::Tuple{Type{T}}"), ("a bound", "x::S"), ("varargs", "x::Tuple{Vararg{Type{T}}}"))
        where_ = name == "a bound" ? "where {T, S<:Tuple{Type{T},Any}}" : "where T"
        value = name == "only one element" || name == "varargs" ? "(Int,)" : "(Int, 1)"
        pair(name, "f, ()", bad * "@borrowck @noinline h($sig) $where_ = @isdefined(T) ? 7 : BAD()\n@borrowck f() = h($value)",
             bad * "@borrowck @noinline h(x::Tuple{T,Vararg{Any}}) where T = @isdefined(T) ? 7 : BAD()\n@borrowck f() = h($value)")
    end
    pair("a handler", "f, ()", bad * "@borrowck h(x::Tuple{Type{T},Any}) where T = (try; T; 1; catch; BAD(); end)\n@borrowck f() = h((Int, 1))", bad * "@borrowck h(x::Type{T}) where T = (try; T; [1][1]; catch; 2; end)\n@borrowck f() = h(Int)")
    pair("it is known that there is none", "f, ()", bad * "@borrowck h(x::Union{Nothing,T}) where T = (Core.donotdelete(); @isdefined(T) ? 7 : BAD())\n@borrowck f() = h(nothing)", bad * "@borrowck h(x::Union{Nothing,T}) where T = (Core.donotdelete(); @isdefined(T) ? 7 : 8)\n@borrowck f() = h(nothing)")
    # If the types of the call are not known, as below a trusted method, only the signature shows it: `(Int, 1)` is a `Tuple{DataType,Int}` and has no `T`, but inference says that `h` does not throw
    h(sig, body="try; return g(x); catch; return 2; end") = """
        mutable struct Any1; t::Any; end
        const HIDDEN = Any1((Int, 1))
        @noinline h($sig) where T = (Core.donotdelete(T); 1)
        h(x) = 5
        @own trusted=because g(x::Int) = h(HIDDEN.t)
        @borrowck f(x::Int) = ($body)
        """
    mi = load_case(Case("attack", :may, 1, "f, (Int,)", Symbol[], "", h("x::Tuple{Type{T},Any}")))
    @test_throws UndefVarError invokelatest(invokelatest(getglobal, mi.def.module, :f), 1)
    @test run_check(mi, core_table()).status === :refused
    @test attack(h("x::Tuple{T,Any}", "g(x)"), "f, (Int,)").status === :accepted && attack(h("x::Tuple{Type{T},Any}", "g(x)"), "f, (Int,)").status === :refused
    @test attack(h("x::Tuple{Any,Any}", "g(x)") |> x -> replace(x, "Core.donotdelete(T)" => "Core.donotdelete(1)", "where T" => ""), "f, (Int,)").status === :accepted
end

# Inference replaces the types in a recursion by larger ones to come to an end, also if they get smaller each time but another method lies between
@testset "recursion" begin
    P = "struct V{T}; n::Int; end\n"
    # `h` calls `k`, and `k` calls `h`
    pair("types that get smaller", "f, ()",
         P * "@borrowck h(v::V{T}) where T<:Vector = v.n == 0 ? 0 : k(v)\n@borrowck k(v::V{Vector{T}}) where T = h(V{T}(v.n))\n@borrowck h(v::V) = 1\n@borrowck f() = h(V{Vector{Vector{Vector{Vector{Int}}}}}(1))",
         P * "@borrowck h(v::V{T}) where T<:Vector = v.n == 0 ? 0 : k(v)\n@borrowck k(v::V{Vector{T}}) where T = v.n\n@borrowck f() = h(V{Vector{Vector{Vector{Vector{Int}}}}}(1))")
    pair("types that grow", "f, ()", P * "@borrowck h(v::V{T}) where T = v.n > 5 ? 0 : h(V{Vector{T}}(v.n + 1))\n@borrowck f() = h(V{Int}(1))", P * "@borrowck h(v::V{T}) where T = v.n > 5 ? 0 : h(V{T}(v.n + 1))\n@borrowck f() = h(V{Int}(1))")
end

# Inference has wrong results for builtin functions too, if it only has something like `Type{<:Type{<:Integer}}` for an operand
@testset "builtin functions in the native code" begin
    for x in ("x::Type{<:Type{<:Integer}}", "@nospecialize(x::Type{<:Type{<:Integer}})")
        pair("fieldtype", "f, ()", "@borrowck @noinline h($x) = fieldtype(x, 1) === Int ? 7 : 8\n@borrowck f() = h(Core.TypeEgal{Int})", "@borrowck @noinline h(x::DataType) = x === Int ? 7 : 8\n@borrowck f() = h(Int)")
    end
    pair("a comparison that inference decides", "f, ()", "@borrowck @noinline h(x::T) where T<:Integer = T === DataType ? 7 : 8\n@borrowck @noinline k(@nospecialize(x::Integer)) = h(x)\n@borrowck f() = k(1)",
         "@borrowck @noinline h(x::T) where T = T === DataType ? 7 : 8\n@borrowck @noinline k(x) = h(x)\n@borrowck f() = k(Int)")
end

# With a promise about effects, the compiler may remove a call or run it once. `trusted` does not speak for that. So below a trusted method each call has to be known
@testset "below a trusted method" begin
    T = "const RAN = [0]\n"
    many(p) = join(("struct T$i <: A; end\n$(i == 20 ? p : "")h(::T$i; k=1) = (RAN[] += 1; nothing)" for i in 1:20), "\n")
    p = "Base.@assume_effects :total "
    for (name, wrong, right, g) in Any[
        ("a generated function", "@generated h(x) = :(nothing)", "h(x) = nothing", "h(x)"),
        ("a generated function with a promise", p * "@generated h(x) = :(RAN[] += 1; nothing)", "h(x) = (RAN[] += 1; nothing)", "h(x)"),
        ("`iterate`", "struct It; n::Int; end\nh(x...) = nothing\nBase.iterate(i::It) = (1, i.n)\n$(p)Base.iterate(i::It, s::Int) = (RAN[] += 1; nothing)",
            "struct It; n::Int; end\nh(x...) = nothing\nBase.iterate(i::It) = (1, i.n)\nBase.iterate(i::It, s::Int) = (RAN[] += 1; nothing)", "h(It(x)...)"),
        ("`iterate` for a tuple", "h(x...) = nothing\n$(p)k(x...) = nothing", "h(x...) = nothing\nk(x...) = nothing", "(h((x, x)...); k((x, x)...))"),
        ("a method in Base", "@eval Base $(p)attack_h1(x) = nothing", "@eval Base attack_h2(x) = nothing", ("Base.attack_h1(x)", "Base.attack_h2(x)")),
        ("`invokelatest`", "$(join(("struct T$i end\nh(::T$i) = nothing" for i in 1:20), "\n"))\n$(p)h(x::Int) = (RAN[] += 1; nothing)", "$(join(("struct T$i end\nh(::T$i) = nothing" for i in 1:20), "\n"))\nh(x::Int) = nothing", "invokelatest(h, x)"),
        ("an object that is called", "struct P; x::Int; end\n$(p)(p::P)(a) = (RAN[] += 1; nothing)", "struct P; x::Int; end\n(p::P)(a) = (RAN[] += 1; nothing)", "invokelatest(P(x), 1)"),
        ("a finalizer", "struct P; x::Int; end\n$(p)(p::P)(a) = nothing\nmutable struct C; x::Int; end", "struct P; x::Int; end\n(p::P)(a) = nothing\nmutable struct C; x::Int; end", "Core.finalizer(P(x), C(1))"),
        ("many methods", "abstract type A end\n$(many(p))\nconst TS = A[T20()]", "abstract type A end\n$(many(""))\nconst TS = A[T20()]", "h(TS[1])"),
        ("a constant that nobody follows", join(("$(i == 7 ? p : "")h(::Val{$i}) = nothing" for i in 1:40), "\n"), join(("h(::Val{$i}) = nothing" for i in 1:3), "\n"), ("h(Val(x))", "h(Val{3}())")),
        ("a C function", "", "", ("(Base.@assume_effects :total @ccall srand(x::Cuint)::Cvoid)", "(@ccall srand(x::Cuint)::Cvoid)")),
        ("a C function that is a pointer", "const PTR = Ref(C_NULL)", "", ("(@ccall \$(PTR[])()::Cvoid)", "(@ccall srand(x::Cuint)::Cvoid)")),
        # `invoke` with something that dispatch does not find, or in an older world
        ("a method that was replaced", p * "h(x::Int) = (RAN[] += 1; nothing)\nconst OLD = which(h, (Int,))\nh(x::Int) = (RAN[] += 1; nothing)", "h(x::Int) = (RAN[] += 1; nothing)\nconst OLD = h", ("invoke(h, OLD, x)", "invokelatest(OLD, x)")),
        ("a method of another table", "Base.Experimental.@MethodTable MT\nh(x::Int) = nothing\nBase.Experimental.@overlay MT $(p)h(x::Int) = (RAN[] += 1; nothing)\nconst OV = Base._methods_by_ftype(Tuple{typeof(h),Int}, MT, 1, Base.get_world_counter())[1].method", "h(x::Int) = nothing\nconst OV = h",
            ("invoke(h, OV, x)", "invokelatest(OV, x)")),
        ("an older world", p * "h(x::Int) = (RAN[] += 1; nothing)\nk(x::Int) = (h(x); nothing)\nconst W = Base.get_world_counter()\nh(x::Int) = (RAN[] += 1; nothing)", "h(x::Int) = (RAN[] += 1; nothing)\nk(x::Int) = (h(x); nothing)", ("Base.invoke_in_world(W, k, x)", "k(x)")),
        # an operand of an intrinsic function, and of C functions
        ("`atomic_pointermodify`", p * "h(x) = (RAN[] += 1; nothing)\nop(a::Int, b::Int) = (h(a); a + b)\nconst PT = Ptr{Int}(8)", "const PT = Ptr{Int}(8)", ("Core.Intrinsics.atomic_pointermodify(PT, op, 1, :monotonic)", "Core.Intrinsics.pointerset(PT, 1, 1, 1)")),
        ("a pointer to a function for C", "const CF = Ptr{Cvoid}(8)", "", ("ccall(:qsort, Cvoid, (Ptr{Int}, Csize_t, Csize_t, Ptr{Cvoid}), Ptr{Int}(8), 3, 8, CF)", "ccall(:memset, Ptr{Cvoid}, (Ptr{Int}, Cint, Csize_t), Ptr{Int}(8), 0, 8)")),
        ("a text for C", "const TEXT = Ptr{UInt8}(8)", "const TEXT = Ptr{UInt8}(8)", ("ccall(:jl_eval_string, Any, (Ptr{UInt8},), TEXT)", "ccall(:strlen, Csize_t, (Ptr{UInt8},), TEXT)")),
        # methods of the program for what the compiler believes to know, or what Julia itself has promised
        ("a method of `!==`", "struct D; v::Int; end\nCore.:(!==)(a::D, b::D) = (RAN[] += 1; false)", "struct D; v::Int; end", "D(x) !== D(2)"),
        ("`convert` in a constructor of vectors", "struct D; v::Int; end\nBase.convert(::Type{D}, x::Int) = (RAN[] += 1; D(x))", "struct D; v::Int; end\nBase.convert(::Type{D}, x::Int) = (RAN[] += 1; D(x))", ("D[x]", "convert(D, x)")),
        # what the method returns is what inference says, so this has to be right too
        ("the result", "h(x::S) where S = S === DataType ? 1 : 2\nstruct S1; t::Type{Int}; end\nconst R1 = Ref{S1}(S1(Int))", "h(x::S) where S = S === DataType ? 1 : 2\nstruct S1; t::Int; end\nconst R1 = Ref{S1}(S1(1))", "h(R1[].t)")]
        gw, gr = g isa Tuple ? g : (g, g)
        make(source, g) = T * source * "\n@own trusted=because g(x::Int) = ($g; nothing)\n@borrowck f(x::Int) = (g(x); x)"
        pair(name, "f, (Int,)", make(wrong, gw), make(right, gr))
        # the audit sees it too
        for (source, call, bad) in ((replace(wrong, "attack_h1" => "attack_h3"), replace(gw, "attack_h1" => "attack_h3"), true), (replace(right, "attack_h2" => "attack_h4"), replace(gr, "attack_h2" => "attack_h4"), false))
            f = load_case(Case("audit", :may, 1, "g, (Int,)", Symbol[], "", make(source, call)))
            w = invokelatest(BCA.AccountWalk, Base.get_world_counter(), BCA.Ledger(Base.get_world_counter(), BCA.FnKey(f), core_table()))
            what = invokelatest(BCA.account_reach, w, f, true)
            @test (name, isempty(what)) == (name, !bad)
        end
    end
    # the name of an argument is no reason
    pair("an argument that is called `trusted`", "f, (Vector{Int},)", "@eval h(trusted::Vector{Int}) = (\$(Expr(:meta, :own, :trusted, :borrow)); trusted[1] = 7; nothing)\n@borrowck f(v::Vector{Int}) = (h(v); 1)",
         "@own t=:mut h(t::Vector{Int}) = (t[1] = 7; nothing)\n@own v=:mut f(v::Vector{Int}) = (h(v); 1)")
    # with both, `trusted` is the argument, and `because` is no mode
    @test attack("@own trusted=because h(trusted::Vector{Int}) = 1\n@borrowck f(v::Vector{Int}) = h(v)", "f, (Vector{Int},)").status in (:refused, :violations)
end

# The parts of this walk one by one. The gate (`walk_code`) and the audit (`account_reach`) have to say the same
@testset "the walk below a trusted method" begin
    world = Base.get_world_counter()
    p = "Base.@assume_effects :total "
    n = 0
    function walks(name, source, bad)
        mod = Module(Symbol(:Walk, n += 1))
        Base.include_string(mod, source)
        mi = Base.method_instance(invokelatest(getglobal, mod, :g), (Int,))
        what = invokelatest(BCA.walk_code, invokelatest(BCA.Kernel, Base.get_world_counter()), mi, true)
        w = invokelatest(BCA.AccountWalk, Base.get_world_counter(), BCA.Ledger(Base.get_world_counter(), BCA.FnKey(mi), core_table()))
        text = invokelatest(BCA.account_reach, w, mi, true)
        @test (name, bad, what !== nothing, text != "") == (name, bad, bad, bad)
    end
    # (what, the source before `g`, the body of `g`), first with and then without a fault
    B = "bar(@nospecialize(x)) = Base.inferencebarrier(x)\n"
    for (name, w1, g1, w2, g2) in Any[
        # each place where a promise can stand
        ("a statement", "k(x) = x\nh(x) = (Base.@assume_effects :nothrow k(x); 1)", "h(x)", "k(x) = x\nh(x) = (k(x); 1)", "h(x)"),
        ("a C function deeper", "h(x) = (y = Base.@assume_effects :total @ccall abs(x::Cint)::Cint; y + 1)", "h(x)", "h(x) = (y = @ccall abs(x::Cint)::Cint; y + 1)", "h(x)"),
        ("the old form", "h(x) = (y = Base.@assume_effects :total ccall(:abs, Cint, (Cint,), x); y + 1)", "h(x)", "h(x) = (y = ccall(:abs, Cint, (Cint,), x); y + 1)", "h(x)"),
        ("only in the code for all types", "$(p)k(x::Integer) = 1\nk(x::Int) = 1\nh(@nospecialize(x::Integer)) = k(x)", "h(x)", "k(x::Integer) = 1\nk(x::Int) = 1\nh(@nospecialize(x::Integer)) = k(x)", "h(x)"),
        # no source
        ("no source", "h(x) = 1\nonly(methods(h)).source = nothing", "h(x)", "h(x) = 1", "h(x)"),
        # `f(x...)`
        ("an array", "$(p)h(xs::Int...) = 1", "h([x, 1]...)", "h(xs::Int...) = 1", "h([x, 1]...)"),
        ("a memory", "$(p)h(xs::Int...) = 1", "h(Memory{Int}(undef, 2)...)", "h(xs::Int...) = 1", "h(Memory{Int}(undef, 2)...)"),
        ("more than one", "$(p)h(xs::Int...) = 1", "h((x, 1)..., [x]..., (1,)...)", "h(xs::Int...) = 1", "h((x, 1)..., [x]..., (1,)...)"),
        ("a type after an array", "$(p)h(xs::Union{Int,String}...) = 1", "h([x]..., (\"a\",)...)", "$(p)h(x::Int, xs::String) = 1\nh(xs...) = 1", "h((x,)..., (x,)...)"),
        ("types in an array", "h(xs...) = 1\nconst TS = Type{<:Integer}[Int]", "h(TS...)", "h(xs...) = 1\nconst TS = DataType[Int]", "h(TS...)"),
        ("a builtin that calls", "$(p)h(x) = 1\nconst FS = Any[h, 1]", "invokelatest(FS...)", "const FS = Any[1, 1]", "tuple(FS...)"),
        ("another `iterate`", "struct It; end\n$(p)it(x...) = nothing\nh(xs...) = 1", "Core._apply_iterate(it, h, It())", "struct It; end\nit(x...) = nothing\nh(xs...) = 1", "Core._apply_iterate(it, h, It())"),
        ("the function", "struct It; end\nBase.iterate(::It) = nothing\nBase.iterate(::It, x) = nothing\n$(p)h(xs...) = 1", "h(It()...)", "struct It; end\nBase.iterate(::It) = nothing\nBase.iterate(::It, x) = nothing\nh(xs...) = 1", "h(It()...)"),
        # types that are not known
        ("an operand", B * "h(x) = 1", "h(bar(Int)::Type{<:Integer})", B * "h(x) = 1", "h(bar(Int)::DataType)"),
        ("an operand of a builtin", B, "(typeof((bar(Int)::Type{<:Integer}, 1)); 1)", B, "(typeof((bar(Int)::DataType, 1)); 1)"),
        ("a function that is not known", B, "bar(abs)(x)", B, "abs(x)"),
        ("a call that can be many methods", B, "bar(x) + 1", B, "(bar(x)::Int) + 1"),
        ("an opaque closure", "const OC = Base.Experimental.@opaque (x::Int) -> x", "OC(x)", "const OC = (x::Int) -> x", "OC(x)"),
        # other statements
        ("a function for C", "h(x) = 1", "@cfunction(h, Int, (Int,))", "h(x) = 1", "h(x)"),
        ("an object for C", "$(p)h(x) = 1", "@ccall jl_typeof(h::Any)::Any", "$(p)h(x) = 1", "(h; @ccall abs(1::Cint)::Cint)")]
        walks(name, "$w1\ng(x::Int) = ($g1; nothing)", true)
        walks(name, "$w2\ng(x::Int) = ($g2; nothing)", false)
    end
    # the type of a type parameter: with `Vector{T}` it is again one, if `T` is not a type of types
    for t in Any[Type{T} where T, Type{T} where T<:Integer, Type{T} where T<:Tuple, Type{T} where T<:Union{Int,String}, Type{T} where T<:Tuple{Vararg{Int}}, Type{T} where T<:(Vector{S} where S<:Real)]
        @test BCA.is_any_type(t) && BCA.account_parameter_type(t)
    end
    for t in Any[Type{Int}, Int, Vector{T} where T, Type{Vector{T}} where T, Type{T} where T>:Int, Type{T} where T<:Type, Type{T} where T<:Type{<:Integer}, Type{T} where T<:Union{Int,DataType}, Type{T} where T<:Union{DataType,Int},
                 Type{T} where T<:Tuple{Type}, Type{T} where T<:Tuple{Vararg{Type}}, Type{T} where T<:(Vector{S} where S<:Type), Type{T} where T<:Vector{Type{Int}}]
        @test !BCA.is_any_type(t) && !BCA.account_parameter_type(t)
    end
    # the calling convention
    c(how) = Expr(:foreigncall, Expr(:tuple, QuoteNode(:f)), Cvoid, Core.svec(), 0, how)
    for (how, bad) in Any[(QuoteNode(:ccall), false), (QuoteNode((:ccall, 0x0000, false)), false), (QuoteNode(Core.svec(1, 1, :ccall)), false), (QuoteNode(Core.svec(1, 1, (:ccall, 0x0000, true))), false),
        (QuoteNode((:ccall, 0x0001, false)), true), (QuoteNode(Core.svec(1, 1, (:ccall, 0x0100, false))), true), (QuoteNode((:ccall,)), true), (1, true)]
        for x in (c(how), Expr(:(=), Core.SlotNumber(2), c(how)))
            @test BCA.promises_c(x) == BCA.account_c_effects(x) == bad
        end
    end
    @test BCA.promises_c(Expr(:foreigncall, 1)) && BCA.account_c_effects(Expr(:foreigncall, 1)) && !BCA.promises_c(1) && !BCA.account_c_effects(1)
end

@testset "`check` does not throw" begin
    for source in ("@eval f(x::Int) = (y = \$(Core.EnterNode(3)); x)", "g(x) = 1\nf(x::Int) = g(Union{})")
        mi = load_case(Case("throws", :may, 1, "f, (Int,)", Symbol[], "", source))
        @test BCA.refused(invokelatest(BCA.check, Base.get_world_counter(), mi, core_table()))
    end
    # whatever happens inside
    L = invokelatest(BCA.check, Base.get_world_counter(), load_case(Case("throws", :may, 1, "f, (Int,)", Symbol[], "", "@borrowck f(x::Int) = x")), BCA.RowTable(Vector{BCA.Row}(undef, 1), BCA.Maker[], BCA.Need[]))
    @test BCA.refused(L)
end

# The compiler runs a function while it compiles, if it knows the arguments and that there are no effects. Then it knows a number or a type of which the check only knows a type, and what it makes of this
# was not tested: a wrong idea of what can throw, or of the intersection of two types
@testset "what only the compiler knows" begin
    # `y` in the handler, for which the compiler has the number that it knows
    body(helper, value, read) = """
        $(startswith(helper, "@") ? helper : "")
        @borrowck function f(n::Int)
            $(startswith(helper, "@") ? "" : helper)
            y = $value
            try
                y = n
                m = Vector{Int8}(undef, 70368744177664)
                y = $value
                n == m[1] && throw(ErrorException("no"))
            catch
                b = Vector{Int}(undef, $read); b[1000000000] = 5
                return length(b)
            end
            return 0
        end
        """
    for (name, helper, value) in (("a closure", "h = k -> (r = Ref(k); r[] * 1000000)", "h(1000)"), ("not all arguments are known", "h = (k, m) -> (r = Ref(k); m == 7 ? r[] : r[])", "h(1000000000, n)"),
                                  ("a method with a signature", "@borrowck h(k::Int) = (r = Ref(k); r[] * 1000000)", "h(1000)"), ("a method of Julia", "", "1000^4"))
        # (that the function itself is not run needs another right program: here the result does not depend on constants)
        pair(name, "f, (Int,)", body(helper, value, "y"), body(replace(helper, "Ref(k)" => "Ref(k + n)", "h(k::Int)" => "h(k::Int, n::Int)"), replace(value, "h(1000)" => startswith(helper, "@") ? "h(1000, n)" : "h(1000)", "1000," => "n,", "1000^4" => "1000 * 1000"), "n"))
    end
    # a type, without a `try`
    B = """
        struct Bx; x::(Tuple{Any, Union{Int8, Pair{Int,T}},Any} where T); end
        const B1 = Tuple{S,Any,Vector{S}} where S
        const W = Union{Tuple{Vector{Int},Pair,Vector{Vector{Int}}},Type{Int}}
        const C2 = Tuple{Vector{Int},Pair{Int,Vector{Int}},Vector{Vector{Int}}}
        """
    test(x, y) = "x = b.x; if x isa $x; if x isa $y; if x isa C2; return x[2].second[1]; end; end; end; 0"
    right = B * "@borrowck f(b::Bx) = (x = b.x; if x isa C2; return x[2].second[1]; end; 0)"
    pair("a type", "f, (Bx,)", B * "@borrowck f(b::Bx) = (h = () -> (r = Ref{UnionAll}(B1); r[]); k = () -> (r = Ref{Union}(W); r[]); $(test("h()", "k()")))", right)
    pair("a type of a method with a signature", "f, (Bx,)", B * "@borrowck h() = (r = Ref{UnionAll}(B1); r[])\n@borrowck k() = (r = Ref{Union}(W); r[])\n@borrowck f(b::Bx) = ($(test("h()", "k()")))", right)
    for test in ("n isa T ? 1 : 2", "(n::T; 1)"), kind in ("Type", "DataType")
        pair("a test with a type that is not known", "f, (Int,)", "@borrowck f(n::Int) = (T = Ref{$kind}(Int)[]; $test)", "@borrowck f(n::Int) = (T = Int; $test)")
    end
    # without anything else that is wrong
    pair("a result that is not known", "f, (Int,)", "@borrowck f(n::Int) = (h = k -> (r = Ref(k); r[] * 1000); h(5) + n)", "@borrowck f(n::Int) = (h = k -> k * 1000; h(5) + n)")
    # what a method of Julia gives is a claim like others: `reinterpret` asks for bits of the type, and the compiler knows the answer
    pair("below a method of Julia", "f, (Int,)", "@borrowck h(k::Int) = (r = Ref(k); r[])\n@borrowck f(n::Int) = reinterpret(UInt, h(5) + n)", "@borrowck h(k::Int) = k\n@borrowck f(n::Int) = reinterpret(UInt, h(5) + n)")
    # methods of Julia are run, but not one that a program adds, and none that calls one
    pair("a method of a program below one of Julia", "f, (Int,)", "struct N; n::Int; end\n@borrowck Base.:*(a::N, b::N) = (r = Ref(a.n); N(r[] * b.n))\n@borrowck f(n::Int) = (N(5) * N(7)).n + n",
         "struct N; n::Int; end\n@borrowck Base.:*(a::N, b::N) = N(a.n * b.n)\n@borrowck f(n::Int) = (N(5) * N(7)).n + n")
end

# If the compiler leaves out a handler, the exception goes on to the next one in the same method
@testset "the next handler" begin
    N(first, read, handler) = """
        struct E <: Exception; end
        @borrowck @noinline function h(n::Int)
            a = () -> Vector{Int8}(undef, 70368744177664)
            u = (m, n) -> (r = Ref(m); r[] == 1 ? length(@noinline a()) : throw(E()))
            y = 1000000000; z = n; k = 0
            try
                try
                    $first; k = u(1, n); y = 1000000000
                catch
                    $handler
                end
                n == -7 && throw(E())
            catch
                b = Vector{Int}(undef, $read); b[1000000000] = 5
                return length(b)
            end
            k
        end
        @borrowck f(n::Int) = h(n)
        """
    pair("a number", "f, (Int,)", N("y = n", "y", "return 0"), N("y = n", "z", "return 0"))
    pair("in a loop", "f, (Int,)", "@borrowck function f(n::Int)\n y = n\n try\n for i in 1:3\n try\n y = i; i > 1 && throw(1)\n catch\n continue\n end\n i == n && throw(2)\n end\n catch\n return y\n end\n 0\nend",
         "@borrowck function f(n::Int)\n y = n\n try\n for i in 1:3\n try\n z = i; i > 1 && throw(1)\n catch\n continue\n end\n i == n && throw(2)\n end\n catch\n return y\n end\n 0\nend")
end

# Programs that Julia compiles wrongly, without any violation in the source. Each was accepted once. Nothing here is about the values that they give (`julia --compile=min` shows the right ones):
# the checker refuses their shape, and the one next to them has another shape
@testset "what the compiler gets wrong" begin
    any = "@noinline @own any1(n::Int) = n\n@borrowck @noinline ck(n::Int) = n > 3 ? throw(1) : n\n"
    for (name, call, wrong, right) in Any[
        # `cfg_simplify!` deletes the edge from the end of the loop to its start: -1 instead of 10
        ("a loop in a `catch`", "f, (Int,)", any * "@borrowck @inline function sumto(b::Int, n::Int)\n try\n ck(b)\n catch\n s = 0\n for i in 1:n; s += i; end\n return s\n end\n -1\nend\n@borrowck f(b::Int) = sumto(b, 4)",
            "@borrowck @inline sumto(n::Int) = (s = 0; for i in 1:n; s += i; end; s)\n@borrowck f(b::Int) = sumto(b)"),
        ("a variable without a value in a `catch`", "f, (Int,)", any * "@borrowck function f(n::Int)\n local y\n if n > 5; y = Int8(1); end\n if n < 5 && n < 4; y = any1(n); end\n try; ck(n); catch; return (@isdefined(y) ? 1 : 2); end\n 0\nend",
            any * "@borrowck f(n::Int) = (y = 0; n < 4 && (y = any1(n)); y)"),
        # `sroa_pass!` replaces `v isa Int` by a variable, and uses it for `v` too
        ("a loop variable that takes the result of its own test", "f, (Int,)", "@borrowck f(n::Int) = (v = 7; i = 0; while i < n; i += 1; v = v isa Int; end; v isa Int ? 1 : 2)",
            "@borrowck f(n::Int) = (v = true; i = 0; while i < n; i += 1; v = !v; end; v ? 1 : 2)"),
        ("the same, through an inlined function", "f, (Int,)", "@borrowck @inline g(v) = v === 1\n@borrowck f(n::Int) = (v = 1; for i in 1:n; v = g(v); end; v === 1 ? 1 : 2)",
            "@borrowck @inline g(v) = v === 1 ? 2 : 1\n@borrowck f(n::Int) = (v = 1; for i in 1:n; v = g(v); end; v === 1 ? 1 : 2)"),
        # inference says that `T` is `DataType`
        ("a type parameter for two types", "f, (S,)", "struct S; x::DataType; y::DataType; end\n@borrowck g(::T, ::T) where T = T === DataType ? 1 : 2\n@borrowck f(s::S) = g(s.x, s.y)",
            "struct S; x::DataType; y::DataType; end\n@borrowck f(s::S) = s.x === s.y ? 1 : 2"),
        ("arithmetic with 16 bits", "f, (Float16,)", "@borrowck f(x::Float16) = x * x", "@borrowck f(x::Float32) = x * x")]
        call = name == "arithmetic with 16 bits" ? (call, "f, (Float32,)") : (call, call)
        r, s = attack(wrong, call[1]), attack(right, call[2])
        @test (name, r.status, BorrowCoreTest.phrases(r)) == (name, :refused, [:native])
        @test (name, s.status) == (name, :accepted)
        s.status === :accepted || println(name, ": ", s)
    end
end

# A pointer keeps nothing alive, and nothing says when it ends
@testset "pointers" begin
    P = """
        struct Hidden; p::Ptr{Int}; end
        mutable struct Handle; const p::Ptr{Int}; end
        @own trusted=:x ret=:v fp(v::Vector{Int}) = (length(v) == 0 && throw(ArgumentError("")); Core.bitcast(Ptr{Int}, getfield(getfield(v, :ref), :ptr_or_offset)))
        @own trusted=:x ld(p::Ptr{Int}) = unsafe_load(p)
        @own trusted=:x ret=:v hid(v::Vector{Int}) = Hidden(Core.bitcast(Ptr{Int}, getfield(getfield(v, :ref), :ptr_or_offset)))
        @own trusted=:x ld(p::Hidden) = unsafe_load(p.p)
        @own trusted=:x ret=:v han(v::Vector{Int}) = Handle(Core.bitcast(Ptr{Int}, getfield(getfield(v, :ref), :ptr_or_offset)))
        @own trusted=:x ld(p::Handle) = unsafe_load(p.p)
        """
    f(x) = P * "@borrowck f(n::Int) = (v = Vector{Int}(undef, 100000); v[1] = n; $x)"
    for wrong in ("p = fp(v); ld(p)", "r = Ref(fp(v)); ld(r[])", "t = (fp(v), 1); ld(t[1])", "ld((; a=fp(v)).a)", "ld(Pair(fp(v), 1).first)", "p = hid(v); ld(p)", "p = han(v); ld(p)")
        pair(wrong, "f, (Int,)", f(wrong), f("r = Ref(v); r[][1]"))
    end
    refuses(call, source) = (r = attack(source, call); r.status === :refused && BorrowCoreTest.phrases(r) == [:operand])
    @test refuses("f, (Ptr{Int},)", "@borrowck f(p::Ptr{Int}) = 1") && refuses("f, (Ptr{Int},)", "@borrowck g(p) = 1\n@borrowck f(p) = g(1)")
    @test attack("@borrowck f(p) = 1", "f, (UInt,)").status === :accepted
    for (T, yes) in Any[(Ptr{Int}, true), (Ptr, true), (Union{Nothing,Ptr{Int}}, true), (Union{Ptr{Int},Vector{Int}}, true), (Union{Int8,String}, false), (Cwstring, true), (Core.LLVMPtr{Int,1}, true), (Tuple{Vararg}, false), (NamedTuple{(:a,),<:Tuple{Ptr}}, true), (Vector{Ptr{Int}}, true), (Vector{Int}, false), (Tuple{Int,Ptr{Int}}, true), (Tuple{Vararg{Ptr{Int}}}, true), (Tuple{Int,Int}, false),
                        (@NamedTuple{a::Ptr{Int}}, true), (Base.RefValue{Ptr{Cvoid}}, true), (Base.RefValue{Any}, false), (Cstring, true), (Any, false), (Type{Ptr{Int}}, false), (Core.Const(Ptr{Int}), false), (Core.Const(C_NULL), true),
                        (Vector{<:Ptr}, true), (Memory{Tuple{Ptr{Int},Int}}, true), (Base.RegexMatch, false), (Expr, false), (Union{}, false)]
        @test (T, BCA.holds_pointer(T), BCA.account_pointer(T)) == (T, yes, yes)
    end
    # a type of a program: its fields, and not its parameters
    p = Core.eval(Module(), :(struct S{T}; x::T; end; struct U{T}; n::Int; end; abstract type A{T}; end; struct Grow{T}; x::Union{Nothing,Grow{Tuple{T}}}; end; struct Cwstring; n::Int; end; (S, U, A, Grow, Cwstring)))
    for (T, yes) in Any[(p[1]{Ptr{Int}}, true), (p[1]{<:Ptr}, true), (p[1]{Int}, false), (p[1], false), (p[2]{Ptr{Int}}, false), (p[3]{Ptr{Int}}, false), (p[4]{Int}, true), (p[5], false)]
        @test (T, BCA.holds_pointer(T), BCA.account_pointer(T)) == (T, yes, yes)
    end
    # a type that has itself in a field
    m = Core.eval(Module(), :(mutable struct Node; next::Union{Nothing,Node}; end; mutable struct NodeP; next::Union{Nothing,NodeP}; p::Ptr{Int}; end; (Node, NodeP)))
    @test !BCA.holds_pointer(m[1]) && !BCA.account_pointer(m[1]) && BCA.holds_pointer(m[2]) && BCA.account_pointer(m[2])
end

# Who writes `:move` for a handle that is only a number thinks that it cannot be used again. (The other modes and types are in signatures.jl)
@testset "a mode that has no effect" begin
    H(type, use) = """
        $type
        @own trusted=:alloc al(n::Int) = UInt(Base.Libc.malloc(8))
        @own trusted=:free h=:move fr(h::H) = (ccall(:free, Cvoid, (Ptr{Cvoid},), Core.bitcast(Ptr{Cvoid}, h.p)); nothing)
        @borrowck f(x::Int) = (h = H(al(x)); fr(h); $use 1)
        """
    for type in ("mutable struct H; const p::UInt; end", "struct H; p::UInt; end")
        pair(type, "f, (Int,)", H(type, "fr(h);"), H("mutable struct H; p::UInt; end", ""))
    end
end

# The name of a type says nothing about who made it
@testset "a struct with a name like that of a closure" begin
    C(name, use) = """
        struct $name <: Function; r::Vector{Int}; i::Int; $name(r, i) = i <= length(r) ? new(r, i) : throw(1); end
        macro mk(T, args...) esc(Expr(:new, T, args...)) end
        @own trusted=:x at(c::$name) = @inbounds c.r[c.i]
        @borrowck f(n::Int) = $use
        """
    pair("new", "f, (Int,)", C("var\"#F\"", "at(@mk(var\"#F\", [1], n))"), "@borrowck f(n::Int) = (v = [n]; g = () -> v[1]; g())")
    made = Core.eval(Module(), quote
        struct var"#A" <: Function; r::Vector{Int}; end
        struct var"#B"{a_type} <: Function; a::a_type; end
        mutable struct var"#C" <: Function; r::Core.Box; end
        struct var"#D"{A} <: Function; a::A; global mk(a) = new{typeof(a)}(a); end
        struct E{a_type} <: Function; a::a_type; end
        struct var"#G"{a_type} <: Function; a::a_type; b::Union{Nothing,Int}; end
        struct var"#H"{a_type}; a::a_type; end
        # without a constructor
        struct var"#I"{a_type}; a::a_type; global i(a) = new{typeof(a)}(a); end
        mutable struct var"#J"{a_type} <: Function; a::a_type; global j(a) = new{typeof(a)}(a); end
        struct K{a_type} <: Function; a::a_type; global k(a) = new{typeof(a)}(a); end
        abstract type Below <: Function; end
        struct var"#L"{a_type} <: Below; a::a_type; global l(a) = new{typeof(a)}(a); end
        outer(n) = (b = n; b += 1; (() -> n, () -> b, k -> k, (x, y=n) -> x + y))
        (var"#A", var"#B"{Int}, var"#C", var"#D"{Int}, E{Int}, var"#G"{Int}, var"#H"{Int}, var"#I"{Int}, var"#J"{Int}, K{Int}, var"#L"{Int}, outer)
    end)
    for T in made[1:11]
        @test !BCA.account_closure(T) && !BCA.is_closure_type(T)
    end
    for f in invokelatest(made[12], 1)
        @test BCA.is_closure_type(typeof(f)) && BCA.account_closure(typeof(f))
    end
    # World-age isolation: adding a constructor in a newer world must not affect checks in an older world
    clo_mod = Core.eval(Module(), quote
        using Base: @borrowck
        @borrowck f(n::Int) = (g = x -> x + n; g)
        (f, typeof(f(1)))
    end)
    w1 = Base.get_world_counter()
    mi_clo = Base.Compiler.specialize_method(Base.Compiler._findsup(Tuple{Core.Typeof(clo_mod[1]),Int}, nothing, w1)[1])
    @test BCA.accepted(BCA.verdict(w1, mi_clo, core_table()))
    Core.eval(Module(), :((::Type{$(clo_mod[2])})(x::Int, y::Int) = x + y))
    @test BCA.accepted(BCA.verdict(w1, mi_clo, core_table()))
    v2 = BCA.verdict(Base.get_world_counter(), mi_clo, core_table())
    @test !BCA.accepted(v2) && all(p -> p.kind !== :internal, v2.problems)
end

# Methods with a record of their own: next to each program that a record is for, one that is outside of its types, modes or premises
@testset "audited methods of everyday use" begin
    M = "@own v=:mut @borrowck "
    for (name, call, source, x) in (
        # new elements that nobody has written
        ("resize!, Bool", "f, (Vector{%}, Int)", M * "f(v::Vector{%}, n::Int) = (resize!(v, n); nothing)", ("Bool", "Int")),
        ("resize!, a pointer", "f, (Vector{%}, Int)", M * "f(v::Vector{%}, n::Int) = (resize!(v, n); nothing)", ("Ptr{Int}", "Vector{Int}")),
        # who may change what
        ("resize!, borrowed", "f, (Vector{Int}, Int)", "%f(v::Vector{Int}, n::Int) = (resize!(v, n); nothing)", ("@borrowck ", M)),
        ("empty!, borrowed", "f, (Vector{Int},)", "%f(v::Vector{Int}) = (empty!(v); nothing)", ("@borrowck ", M)),
        ("pop!, borrowed", "f, (Vector{Int},)", "%f(v::Vector{Int}) = pop!(v)", ("@borrowck ", M)),
        ("copyto!, the source", "f, (Vector{Int}, Vector{Int})", M * "f(v::Vector{Int}, w::Vector{Int}) = (copyto!(%); nothing)", ("w, v", "v, w")),
        ("append!, to itself", "f, (Vector{Int}, Vector{Int})", M * "f(v::Vector{Int}, w::Vector{Int}) = (append!(%); nothing)", ("v, v", "v, w")),
        # references to something that can change
        ("push!, a link", "f, (Vector{Vector{Int}}, Vector{Int})", "@own v=:mut % @borrowck f(v::Vector{Vector{Int}}, w::Vector{Int}) = (push!(v, w); nothing)", ("", "w=into(v)")),
        ("append!, elements", "f, (Vector{%}, Vector{%})", M * "f(v::Vector{%}, w::Vector{%}) = (append!(v, w); nothing)", ("Vector{Int}", "String")),
        ("copy, elements", "f, (Vector{%},)", "@borrowck f(v::Vector{%}) = (w = copy(v); length(w))", ("Vector{Int}", "String")),
        ("get, a default", "f, (Dict{Int,%}, %)", "@borrowck f(d::Dict{Int,%}, x::%) = (y = get(d, 1, x); 0)", ("Vector{Int}", "String")),
        ("a value of a Dict", "f, (Dict{Int,Vector{Int}},)", "%@borrowck f(d::Dict{Int,Vector{Int}}) = (push!(d[1], 2); nothing)", ("", "@own d=:mut ")),
        # an element that is still used when the vector is changed
        ("pop!, twice given", "f, (Vector{Vector{Int}},)", "@own v=:mut w=:mut @borrowck g(v::Vector{Vector{Int}}, w::Vector{Int}) = nothing\n" * M * "f(v::Vector{Vector{Int}}) = (w = pop!(v); %)", ("g(v, w)", "push!(w, 1); nothing")),
        # elements of a type of the program
        ("push!, a struct with an array", "f, (Vector{P}, P)", "struct P; x::%; end\n@own v=:mut @borrowck f(v::Vector{P}, p::P) = (push!(v, p); nothing)", ("Vector{Int}", "Int")),
        ("push!, a mutable object", "f, (Vector{P}, P)", "% P; x::Int; end\n@own v=:mut @borrowck f(v::Vector{P}, p::P) = (push!(v, p); nothing)", ("mutable struct", "struct")),
        ("resize!, a struct with a Bool", "f, (Vector{P}, Int)", "struct P; x::%; y::Int; end\n@own v=:mut @borrowck f(v::Vector{P}, n::Int) = (resize!(v, n); nothing)", ("Bool", "Int8")),
        # a type that is only known as a `Type` has two forms, `Type` and `Core.AnyType`
        ("a Dict of types", "f, (Dict{Int,%},)", "@borrowck f(d::Dict{Int,%}) = (d[1] === Int)", ("Type", "Any")),
        ("a vector of types", "f, (Vector{%},)", "@borrowck f(v::Vector{%}) = (v[1] === Int)", ("Type", "Any")),
        # elements that the compiler stores in a loop, and the one range whose length is wrong
        ("fill, a reference", "f, (%,)", "@borrowck f(x::%) = (v = fill(x, 3); length(v))", ("Vector{Int}", "Int")),
        ("fill, a string", "f, (%,)", "@borrowck f(x::%) = (v = fill(x, 3); length(v))", ("String", "Char")),
        ("collect, a long range", "f, (Int,)", "@borrowck f(n::Int) = length(collect(%:n))", ("typemin(Int)", "1")),
        ("collect, an unknown range", "f, (%,)", "@borrowck f(r::%) = length(collect(r))", ("UnitRange{Int}", "Base.OneTo{Int}")),
        ("copy, three dimensions", "f, (Array{Float64,%},)", "@borrowck f(v::Array{Float64,%}) = (w = copy(v); length(w))", ("3", "2")),
        ("popfirst!, borrowed", "f, (Vector{Int},)", "%f(v::Vector{Int}) = popfirst!(v)", ("@borrowck ", M)),
        ("popfirst!, twice given", "f, (Vector{Vector{Int}},)", "@own v=:mut w=:mut @borrowck g(v::Vector{Vector{Int}}, w::Vector{Int}) = nothing\n" * M * "f(v::Vector{Vector{Int}}) = (w = popfirst!(v); %)", ("g(v, w)", "push!(w, 1); nothing")),
        # a Dict: who may change it, what it refers to, and keys with a hash of their own
        ("Dict setindex!, borrowed", "f, (Dict{Int,Int},)", "%f(d::Dict{Int,Int}) = (d[1] = 2; nothing)", ("@borrowck ", "@own d=:mut @borrowck ")),
        ("Dict setindex!, a reference", "f, (%,)", "@borrowck f(x::%) = (d = Dict{Int,%}(); d[1] = x; length(d))", ("Vector{Int}", "Int")),
        ("Dict setindex!, a conversion", "f, (Int,)", "@borrowck f(n::Int) = (d = Dict{Int,Float64}(); d[n] = %; length(d))", ("n", "1.0")),
        # keywords, and an index of the program itself
        ("a keyword that there is not", "f, (Int,)", "@borrowck g(x::Int; a::Int=1, b::Int=2) = x + a + b\n@borrowck f(n::Int) = g(n; %=3)", ("c", "b")),
        ("iterate, a string", "f, (String,)", "@borrowck f(s::String) = (n = 0; for c in s; c === 'a' && (n += 1); end; n + (%))", ("unsafe_load(pointer(s))", "ncodeunits(s)")),
        # a type with more fields than the compiler looks at one by one
        ("many fields", "f, (Int,)", "mutable struct P; a::Int; b::Float64; c::String; d::Vector{Int}; e::Char; end\n@borrowck f(n::Int) = (p = P(1, 1.0, \"a\", [1], 'a'); p.a = n; p.b = 2.0; p.c = \"b\"; p.d = [n]; p.e = %; p.a)", ("n", "'b'")),
        # methods of others
        ("push!, a conversion", "f, (Vector{Float64},)", "struct S <: Real; end\nBase.convert(::Type{Float64}, x::S) = 1.0\n" * M * "f(v::Vector{Float64}) = (push!(v, %); nothing)", ("S()", "1.0")),
        ("a key", "f, (Dict{%,Int}, %)", "struct K; x::Int; end\nBase.hash(x::K, h::UInt) = h\n@borrowck f(d::Dict{%,Int}, k::%) = haskey(d, k)", ("K", "Int")))
        pair(name, replace(call, "%" => x[1]), replace(source, "%" => x[1]), replace(source, "%" => x[2]), replace(call, "%" => x[2]))
    end
end

# LLVM moves the message to the collector that a reference was stored out of a loop, if the object and the reference are the same in each round. A collection in the loop then makes it useless, and what
# was stored is freed (JuliaLang/julia#65995). If the store is not reached, then the object need not exist, and the program crashes. Next to each: another object in each round
@testset "references that are stored in a loop" begin
    P = """
        mutable struct H; a::Vector{Int}; end
        mutable struct K; h::Union{Nothing,H}; end
        @own h=:mut c=into(h) set(h::H, c::Vector{Int}) = (h.a = c; nothing)
        @noinline @own h=:mut c=into(h) set2(h::H, c::Vector{Int}) = (set(h, c); nothing)
        @borrowck use(n::Int) = (s = 0; for i in 1:n; s += length([i, i]); end; s)
        """
    for (name, wrong, right) in (
        ("a field", "h = H([1]); c = [2]; for i in 1:n; use(n); h.a = c; end; h.a[1]", "h = H([1]); c = [2]; for i in 1:n; use(n); h.a = [i]; end; h.a[1]"),
        ("before the loop", "h = H([1]); c = [2]; for i in 1:n; use(n); h.a = c; end; h.a[1]", "h = H([1]); c = [2]; h.a = c; for i in 1:n; use(n); end; h.a[1]"),
        ("while", "h = H([1]); c = [2]; i = 0; while i < n; i += 1; use(n); h.a = c; end; h.a[1]", "h = H([1]); c = [2]; i = 0; while i < n; i += 1; use(n); h.a = copy(c); end; h.a[1]"),
        ("the object is new", "h = H([1]); c = [2]; s = 0; for i in 1:n; h.a = c; s += h.a[1]; end; s", "c = [2]; s = 0; for i in 1:n; h = H([1]); h.a = c; s += h.a[1]; end; s"),
        ("an inner loop", "h = H([1]); for i in 1:n; c = [i]; for j in 1:n; use(n); h.a = c; end; end; h.a[1]", "h = H([1]); for i in 1:n; for j in 1:n; c = [i]; use(n); h.a = c; end; end; h.a[1]"),
        ("an array", "v = Vector{Vector{Int}}(undef, 1); c = [2]; for i in 1:n; use(n); v[1] = c; end; v[1][1]", "v = Vector{Vector{Int}}(undef, 1); for i in 1:n; use(n); v[1] = [i]; end; v[1][1]"),
        ("push!", "v = Vector{Int}[]; c = [2]; for i in 1:n; push!(v, c); end; length(v)", "v = Vector{Int}[]; for i in 1:n; push!(v, [i]); end; length(v)"),
        ("a call", "h = H([1]); c = [2]; for i in 1:n; use(n); set(h, c); end; h.a[1]", "h = H([1]); for i in 1:n; use(n); set(h, [2]); end; h.a[1]"),
        ("two calls", "h = H([1]); c = [2]; for i in 1:n; use(n); set2(h, c); end; h.a[1]", "h = H([1]); c = [2]; use(n); set2(h, c); h.a[1]"),
        ("one of two", "h = H([1]); c = [2]; for i in 1:n; use(n); h.a = i > 3 ? c : [i]; end; h.a[1]", "h = H([1]); c = [2]; for i in 1:n; use(n); h.a = i > 3 ? copy(c) : [i]; end; h.a[1]"),
        # not reached
        ("no object", "c = [2]; x = n > 3 ? H(c) : nothing; s = 0; for i in 1:n; if x isa H && i > 5; x.a = c; end; s += i; end; s",
                      "c = [2]; x = n > 3 ? H(c) : nothing; s = 0; if x isa H && n > 5; x.a = c; end; for i in 1:n; s += i; end; s"),
        ("no object in a field", "c = [2]; k = K(nothing); for i in 1:n; h = k.h; if h !== nothing; h.a = c; end; end; 1",
                                 "c = [2]; k = K(nothing); h = k.h; if h !== nothing; h.a = c; end; 1"))
        pair(name, "f, (Int,)", P * "@borrowck f(n::Int) = ($wrong)", P * "@borrowck f(n::Int) = ($right)")
    end
    pair("a string", "f, (String, Int)",
         "mutable struct HS; s::String; end\n@borrowck f(s::String, n::Int) = (h = HS(\"a\"); for i in 1:n; h.s = s; end; ncodeunits(h.s))",
         "mutable struct HS; s::String; end\n@borrowck f(s::String, n::Int) = (h = HS(\"a\"); h.s = s; for i in 1:n; end; ncodeunits(h.s))")
    @test !BCA.needs_no_barrier(String) && !BCA.needs_no_barrier(Memory{Int})
    @test !BCA.account_silent(String) && !BCA.account_silent(Memory{Int})
    pair("recursion", "f, (Int,)", P * "@own h=:mut c=into(h) g(h::H, c::Vector{Int}, n::Int) = (h.a = c; n < 1 ? 0 : g(h, c, n - 1))\n@borrowck f(n::Int) = (h = H([1]); g(h, [2], n))",
         P * "@own h=:mut c=into(h) g(h::H, c::Vector{Int}, n::Int) = (h.a = [n]; n < 1 ? 0 : g(h, c, n - 1))\n@borrowck f(n::Int) = (h = H([1]); g(h, [2], n))")
    pair("a trusted method", "f, (Int,)", P * "@own h=:mut c=into(h) trusted=because g(h::H, c::Vector{Int}) = (h.a = c; nothing)\n@borrowck f(n::Int) = (h = H([1]); c = [2]; for i in 1:n; g(h, c); end; h.a[1])",
         P * "@own h=:mut c=into(h) trusted=because g(h::H, c::Vector{Int}) = (h.a = c; nothing)\n@borrowck f(n::Int) = (h = H([1]); c = [2]; g(h, c); h.a[1])")
end

# The optimiser takes tuples and objects apart, and puts the code of methods in the place of calls. A test then becomes a variable that is mixed up with others only there
@testset "a part that is a `Bool` or something else" begin
    P = "struct P; x::Union{Nothing,Bool,Int}; end\nmutable struct Q; x::Union{Nothing,Bool,Int}; end\nstruct R{T}; x::T; y::Int; end\n@noinline @borrowck g(x::Int) = x > 1\n@noinline @borrowck g(x::Float64) = 1\n"
    for (name, wrong, right) in (
        ("a tuple in a loop", "v = ([1],); for i in 1:n; v = (v[1] isa Vector{Int},); end; v[1] isa Bool ? 1 : 2", "v = (true,); for i in 1:n; v = (v[1] === true,); end; v[1] ? 1 : 2"),
        ("a struct in a loop", "v = R([1], 1); for i in 1:n; v = R(v.x isa Vector{Int}, 1); end; v.x isa Bool ? 1 : 2", "v = R(false, 1); for i in 1:n; v = R(!v.x, 1); end; v.x ? 1 : 2"),
        ("a tuple in a tuple", "v = (1, ([1],)); for i in 1:n; v = (1, (v[2][1] isa Vector{Int},)); end; v[2][1] isa Bool ? 1 : 2", "v = (1, (true,)); for i in 1:n; v = (1, (!v[2][1],)); end; v[2][1] ? 1 : 2"),
        ("a field", "P(n > 1).x === nothing ? 1 : 2", "P(n).x === nothing ? 1 : 2"),
        ("a field that changes", "q = Q(1); q.x = n > 1; q.x === nothing ? 1 : 2", "q = Q(1); q.x = n; q.x === nothing ? 1 : 2"),
        ("ifelse", "Core.ifelse(n > 3, n > 1, nothing) === nothing ? 1 : 2", "Core.ifelse(n > 3, n > 1, false) ? 1 : 2"),
        ("two methods", "g(n > 1 ? n : 1.0) === 1 ? 1 : 2", "g(n) ? 1 : 2"))
        pair(name, "f, (Int,)", P * "@borrowck f(n::Int) = ($wrong)", P * "@borrowck f(n::Int) = ($right)")
    end
end

# Each call has a type with twice as many parts
@testset "types that grow" begin
    pair("twice", "f, (Int,)", "@noinline @borrowck g(x::Tuple, n::Int) = n == 0 ? 0 : g((x, x), n - 1)\n@borrowck f(n::Int) = g((1,), n)",
         "@noinline @borrowck g(x::Tuple, n::Int) = n == 0 ? 0 : g((n,), n - 1)\n@borrowck f(n::Int) = g((1,), n)")
end

# What the audit once found wrong, as it did not see that a variable is copied to itself
@testset "a variable that gets its own value" begin
    for source in ("(v = [1]; for i in 1:n; v = v; end; v[1])", "(v = [1]; w = [2]; for i in 1:n; v, w = w, v; end; v[1])", "(v = [1]; w = [2]; u = [3]; for i in 1:n; u, v, w = w, u, v; end; v[1])")
        @test attack("@borrowck f(n::Int) = $source", "f, (Int,)").status === :accepted
    end
end

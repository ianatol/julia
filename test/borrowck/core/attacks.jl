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
function pair(name, call, wrong, right)
    r, s = attack(wrong, call), attack(right, call)
    @test (name, r.status in (:refused, :violations)) == (name, true)
    @test (name, s.status) == (name, :accepted)
    s.status === :accepted || println(name, ": ", s)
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
         "@borrowck f(x::Int) = (local y; try; x > 1 && (y = [5]); catch; end; y[1])")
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
    pair("a handler", "f, ()", bad * "@borrowck h(x::Tuple{Type{T},Any}) where T = (try; T; 1; catch; BAD(); end)\n@borrowck f() = h((Int, 1))", bad * "@borrowck h(x::Type{T}) where T = (try; T; 1; catch; 2; end)\n@borrowck f() = h(Int)")
    pair("it is known that there is none", "f, ()", bad * "@borrowck h(x::Union{Nothing,T}) where T = @isdefined(T) ? 7 : BAD()\n@borrowck f() = h(nothing)", bad * "@borrowck h(x::Union{Nothing,T}) where T = @isdefined(T) ? 7 : 8\n@borrowck f() = h(nothing)")
    # Broken: the program is accepted, but an error comes out of `f`, which catches all of them. `(Int, 1)` is a `Tuple{DataType,Int}` and has no `T`, but inference says that `h` does not throw.
    # `hides_type` looks for this, but it only finds a `Type{T}` that is a `DataType`, which none is any more. If all types of the call are known, it is found in another way
    h(sig) = """
        mutable struct Any1; t::Any; end
        const HIDDEN = Any1((Int, 1))
        @noinline h($sig) where T = (Core.donotdelete(T); 1)
        h(x) = 5
        @own trusted=because g(x::Int) = h(HIDDEN.t)
        @borrowck f(x::Int) = (try; return g(x); catch; return 2; end)
        """
    mi = load_case(Case("attack", :may, 1, "f, (Int,)", Symbol[], "", h("x::Tuple{Type{T},Any}")))
    @test_throws UndefVarError invokelatest(invokelatest(getglobal, mi.def.module, :f), 1)
    @test_broken run_check(mi, core_table()).status === :refused
    @test attack(h("x::Tuple{T,Any}"), "f, (Int,)").status === :accepted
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
        # what the method returns is what inference says, so this has to be right too
        ("the result", "h(x::S) where S = S === DataType ? 1 : 2\nstruct S1; t::Type{Int}; end\nconst R1 = Ref{S1}(S1(Int))", "h(x::S) where S = S === DataType ? 1 : 2\nstruct S1; t::DataType; end\nconst R1 = Ref{S1}(S1(Int))", "h(R1[].t)")]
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

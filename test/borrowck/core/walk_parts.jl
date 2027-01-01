# The walk below a trusted method, and the one through the native code, by their parts: the functions of the gate and those of the audit that do the same, next to each other:
#
#     julia test/borrowck/core/walk_parts.jl
#
# attacks.jl has whole programs. Here is what none of them has, as mutants.jl had found a change that nothing noticed.
using Test
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
@isdefined(stage1_table) || include("corpus/rows1.jl")
@isdefined(Case) || include("corpus/corpus.jl")
isassigned(BorrowCoreTest.CORE) || load_core()

module WalkParts
using Test
using ..BorrowCoreTest: BorrowCoreTest, small_fn, C
using ..Main: core_table
const BC = BorrowCoreTest.CORE[]
now() = Base.get_world_counter()
kernel() = invokelatest(BC.Kernel, now(), core_table())
audit(mi) = invokelatest(BC.AccountWalk, now(), BC.Ledger(now(), BC.FnKey(mi), core_table()))
"A new module with this source"
function make(source::String)
    m = Module(:Walked)
    Core.eval(m, :(using Base.Experimental: @max_methods))
    Base.include_string(m, source)
    return m
end
get(m, name) = invokelatest(getglobal, m, name)
instance(@nospecialize(tt)) = C.specialize_method(C._findsup(tt, nothing, now())[1])
instance(m::Module, name::Symbol, ts...) = instance(Tuple{Core.Typeof(get(m, name)),ts...})
names_of(keys) = sort!(String[string(k.mi.def.name, Base.unwrap_unionall(k.mi.specTypes).parameters[2:end], k.consts) for k in keys])

const P = "Base.@assume_effects :total "
E(args...) = Expr(:call, args...)
splat(f, args...) = E(GlobalRef(Core, :_apply_iterate), GlobalRef(Base, :iterate), f, args...)
"What `f(ir, stmt)` says about one statement whose arguments `Argument(2)`, `Argument(3)`, ... have these types"
one(f, stmt, ts...) = (ir = small_fn(Any[stmt], Any[Any]; argtypes=Any[Nothing, ts...]).ir; invokelatest(f, ir, stmt))
A(i) = Core.Argument(i + 1)

@testset "the parts of the walks" begin

"What both walks say about the instance"
function walks(mi, trusted::Bool)
    a, b = invokelatest(BC.walk_code, kernel(), mi, trusted), invokelatest(BC.account_reach, audit(mi), mi, trusted)
    return something(a, ""), b
end
says((a, b), x, y=x) = occursin(x, a) && occursin(y, b) || (println(stderr, "expected ", x, " and ", y, ", got: ", a, " | ", b); false)
fine((a, b)) = (a, b) == ("", "")

@testset "the reasons" begin
    m = make("$(P)promise(x) = x\nh(x) = x\nnone(x) = 1\ng(x::Int) = (h(promise(x)); nothing)\nplain(x::Int) = x\n@generated gen(x) = :x\ng2(x::Int) = (gen(x); nothing)\ng3(x::Int) = (none(x); nothing)
        bad(x) = 1\ng4(x::Int) = (bad(x); nothing)\nempty(x) = 1\ng5(x::Int) = (empty(x); nothing)\ng6(x::Int) = (h(Union{}); nothing)")
    g(name) = instance(m, name, Int)
    @test fine(walks(g(:plain), true)) && fine(walks(g(:g), false))
    @test says(walks(g(:g), true), BC.NOT_READABLE_PROMISE, "promise")
    @test says(walks(g(:g2), true), BC.NOT_READABLE_GENERATED, "is generated")
    only(methods(get(m, :none))).source = nothing
    @test says(walks(g(:g3), true), BC.NOT_READABLE_NO_SOURCE, "has no source")
    # a source that lowering does not make, and one for which inference throws an error
    function code!(name, stmts...)
        x = only(methods(get(m, name)))
        s = copy(Base.uncompressed_ir(x))
        s.code = collect(Any, stmts); s.ssaflags = zeros(UInt32, length(stmts)); s.debuginfo = Core.DebugInfo(:none); s.ssavaluetypes = length(stmts)
        x.source = s
    end
    code!(:bad, Core.ReturnNode(Core.Argument(2)))
    a, b = walks(g(:g4), true)
    @test startswith(a, "the trusted method") && endswith(a, string(": ", BC.NOT_READABLE_SOURCE)) && occursin("no code for", b)
    code!(:empty, Expr(:new), Core.ReturnNode(1))
    a, b = walks(g(:empty), true)
    @test occursin("there is no code for empty", a) && !endswith(a, ": ") && occursin("no code for", b)
    @test says(walks(g(:g6), true), "`Union{}`")
    # the same for a body, and for a row
    @test invokelatest(BC.readable, only(methods(get(m, :bad)))).phrase === :not_readable && invokelatest(BC.readable, only(methods(get(m, :h)))) === nothing
    r = invokelatest(BC.kernel_ir, kernel(), BC.FnKey(g(:bad)))
    @test r.phrase === :native && endswith(r.text, BC.NOT_READABLE_SOURCE)
    @test invokelatest(BC.kernel_ir, kernel(), BC.FnKey(g(:empty))).phrase === :inference
    for (name, text) in (:bad => ": $(BC.NOT_READABLE_SOURCE)", :empty => "(/|\\)?")
        row = invokelatest(BC.mkrow, 1, only(methods(get(m, name))), Tuple{typeof(get(m, name)),Any}, BC.L_READ, (:borrow,), :static)
        why = invokelatest(BC.closed, kernel(), row, g(name))
        @test startswith(why, "no code for $name") && (name === :bad ? endswith(why, text) : !occursin(": ", replace(why, r"at .*:\d+" => "")))
    end
    # what is said about the native code of a method that is not trusted
    @test occursin("one code for many types", something(invokelatest(BC.walk_code, kernel(), instance(make("k(x) = x\nf(@nospecialize(x::Integer)) = k(typeof(x))"), :f, Int), false), ""))
end

@testset "a method without a source" begin
    m = make("a(x) = 1\n@generated b(x) = 1")
    @test invokelatest(BC.promise_of, only(methods(get(m, :b)))) === nothing
    a = only(methods(get(m, :a)))
    a.source = nothing
    @test invokelatest(BC.promise_of, a) === nothing
    c(how) = Expr(:foreigncall, Expr(:tuple, QuoteNode(:f)), Cvoid, Core.svec(), 0, QuoteNode(how))
    for how in (Core.svec(1, 1), Core.svec(1, 1, :ccall, 1), Core.svec())
        @test BC.promises_c(c(how))
    end
    for how in (Core.svec(1, 1), Core.svec(1, 1, :ccall, 1))
        @test BC.account_c_effects(c(how))
    end
end

# The code for more types than those of the call is only looked at for what inference can get wrong. What a trusted method really runs has to be known
@testset "with and without `trusted`" begin
    B = "bar(@nospecialize(x)) = Base.inferencebarrier(x)\n"
    for (source, wide) in ((B * "f(@nospecialize(x::Integer)) = (bar(abs)(x); 1)", false), ("h(x) = 1\nf(@nospecialize(x::Integer)) = (@cfunction(h, Int, (Int,)); 1)", false),
                           ("$(P)h(x) = 1\nf(@nospecialize(x::Integer)) = h(x)", false), ("f(@nospecialize(x::Integer)) = (typeof(x); 1)", true))
        mi = instance(make(source), :f, Int)
        @test fine(walks(mi, false))
        @test all(isempty, walks(mi, true)) == wide && any(isempty, walks(mi, true)) == wide
    end
    # a `try` is refused in all code that can be reached
    @test !any(isempty, walks(instance(make("f(@nospecialize(x::Integer)) = (try; [1][2]; catch; end; 1)"), :f, Int), false))
end

@testset "a recursion comes to an end" begin
    # with one code for all types, there are two instances for each call
    m = make("f(@nospecialize(x::Integer)) = x === 1 ? 1 : f(1)\na(@nospecialize(x::Integer)) = b(x)\nb(@nospecialize(x::Integer)) = x === 1 ? 1 : a(1)")
    for f in (:f, :a), trusted in (false, true)
        @test fine(walks(instance(m, f, Int), trusted))
    end
    key, other = BC.FnKey(instance(m, :f, Int)), BC.FnKey(instance(m, :a, Int))
    there(todo, alls, all, under=fill(false, length(todo)), promised=false) = invokelatest(BC.is_there, todo, alls, under, key, all, promised)
    @test there([key], [true], true) && there([key], [true], false) && there([key], [false], false) && !there([key], [false], true) && !there([other], [true], false) && !there(BC.FnKey[], Bool[], false)
    @test there([key], [true], true, [true], true) && there([key], [true], true, [true], false) && !there([key], [true], true, [false], true)
    @test BC.has_instance([key.mi], key.mi) && !BC.has_instance([other.mi], key.mi)
end

# What a C function runs matters for a trusted method alone
@testset "C functions" begin
    m = make("f(@nospecialize(x::Integer)) = (ccall(:nothing_like_this, Cvoid, (Int,), 1); 1)\nk(x::Int) = (ccall(:abs, Cint, (Cint,), 1); 1)")
    @test fine(walks(instance(m, :f, Int), false)) && says(walks(instance(m, :f, Int), true), "C function") && fine(walks(instance(m, :k, Int), true))
    names(xs) = sort!(String[string(x) for x in xs])
    @test names(BC.QUIET_C_FUNCTIONS) == names(BC.ACCOUNT_C_FUNCTIONS)
end

# A promise of a method of Julia speaks for the methods of Julia
@testset "below a promise of Julia" begin
    m = make("struct D; v::Int; end\nBase.convert(::Type{D}, x::Int) = D(x)\nf(x::Int) = (D[x]; nothing)\ng(x::Int) = (convert(D, x); D[D(1)]; nothing)\nh(x::Int) = (Int[x]; nothing)
        struct E; v::Int; end\nBase.convert(::Type{E}, x::Int) = E(x)\nboth(x::Int) = (convert(E, x); E[x]; nothing)\nother(x::Int) = (E[x]; convert(E, x); nothing)")
    text = "a method of Julia "
    @test says(walks(instance(m, :f, Int), true), "by way of a method of Julia that has a promise", "a method of Julia with a promise") && fine(walks(instance(m, :h, Int), true))
    # the same method, with and without a promise above it
    for name in (:both, :other)
        @test all(!isempty, walks(instance(m, name, Int), true))
    end
    @test fine(walks(instance(m, :f, Int), false))
end

# Methods that a program adds to a function of which the compiler has its own idea
@testset "functions that the compiler knows" begin
    m = make("struct D; v::Int; end\nCore.:(!==)(a::D, b::D) = false\nCore.:(>:)(a::D, b::D) = false\nconst KV = Core.OptimizedGenerics.KeyValue\nKV.get(d::D, k) = 1\nKV.set(d::D, k, v) = d
        f1(x::Int) = (D(x) !== D(2); nothing)\nf2(x::Int) = (>:(D(x), D(2)); nothing)\nf3(x::Int) = (KV.get(D(x), 1); nothing)\nf4(x::Int) = (KV.set(D(x), 1, 2); nothing)\nf5(x::Int) = (!==((D(x), D(2))...); nothing)
        r1(x::Int) = (x !== 2; nothing)\nr2(x::Int) = (>:(Int, Any); nothing)\nr3(x::Int) = (D(x) !== 1; nothing)\nr4(x::Int) = (UnionAll; Core.typename(Int); nothing)")
    for i in 1:5
        @test (i, says(walks(instance(m, Symbol(:f, i), Int), true), "the compiler does not run each method", "the compiler has its own idea")) == (i, true)
    end
    for i in 1:4
        @test (i, fine(walks(instance(m, Symbol(:r, i), Int), true))) == (i, true)
    end
    known(xs) = Set{Any}(xs)
    @test known(BC.ACCOUNT_OWN_IDEA) == known(vcat(BC.COMPILER_KNOWS, Any[f for (f, _) in BC.EXACT_FORMS]))
end

# Builtin functions and opaque closures never run a method that a program defines for their types
@testset "what dispatch does not decide" begin
    for (t, yes) in Any[(typeof(sin), true), (Core.TypeEgal{Int}, true), (Int, true), (Core.OpaqueClosure{Tuple{Int},Int}, false), (Core.OpaqueClosure, false), (Core.Builtin, false), (typeof(isa), false), (Function, false), (Any, false),
                        (Union{Int,typeof(isa)}, false), (Union{typeof(sin),typeof(isa)}, false), (Union{typeof(isa),Core.TypeEgal{Int}}, false), (Union{String,Core.OpaqueClosure}, false), (Union{typeof(sin),typeof(cos)}, true), (Core.IntrinsicFunction, false)]
        @test (t, BC.found_by_dispatch(t), BC.account_dispatched(t)) == (t, yes, yes)
    end
end

# `new` for a type of the program: only in the constructors that stand in the `struct`
@testset "who may use `new`" begin
    m = make("""
        struct V; a::Int; V(a) = new(a); V(a, b; k=1) = new(k); end
        V(a, b, c) = 1
        struct U; a::Int; U(a) = new(a); end
        struct P{T}; a::T; P{T}(a) where T = new{T}(a); P(a::T) where T = new{T}(a); end
        struct Like <: Function; a::Int; Like(a) = new(a); end
        abstract type Fun <: Function end
        struct Like2 <: Fun; a::Int; end
        plain(x) = x
        inside(x) = (var"#ctor-self#" = V; 1)
        value(var"#ctor-self#") = 1
        clos(x) = y -> x + y
        module Other; import ..V; (var"#ctor-self#"::Type{V})(a, b, c, d) = 1; end
        """)
    V, U, Pp, Like = get(m, :V), get(m, :U), get(m, :P), get(m, :Like)
    TE = Core.TypeEgal
    both(mi, T) = (invokelatest(BC.makes_own, mi, T) || invokelatest(BC.is_closure_type, T), invokelatest(BC.account_constructs, mi, T, Base.get_world_counter()))
    plain, I = instance(m, :plain, Int), Int
    # the body with keywords has the type as a later argument
    body = only(x for x in (C.specialize_method(only(methods(f)), Tuple{typeof(f),I,TE{V},I,I}, Core.svec()) for f in (get(m, n).instance for n in names(m; all=true) if occursin("kw_body", string(n)))))
    for (mi, T, yes) in Any[(instance(Tuple{TE{V},I}), V, true), (body, V, true), (instance(Tuple{TE{V},I,I,I}), V, false), (instance(Tuple{TE{U},I}), V, false), (instance(Tuple{TE{V},I}), U, false), (plain, V, false),
                            (instance(m, :inside, I), V, false), (instance(m, :value, I), V, false), (instance(m, :value, TE{Union{V,U}}), V, false), (instance(Tuple{TE{V},I,I,I,I}), V, false),
                            (instance(Tuple{TE{Pp{I}},I}), Pp{I}, true), (instance(Tuple{TE{Pp},I}), Pp{I}, true), (instance(Tuple{TE{Pp{I}},I}), V, false),
                            (plain, typeof(invokelatest(get(m, :clos), 1)), true), (plain, Like, false), (plain, get(m, :Like2), false), (instance(Tuple{TE{Like},I}), Like, true)]
        @test (mi, T, both(mi, T)) == (mi, T, (yes, yes))
    end
end

# What was looked up below a trusted method, and which globals, is evidence like all other
@testset "evidence below a trusted method" begin
    m = make("const N = 5\nh(x) = x + N\nnone(x::String) = 1\nconst HS = Union{typeof(h),typeof(none)}[h]\nh2(x) = x\nafter(x) = (h(x); 1)\nconst R = Ref{Union{Int,String}}(\"a\")\n@eval g(x::Int) = (\$(Expr(:meta, :own, :trusted, :why)); after(x); none(R[]); nothing)\nglobal VAR::Int = 1\nN2() = (VAR; N)\ng2(x::Int) = N2()")
    K = kernel()
    K.ledger = BC.Ledger(now(), BC.FnKey(instance(m, :g, Int)), core_table())
    @test invokelatest(BC.walk_code, K, instance(m, :g, Int), true) === nothing
    looked = [e.method for e in K.ledger.evidence if e isa BC.Lookup]
    uses = [e.ref.name for e in K.ledger.evidence if e isa BC.BindingUse]
    @test only(methods(get(m, :h))) in looked && only(methods(get(m, :after))) in looked && nothing in looked
    @test :N in uses && :h in uses && :after in uses && :getindex in uses
    # there is really no method where this is said
    @test all(e -> !(e isa BC.Lookup) || e.method !== nothing || isempty(Base._methods_by_ftype(e.sig, -1, now())), K.ledger.evidence)
    K.ledger = BC.Ledger(now(), BC.FnKey(instance(m, :g2, Int)), core_table())
    invokelatest(BC.walk_code, K, instance(m, :N2), true)       # the global is a statement of its own
    @test all(e -> e isa BC.Lookup || e isa BC.BindingUse, K.ledger.evidence)
    @test :N in [e.ref.name for e in K.ledger.evidence if e isa BC.BindingUse]
end

@testset "too much code" begin
    n = BC.MAX_BODIES + 5
    m = make(join(("f$i(x) = f$(i + 1)(x)" for i in 1:n), "\n") * "\nf$(n + 1)(x) = 1")
    haskey(ENV, "KERNEL_MUTANTS") || @test says(walks(instance(m, :f1, Int), true), "too much")
end

@testset "`f(x...)`" begin
    m = make("struct Callable end\nh(xs...) = 1")
    h, V = QuoteNode(get(m, :h)), Core.TypeofVararg
    H = typeof(get(m, :h))
    both(stmt, ts...) = (one(BC.splatted_types, stmt, ts...), length(stmt.args) < 4 ? nothing : one(BC.account_splat, stmt, ts...))
    is(stmt, want, ts...) = (r = both(stmt, ts...); r == (want, want) || (println(stderr, r); false))
    @test is(splat(h, A(1)), Any[H, Int, String], Tuple{Int,String}) && is(splat(h, A(1)), Any[H], Tuple{})
    @test is(splat(h, A(1)), Any[H, Vararg{Int}], Vector{Int}) && is(splat(h, A(1)), Any[H, Vararg{Int}], Memory{Int})
    # after an array nothing has a place
    @test is(splat(h, A(1), A(2), A(3)), Any[H, Char, Int, Vararg{Union{String,Symbol}}], Tuple{Char}, Tuple{Int,Vararg{String}}, Tuple{Symbol})
    @test is(splat(h, A(1), A(2)), Any[H, Vararg{Union{Int,String}}], Vector{Int}, Tuple{String})
    # not known
    @test is(splat(h, A(1)), nothing, Union{Tuple{Int},Tuple{String}}) && is(splat(h, A(1)), nothing, Dict{Int,Int}) && is(splat(h, A(1)), nothing, Any)
    @test is(E(GlobalRef(Core, :_apply_iterate), h, h, A(1)), nothing, Tuple{Int})
    @test one(BC.splatted_types, splat(h)) === nothing
    # a builtin function that runs something is asked for by itself
    @test one(BC.splatted_types, splat(GlobalRef(Core, :invokelatest), A(1)), Tuple{Int}) === nothing
    @test one(BC.splatted_types, splat(GlobalRef(Core, :tuple), A(1)), Tuple{Int}) == Any[typeof(tuple), Int]
end

# `many`: 20 methods, more than inference looks at. `all`: 40, more than the walk does
@testset "a call" begin
    m = make("many(x) = 0\nall(x) = 0\n" * join(("struct T$i end\n$(i <= 20 ? "many(::T$i) = $i\n" : "")all(::T$i) = $i" for i in 1:40), "\n") *
        "\n@max_methods 20 function more end\n" * join(("more(::T$i) = $i" for i in 1:20), "\n") * "\nh(x, y) = 1\nh2(x, s::Symbol) = 1\nh2(x, s::Symbol, r...) = 2\nstruct It end\nuser() = 1
        k(x; a=1) = 1\nstruct PP end\n(::Ptr{PP})(x) = 1\nBase.iterate(::It) = nothing\nBase.iterate(::It, ::Any) = nothing")
    user = only(methods(get(m, :user)))
    q(name) = QuoteNode(get(m, name))
    # what is found, and the text of the gate and the audit
    function reach(stmt, all::Bool, ts...; result=Any, by=user)
        a, b = BC.FnKey[], BC.FnKey[]
        ir = small_fn(Any[stmt], Any[result]; argtypes=Any[Nothing, ts...]).ir
        s = invokelatest(BC.reached!, kernel(), a, by, ir, stmt, result, all)
        t = invokelatest(BC.account_reach_call!, audit(instance(m, :user)), b, by, ir, 1, stmt, all)
        return a, something(s, ""), b, t
    end
    finds(r, n) = (length(r[1]), r[2], length(r[3]), r[4]) == (n, "", n, "") || (println(stderr, r); false)
    unknown(r, x=BC.UNKNOWN_CALL, y=BC.ACCOUNT_UNKNOWN) = occursin(x, r[2]) && occursin(y, r[4]) || (println(stderr, r); false)
    for stmt in (E(q(:many), A(1)), splat(q(:many), A(1))), (all, n) in ((true, 21), (false, 0))
        @test finds(reach(stmt, all, stmt.args[1] isa QuoteNode ? Any : Tuple{Any}), n)
    end
    for stmt in (E(q(:all), A(1)), splat(q(:all), A(1)))
        t = stmt.args[1] isa QuoteNode ? Any : Tuple{Any}
        @test unknown(reach(stmt, true, t)) && finds(reach(stmt, false, t), 0)
    end
    for stmt in (E(q(:more), A(1)), splat(q(:more), A(1)))
        @test finds(reach(stmt, false, stmt.args[1] isa QuoteNode ? Any : Tuple{Any}), 20)
    end
    # the same if the number of arguments is not known
    V1 = Vector{Any}
    @test finds(reach(splat(q(:many), A(1)), true, V1), 21) && finds(reach(splat(q(:many), A(1)), false, V1), 0) && finds(reach(splat(q(:more), A(1)), false, V1), 20)
    @test unknown(reach(splat(q(:all), A(1)), true, V1)) && finds(reach(splat(q(:all), A(1)), false, V1), 0)
    # each case of a union, or all at once if there are too many
    U = Union{Int8,Int16,Int32,Int64,UInt8}
    r = reach(E(q(:h), A(1), A(2)), true, Union{Int,String}, Int)
    @test names_of(r[1]) == names_of(r[3]) && length(r[1]) == 2
    r = reach(E(q(:h), A(1), A(2)), true, U, U)
    @test finds(r, 1) && r[1][1].mi.specTypes.parameters[2] == U
    # constant names are a part of what is read
    r = reach(E(q(:h2), A(1), QuoteNode(:a)), true, Int)
    @test finds(r, 1) && r[1][1].consts == r[3][1].consts == ((3, :a),)
    r = reach(E(q(:h2), A(1), QuoteNode(:a)), false, Int)
    @test finds(r, 1) && r[1][1].consts == r[3][1].consts == ()
    r = reach(E(q(:h2), A(1), QuoteNode(:a), QuoteNode(:b)), true, Int)
    @test finds(r, 1) && r[1][1].consts == r[3][1].consts == ((3, :a),)
    # no value
    @test finds(reach(E(q(:h), A(1), A(2)), true, Union{}, Int), 0)
    # something that has no method, but runs something
    @test unknown(reach(E(A(1), 1), true, Core.OpaqueClosure{Tuple{Int},Int})) && finds(reach(E(A(1), 1), false, Core.OpaqueClosure{Tuple{Int},Int}), 0)
    @test unknown(reach(E(A(1), 1), true, Core.Builtin)) && finds(reach(E(A(1), 1), false, Core.Builtin), 0)
    # also if it is one of several
    f1 = Union{typeof(Core.invokelatest),typeof(Core._apply_iterate)}
    @test unknown(reach(E(A(1), 1), true, f1)) && finds(reach(E(A(1), 1), false, f1), 0)
    # a type that is not known
    V = Type{<:Integer}
    vague = "not known which one it is"
    @test unknown(reach(E(q(:h), A(1), 1), true, V), vague, "a type that is not known") && unknown(reach(E(q(:h), A(1), 1), false, V), vague, "a type that is not known")
    @test unknown(reach(splat(q(:h), A(1)), true, Tuple{V}), vague, "a type that is not known") && unknown(reach(splat(q(:h), A(1)), true, V), vague, "a type that is not known")
    @test finds(reach(E(GlobalRef(Core, :apply_type), GlobalRef(Core, :Array), A(1), 1), true, V), 0)
    @test unknown(reach(E(GlobalRef(Core, :apply_type), GlobalRef(Core, :Array), A(1), 1), true, Type{T} where T<:Type), vague, "a type that is not known")
    @test unknown(reach(E(GlobalRef(Core, :tuple), A(1), 1), true, V), vague, "a type that is not known")
    @test finds(reach(E(GlobalRef(Core, :(===)), A(1), 1), true, V; result=Bool), 0)
    @test unknown(reach(E(GlobalRef(Core, :(===)), A(1), 1), true, V; result=Core.Const(false)), vague, "a type that is not known")
    @test unknown(reach(E(GlobalRef(Core, :tuple), A(1), 1), true, V; result=Bool), vague, "a type that is not known")
    # builtin functions that run something
    late = GlobalRef(Core, :invokelatest)
    r = reach(E(late, q(:h), 1, 2), true)
    @test r[2] == r[4] == "" && any(k -> k.mi.def.name === :h, r[1]) && any(k -> k.mi.def.name === :h, r[3])
    @test unknown(reach(E(late, q(:h), 1, 2), false), "cannot be followed", "a call of") && unknown(reach(E(late, q(:all), 1), true))
    @test finds(reach(E(GlobalRef(Core, :svec), q(:all)), true), 0) && finds(reach(E(GlobalRef(Core.Intrinsics, :add_int), 1, 2), true), 0)
    @test finds(reach(splat(GlobalRef(Core, :tuple), A(1)), true, Vector{Int}), 0) && finds(reach(splat(GlobalRef(Core, :tuple), A(1)), false, Vector{Int}), 0)
    # elements that `iterate` finds
    r = reach(splat(q(:user), A(1)), true, get(m, :It))
    @test r[2] == r[4] == "" && names_of(r[1]) == names_of(r[3]) && count(k -> k.mi.def.name === :iterate, r[1]) == 2 && count(k -> k.mi.def.name === :user, r[1]) == 1
    @test unknown(reach(splat(q(:user), A(1)), false, get(m, :It)), "cannot be followed", "f(x...)") && unknown(reach(splat(q(:all), A(1)), true, get(m, :It)))
    @test unknown(reach(E(GlobalRef(Core, :_apply_iterate), GlobalRef(Base, :iterate)), true), "cannot be followed", "f(x...)")

    # something that is given to somebody who can call it
    object(t) = (a = BC.FnKey[]; b = BC.FnKey[]; (invokelatest(BC.reached_as_operand!, kernel(), a, t), length(a), invokelatest(BC.account_reach_object!, audit(instance(m, :user)), b, t), length(b)))
    T(f) = typeof(f)
    @test object(T(tuple)) == object(Core.Const(Core.Intrinsics.add_int)) == (true, 0, true, 0)
    @test object(T(Core.invokelatest)) == object(T(Core._apply_iterate)) == object(Core.Builtin) == (false, 0, false, 0)
    @test object(T(get(m, :many))) == (true, 21, true, 21) && object(T(get(m, :all))) == (false, 0, false, 0) && object(Union{T(get(m, :many)),T(get(m, :user))}) == (true, 22, true, 22) && object(Any)[[1, 3]] == (false, false)

    # C functions, and other statements
    function other(stmt, by, ts...)
        ir = small_fn(Any[stmt], Any[Any]; argtypes=Any[Nothing, ts...]).ir
        a = invokelatest(BC.reached_otherwise!, kernel(), BC.FnKey[], by, ir, stmt)
        b = stmt.head === :foreigncall ? invokelatest(BC.account_reach_c, stmt) : a === nothing ? "" : "x"
        return a === nothing, b == ""
    end
    yes, no = (true, true), (false, false)
    # only one that is known, whatever it gets
    c(f, args...) = Expr(:foreigncall, f, Cvoid, Core.svec(), 0, QuoteNode(:ccall), args...)
    tuple_(xs...) = Expr(:tuple, xs...)
    @test other(c(tuple_(QuoteNode(:memcpy)), A(1)), user, Ptr{Int}) == yes && other(c(tuple_(QuoteNode(:strlen)), q(:all)), user) == yes
    for f in (tuple_(QuoteNode(:qsort)), tuple_(QuoteNode(:jl_eval_string)), tuple_(QuoteNode(:jl_call0)), tuple_(QuoteNode(:nothing_like_this)), tuple_(QuoteNode(:memcpy), "libmine"), tuple_(GlobalRef(Main, :memcpy)), tuple_(:memcpy), tuple_(), A(1), QuoteNode(:memcpy), :memcpy)
        @test (f, other(c(f, A(1)), user, Int)) == (f, no)
    end
    # intrinsic functions, and builtin functions that can call something that dispatch does not find
    I = Core.Intrinsics
    for f in (I.atomic_pointermodify, I.llvmcall, I.cglobal, Core.invoke, Core.invoke_in_world, Core._call_in_world_total), all in (true, false)
        s_ = reach(E(QuoteNode(f), 1, q(:h)), all)
        @test (f, isempty(s_[2]), isempty(s_[4])) == (f, false, false)
    end
    @test finds(reach(E(QuoteNode(I.pointerref), 1, 2, 3), true), 0)
    names(xs) = sort!(String[string(x) for x in xs])
    @test names(BC.CALLING_BUILTINS) == names(BC.ACCOUNT_CALLERS)
    @test all(f -> BC.quiet_intrinsic(f) == BC.account_plain_intrinsic(f), [getfield(I, n) for n in Base.names(I; all=true) if getfield(I, n) isa Core.IntrinsicFunction])
    @test other(Expr(:foreignglobal, Expr(:tuple, QuoteNode(:f))), user) == yes && other(Expr(:new, Int), user) == yes && other(Expr(:cfunction), user) == no && other(Expr(:method), user) == no

    # how many methods matter for inference
    kw(f, n=3) = Any[typeof(Core.kwcall), NamedTuple, T(f)][1:n]
    limits(ts, by=user) = (invokelatest(BC.methods_limit, kernel(), by, ts), invokelatest(BC.account_limit, audit(instance(m, :user)), by, ts))
    @test limits(Any[T(get(m, :many)), Any]) == (16, 16) && limits(Any[T(get(m, :more)), Any]) == limits(kw(get(m, :more))) == (20, 20) && limits(kw(1, 2)) == (16, 16)
    @test limits(Any[T(get(m, :more)), Any, T(get(m, :many))]) == (20, 20)
    # a module can ask for more. The macro only takes up to 4, but the expression can be written without it
    for (n, limit) in ((3, 16), (30, 30))
        asks = make("asks() = 1")
        Core.eval(asks, Expr(:meta, :max_methods, n))
        @test limits(Any[T(get(m, :many)), Any], only(methods(get(asks, :asks)))) == (limit, limit)
    end
    matches(ts) = length(invokelatest(BC.inferred_matches, kernel(), user, ts))
    @test matches(Any[T(get(m, :many)), Any]) == 0 && matches(Any[T(get(m, :more)), Any]) == 20
end

# If lookup finds a method with types that are too small, then it is not known what is called
@testset "a wrong intersection" begin
    B = "struct Bx; x::(Tuple{Any, Union{Int8, Pair{Int,T}},Any} where T); end\nstruct By; x::Tuple{Int,Int8,Vector{Int}}; end\nh(x::Tuple{S,Any,Vector{S}}) where S = 1\n"
    for (T, right) in (("Bx", false), ("By", true))
        m = make(B * "g(b::$T) = (h(b.x); 1)")
        mi = instance(m, :g, get(m, Symbol(T)))
        a, b = walks(mi, true)
        @test (a == "", b == "") == (right, right)
        r = invokelatest(BC.mkrow, 1, mi.def, Tuple{typeof(get(m, :g)),Any}, BC.L_READ, (:borrow,), :static; below=Method[only(methods(get(m, :h))), which(getproperty, (Any, Symbol))])
        why = invokelatest(BC.closed, kernel(), r, mi)
        @test right ? why === nothing : occursin("not sure what can be called", something(why, ""))
    end
end

# The audit alone: calls and tickets that the gate would have refused, so that no program gets that far
@testset "the audit without the gate" begin
    says_(w, x) = any(r -> occursin(x, r.text), w.found)
    # a trusted method that calls something that is not allowed
    m = make("$(P)promise(x) = x\n@eval bad(x::Int) = (\$(Expr(:meta, :own, :trusted, :why)); promise(x))\n@eval good(x::Int) = (\$(Expr(:meta, :own, :trusted, :why)); x)")
    for (name, text) in (:bad => "A12", :good => nothing)
        mi = instance(m, name, Int)
        w, key = audit(mi), BC.FnKey(mi)
        invokelatest(BC.account_claim!, w, key, 1, BC.Ticket(1, 1, BC.T_TRUSTED, 0, key), mi.def, key)
        @test text === nothing ? isempty(w.found) : length(w.found) == 1 && says_(w, "A12 program: below a trusted method: ")
    end
    # with more cases than inference looks at, it uses what lookup says about all of them, and that is wrong here
    m = make("h(x::Union{Nothing,S}, y::Vector{S}, z::Int8) where S = 1\nh(x, y, z) = 3")
    h = get(m, :h)
    for (Z, sure) in ((Int8, true), (Union{Int8,Int16}, false))
        ts = Any[Union{Int8,Vector{Int}}, Union{Vector{Vector{Int}},Vector{Int8}}, Z]
        fn = small_fn(Any[E(QuoteNode(h), A(1), A(2), A(3))], Any[Any]; argtypes=Any[Nothing, ts...])
        w = audit(instance(m, :h, Int8, Vector{Int8}, Int8))
        stmt = fn.ir.stmts.stmt[1]
        cases = invokelatest(BC.account_cases, invokelatest(BC.account_types, invokelatest(BC.account_operands, fn.ir, stmt)))
        tickets = BC.Ticket[BC.Ticket(1, n, BC.T_BODY, 0, BC.FnKey(instance(Tuple{c...}))) for (n, c) in enumerate(cases)]
        invokelatest(BC.account_call!, w, fn, fn.ir, 1, stmt, tickets)
        @test length(cases) == (sure ? 4 : 8) && says_(w, "not sure what can be called") == !sure && !says_(w, "further method")
        # the gate says so itself
        r = invokelatest(BC.authorize_call!, kernel(), fn, 1, stmt)
        @test sure ? r isa Vector{BC.Ticket} && length(r) == 4 : r isa BC.Refusal && r.phrase === :cases
    end
    # the types of a method that lookup found
    m = make("h(x::Int) = 1")
    match(sig, spec, covers) = BC.account_right(sig, C.MethodMatch(spec, Core.svec(), only(methods(get(m, :h))), covers))
    H = typeof(get(m, :h))
    small, large, other = Tuple{H,Int}, Tuple{H,Union{Int,Char}}, Tuple{H,Char}
    @test match(small, small, true) && match(large, small, false) && !match(large, Union{}, true) && !match(large, Union{}, false)
    # the same question for a call in the method of a row
    for (T, right) in (("Tuple{Any, Union{Int8, Pair{Int,T}},Any} where T", false), ("Tuple{Int,Int8,Vector{Int}}", true))
        m = make("h(x::Tuple{S,Any,Vector{S}}) where S = 1\nconst X = $T")
        mi = instance(m, :h, Tuple{Int,Int8,Vector{Int}})
        row = invokelatest(BC.mkrow, 1, mi.def, Tuple{typeof(get(m, :h)),Any}, BC.L_READ, (:borrow,), :static)
        ir = small_fn(Any[E(QuoteNode(get(m, :h)), A(1))], Any[Any]; argtypes=Any[Nothing, get(m, :X)]).ir
        what = invokelatest(BC.account_row_call!, audit(mi), row, mi.def, ir, ir.stmts.stmt[1], IdDict{Tuple{Int,BC.FnKey},Nothing}(), Tuple{BC.Row,BC.FnKey}[], BC.FnKey(mi))
        @test right ? what == "" : occursin("not sure what can be called", what)
    end
    # which code calls which, for the search for recursions
    m = make("a(x) = b(x)\nb(x) = x")
    mi = instance(m, :a, Int)
    for trusted in (false, true)
        K, w = kernel(), audit(mi)
        invokelatest(BC.walk_code, K, mi, trusted); invokelatest(BC.account_reach, w, mi, trusted)
        trusted && @test w.calls == [(BC.FnKey(mi), BC.FnKey(instance(m, :b, Int)))] && K.calls == [(mi, instance(m, :b, Int))]
    end
    # builtin functions that run no code, in each of the lists
    @test all(invokelatest(BC.account_runs_nothing, f) for f in (isa, Core.memorynew, Core.swapfield!, Core.memoryrefunset!)) && !any(invokelatest(BC.account_runs_nothing, f) for f in (Core._apply_iterate, Core.modifyfield!, Core.invoke))
end

@testset "one code for `Union{}` and other types" begin
    m = make("h(x) = 1\nk(x::Type{T}) where T = 1\nv(xs...) = 1")
    larger(name, ts...) = (mi = instance(m, name, ts...); t = C.MethodInstance[]; (invokelatest(BC.add_widened!, t, mi), length(t), invokelatest(BC.account_larger, mi)))
    none = Core.TypeofBottom
    @test larger(:h, Int) == (nothing, 0, nothing) && larger(:h, none)[1] isa String && larger(:h, none)[3] isa String
    r = larger(:v, ntuple(i -> i == 15 ? none : Int, 15)...)
    @test r[1] isa String && r[3] isa String
    r = larger(:v, ntuple(Returns(Int), 15)...)
    @test r[1] === nothing && r[2] == 1 && r[3] isa C.MethodInstance
    # also if it is the method where the walk starts
    @test all(t -> says(walks(instance(m, :h, none), t), "an argument is `Union{}`", "one code for `Union{}` and other types"), (true, false))
end

@testset "a type parameter" begin
    deep = foldl((t, _) -> Vector{t}, 1:25; init=Int)
    shallow = foldl((t, _) -> Vector{t}, 1:5; init=Int)
    ps = Any[(Type{T} where T<:shallow, true), (Type{T} where T<:(Vector{S} where S>:Type{Int}), false), (Type{T} where T<:(Vector{S} where S>:Int), true), (Type{T} where T<:Tuple{Vararg}, true), (Type{T} where T<:(Tuple{Vararg{Any,N}} where N), true)]
    # `Union` sorts its types, so both sides are tried
    for X in (Int, String, Vector{Int}, Dict{Int,Int}, AbstractArray, Float64, Nothing), Y in (DataType, Type{Int}, Union, UnionAll, Vector{Type{Int}}, Tuple{Type{Int}})
        X <: AbstractArray && Y <: AbstractArray || push!(ps, (Type{T} where T<:Union{X,Y}, false))
    end
    sides = [((u = t.var.ub; u isa Union) ? BC.has_type_of_type(u.a) : missing) for (t, _) in ps]
    @test any(x -> x === true, sides) && any(x -> x === false, sides)
    for (t, want) in ps
        @test (t, BC.is_any_type(t), BC.account_parameter_type(t)) == (t, want, want)
    end
    @test !BC.is_any_type(Type{T} where T<:deep) && !BC.account_parameter_type(Type{T} where T<:Tuple{ntuple(Returns(Int), 1100)...})
    @test !BC.has_type_of_type(Vararg) && !BC.has_type_of_type(Vararg{Int}) && BC.has_type_of_type(Vararg{Type{Int}})
end

# A method that reaches itself with other types, directly or through another method. `V{T}` is small, and what stands in it grows or not
@testset "recursion" begin
    P2 = "struct V{T}; n::Int; end\nconst L2 = Vector{Vector{Int}}\nconst L6 = Vector{Vector{Vector{Vector{Vector{Vector{Int}}}}}}\n"
    # calls by hand: (from, to)
    function grows(m, calls)
        mi = calls[1][1]
        K, w = kernel(), audit(mi)
        K.ledger = BC.Ledger(now(), BC.FnKey(mi), core_table())
        for (a, b) in calls
            push!(K.calls, (a, b)); push!(w.calls, (BC.FnKey(a), BC.FnKey(b)))
        end
        invokelatest(BC.account_recursion!, w)
        return invokelatest(BC.growing_recursion, K) !== nothing, !isempty(w.found)
    end
    m = make(P2 * "h(v::V{T}) where T = 1\nk(v::V) = 1")
    V = get(m, :V)
    L(n) = foldl((t, _) -> Vector{t}, 1:n; init=Int)
    h(n) = instance(m, :h, V{L(n)}); k(n) = instance(m, :k, V{L(n)})
    yes, no = (true, true), (false, false)
    @test grows(m, [(h(0), h(1)), (h(1), h(2))]) == yes
    @test grows(m, [(h(2), h(1)), (h(1), h(0))]) == no && grows(m, [(h(6), h(5)), (h(5), h(4))]) == no
    # through another one, they are compared with the signature
    @test grows(m, [(h(6), k(6)), (k(6), h(5))]) == yes
    @test grows(m, [(h(6), k(6)), (k(6), h(6)), (h(0), k(0))]) == no
    i(T) = instance(m, :h, V{T})
    @test grows(m, [(i(Int), k(0)), (k(0), i(Char))]) == no
    # further away, and in a circle
    @test grows(m, [(h(0), k(0)), (k(0), k(1)), (k(1), k(0)), (k(1), h(2))]) == yes
    @test grows(m, [(k(0), k(0)), (k(0), h(0)), (h(0), k(0)), (h(1), k(1))]) == no
    # the gate also takes the calls of the ledger, of each kind
    for kind in (BC.T_BODY, BC.T_ROW, BC.T_TRUSTED)
        K = kernel()
        K.ledger = BC.Ledger(now(), BC.FnKey(h(0)), core_table())
        body = BC.KFn(BC.FnKey(h(0)), 1, nothing)
        push!(body.tickets, BC.Ticket(1, BC.T_FORM), BC.Ticket(2, 1, kind, 1, BC.FnKey(h(1))))
        push!(K.ledger.order, body)
        @test invokelatest(BC.growing_recursion, K) === only(methods(get(m, :h)))
    end
end

end # testset
end # module

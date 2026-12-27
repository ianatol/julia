# What is read has to be what runs: types as values, the native code for more types than those of the call, and what audited code relies on when a program is checked.
#
#     julia test/borrowck/core/types.jl
#
# Each program that must be accepted stands next to one that must not, for the same reason. `BAD` is never accepted, so a program with it is accepted only
# if the checker thinks that it is not reached.

using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    include("corpus/rows1.jl")
    include("corpus/corpus.jl")
    load_core()
end
const BC = BorrowCoreTest.CORE[]

const HEAD = "@noinline BAD() = unsafe_load(Ptr{Int}(8))\n"
# Every short definition in the source gets `@borrowck`
annotated(src) = replace(src, r"^(?=(@noinline )?[a-zA-Z]\w*\()"m => "@borrowck ")
load(call, src, id="types") = load_case(Case(id, :may, 1, call, Symbol[], "", annotated(HEAD * src)))
status(call, src) = run_check(load(call, src), core_table()).status
phrases_of(call, src) = BorrowCoreTest.phrases(run_check(load(call, src), core_table(); upto=:gate))
# The audit alone, for a ledger that the gate has made from the wrong parts would be hard to get. So its functions are asked directly
walk_of(mi) = BC.AccountWalk(Base.get_world_counter(), BC.Ledger(Base.get_world_counter(), BC.FnKey(mi), core_table()))

@testset "types" begin

@testset "types as values" begin
    # (what, call, right, wrong). What is wrong would run into BAD, or would do so if inference were right
    for (what, call, right, wrong) in Any[
        ("static parameter of a constant type", "f, ()",
         "g(x::T) where T = T === DataType ? 7 : BAD()\nf() = g(Int)", "g(x::T) where T = T === DataType ? BAD() : 7\nf() = g(Int)"),
        ("subtype of a static parameter", "f, ()",
         "g(x::T) where T = T === Core.TypeEgal{Int} ? BAD() : 7\nf() = g(Int)", "g(x::T) where T = T <: Type{Int} ? 7 : BAD()\nf() = g(Int)"),
        ("a `UnionAll` as argument", "f, ()",
         "g(x::T) where T = T === UnionAll ? 7 : BAD()\nf() = g(Vector)", "g(x::T) where T = T === UnionAll ? BAD() : 7\nf() = g(Vector)"),
        ("a `Union` as argument", "f, ()",
         "g(x::T) where T = T === Union ? 7 : BAD()\nf() = g(Union{Int,Char})", "g(x::T) where T = T === Union ? BAD() : 7\nf() = g(Union{Int,Char})"),
        ("`Union{}` as argument", "f, ()",
         "g(::Type{T}) where T = T === Union{} ? 7 : BAD()\nf() = g(Union{})", "g(::Type{T}) where T = T === Union{} ? BAD() : 7\nf() = g(Union{})"),
        ("a type as the entry point", "f, (Type{Int},)",
         "f(x::T) where T = T === DataType ? 7 : BAD()", "f(x::T) where T = T === DataType ? BAD() : 7"),
        ("`@isdefined(T)`", "f, ()",
         "g(x::Type{T}) where T = @isdefined(T) ? 7 : BAD()\nf() = g(Int)", "g(x::Type{T}) where T = @isdefined(T) ? BAD() : 7\nf() = g(Int)"),
        ("a tuple with a type", "f, ()",
         "g(x::Tuple{T,Int}) where T = T === DataType ? 7 : BAD()\nf() = g((Int, 1))", "g(x::Tuple{T,Int}) where T = T === DataType ? BAD() : 7\nf() = g((Int, 1))"),
        ("a named tuple with a type", "f, (Int,)",
         "g(x::Tuple{T}) where T = T === DataType ? 7 : BAD()\nf(n::Int) = (t = (a=Int,); n)", "g(x::T) where T = fieldtype(T, 1) === DataType ? BAD() : 7\nf(n::Int) = g((a=Int,))"),
        ("varargs", "f, ()",
         "g(x::T...) where T = T === DataType ? 7 : BAD()\nf() = g(Int, Char)", "g(x::T...) where T = T === DataType ? BAD() : 7\nf() = g(Int, Char)"),
        ("a splatted tuple", "f, ()",
         "g(x::T, y) where T = T === DataType ? 7 : BAD()\nf() = (t = (Int, 1); g(t...))", "g(x::T, y) where T = T === DataType ? BAD() : 7\nf() = (t = (Int, 1); g(t...))"),
        ("two signatures", "f, ()",
         "g(x::DataType) = BAD()\ng(x::Type{Int}) = 7\nf() = g(Int)", "g(x::DataType) = 7\ng(x::Type{Int}) = BAD()\nf() = g(Int)"),
        ("equal types that are not identical", "f, ()",
         "const U = Tuple{S} where S<:Integer\ng(x::Type{T}) where T = T === U ? 7 : BAD()\nf() = g(U)",
         "const U = Tuple{S} where S<:Integer\ng(x::Type{T}) where T = T === Tuple{Integer} ? 7 : BAD()\nf() = g(U)"),
        # types of which it is not known which one they are
        ("a field", "f, (S,)",
         "struct S; t::Type{Int}; end\ng(x::T) where T = T === DataType ? BAD() : 7\nf(s::S) = 7", "struct S; t::Type{Int}; end\ng(x::T) where T = T === DataType ? BAD() : 7\nf(s::S) = g(s.t)"),
        ("a field that is compared", "f, (S,)", "struct S; t::DataType; end\nf(s::S) = s.t === Int ? 1 : 2", "struct S; t::Type{Int}; end\nf(s::S) = s.t === Int ? 1 : 2"),
        ("a field that is stored", "f, (S,)", "struct S; t::Int; end\nstruct R; t::Int; end\nf(s::S) = (R(s.t); 1)", "struct S; t::Type{Int}; end\nstruct R; t::Type{Int}; end\nf(s::S) = (Base.@noinline; r = R(s.t); 1)"),
        ("a field in a tuple", "f, (S,)", "struct S; t::Int; end\ng(x) = 7\nf(s::S) = g((s.t, 1))", "struct S; t::Type{Int}; end\ng(x) = 7\nf(s::S) = g((s.t, 1))"),
        ("a field of a type parameter", "f, (P{Type{Int}},)", "struct P{T}; x::T; end\nf(s::P{T}) where T = T === Type{Int} ? 7 : BAD()", "struct P{T}; x::T; end\ng(x) = 7\nf(s::P{T}) where T = g(s.x)"),
        ("a phi", "f, (Bool, S)", "struct S; t::Type{Int}; end\ng(x) = 7\nf(b::Bool, s::S) = g(b ? Int : Char)", "struct S; t::Type{Int}; end\ng(x) = 7\nf(b::Bool, s::S) = g(b ? s.t : Char)"),
        ("a result", "f, (S,)", "struct S; t::Type{Int}; end\nk(s::S) = 1\ng(x) = 7\nf(s::S) = g(k(s))", "struct S; t::Type{Int}; end\nk(s::S) = s.t\ng(x) = 7\nf(s::S) = g(k(s))"),
        ("a captured variable", "f, (S,)", "struct S; t::Int; end\nf(s::S) = (t = s.t; h = () -> t; h())", "struct S; t::Type{Int}; end\nf(s::S) = (t = s.t; h = () -> t; h() === Int ? 1 : 2)"),
        ("an argument that is any type", "f, (Int,)", "g(x) = 7\nf(x) = g(typeof(x === 1 ? 1 : 'c'))", "g(x) = 7\nk(@nospecialize(x::Integer)) = g(typeof(x))\nf(x) = k(x)"),
        ("`new` of a type that is not known", "f, (S,)", "struct U; x::Int; end\nstruct S; t::Type{U}; end\nf(s::S) = (U(1); 1)", "struct U; x::Int; end\nstruct S; t::Type{U}; end\nf(s::S) = (s.t(1); 1)"),
    ]
        @test (what, status(call, right)) == (what, :accepted)
        @test (what, status(call, wrong)) == (what, :refused)
    end
    # The operand alone: both parts have their own test for a type that is not known
    vague = Any[Type{Int}, Type{<:Real}, Union{Int,Type{Int}}, Tuple{Type{Int}}, Tuple{Int,Vararg{Type{<:Real}}}, Tuple{Tuple{Type{Int}}}, Tuple{T} where T<:Type{<:Real}, Type{Vector{T}} where T]
    clear = Any[Int, DataType, UnionAll, Core.TypeEgal{Int}, Core.TypeofBottom, Union{}, Tuple{DataType}, Vector{Type{Int}}, Pair{Type{Int},Int}, Any, Tuple, C.Const(Int), C.Const((Int, 1)),
                C.PartialStruct(C.fallback_lattice, Tuple{DataType,Int}, Any[C.Const(Int), Int])]
    push!(vague, C.PartialStruct(C.fallback_lattice, Tuple{Any,Int}, Any[Type{Int}, Int]))
    for wide in (false, true)
        @test Any[t for t in vague if !BC.is_vague_type(t, wide) || !BC.account_unsure(t, wide)] == []
        @test Any[t for t in clear if BC.is_vague_type(t, wide) || BC.account_unsure(t, wide)] == []
        for t in (Type, Union{Type,Int}, Tuple{Type,Int})
            @test BC.is_vague_type(t, wide) == BC.account_unsure(t, wide) == !wide
        end
    end
    # an entry point that has the type as the user writes it has no single way to run
    g = invokelatest(getglobal, Core.eval(Module(), :(f(x::T) where T = 1; @__MODULE__)), :f)
    m = only(invokelatest(methods, g))
    @test BorrowCoreTest.phrases(run_check(C.specialize_method(m, Tuple{typeof(g),Type{Int}}, Core.svec(Type{Int})), core_table())) == [:not_concrete]
end

@testset "native code for more types" begin
    IS = "@noinline g(x::T) where T = T === DataType ? BAD2() : 2\n@noinline BAD2() = 1\n"
    for (what, call, right, wrong) in Any[
        ("a type goes through a tuple", "f, ()", "h(x) = g(x)\nf() = h(Int)", "h(x) = g(typeof((x, 1)))\nf() = h(Int)"),
        ("`@nospecialize`", "f, ()", "h(x::Integer) = g(typeof(x))\nf() = h(1)", "h(@nospecialize(x::Integer)) = g(typeof(x))\nf() = h(1)"),
        ("a function that is not called", "f, ()", "h(x::Function) = (x(1); g(typeof(x)))\nk(x) = 1\nf() = h(k)", "h(x::Function) = g(typeof(x))\nk(x) = 1\nf() = h(k)"),
        ("many varargs", "f, ()", "h(x::Integer...) = g(typeof(x[1]))\nf() = h(1)", "h(x::Integer...) = g(typeof(x[12]))\nf() = h(1, 2, 3, 0x1, 5, 6, 7, 8, 9, 10, 11, 12)"),
        ("the entry point", "f, (Int,)", "f(x::Integer) = g(typeof(x))", "f(@nospecialize(x::Integer)) = g(typeof(x))"),
        ("a method below", "f, ()", "k(x) = g(x)\nh(x) = k(x)\nf() = h(Int)", "k(x) = g(typeof((x, 1)))\nh(x) = k(x)\nf() = h(Int)"),
        ("`Union{}`", "f, ()", "h(x::Type{T}) where T = 1\nf() = h(Union{})", "h(x) = 1\nf() = h(Union{})"),
    ]
        @test (what, status(call, IS * right)) == (what, :accepted)
        @test (what, phrases_of(call, IS * wrong)) == (what, [:native])
        # the audit finds this without the gate
        for (src, bad) in ((right, false), (wrong, true))
            mi = load(call, IS * src)
            ir = BC.infer_ir(BC.KernelInterpreter(Base.get_world_counter()), BC.FnKey(mi))
            todo, seen, texts = Any[mi], Any[], String[]
            while !isempty(todo)
                x = pop!(todo)
                x in seen && continue
                push!(seen, x)
                push!(texts, invokelatest(BC.account_native, walk_of(x), x))
                ir = BC.infer_ir(BC.KernelInterpreter(Base.get_world_counter()), BC.FnKey(x))
                for i in 1:length(ir.stmts)
                    s = ir.stmts[i][:stmt]
                    Meta.isexpr(s, :call) || continue
                    ts = Any[C.widenconst(C.argextype(a, ir)) for a in s.args]
                    ts[1] <: Core.Builtin || !all(Base.isdispatchelem, ts) || push!(todo, C.specialize_method(C._findsup(Tuple{ts...}, nothing, Base.get_world_counter())[1]))
                end
            end
            @test (what, any(!isempty, texts)) == (what, bad)
        end
    end
    # types that grow in a recursion are replaced by larger ones
    grow(first) = "h(x::Type{T}, y) where T = h(Vector{T}, 1)\nh(x::Type{Vector{Vector{Vector{Vector{Int}}}}}, y) = 1\nf() = h($first, 1)"
    shrink = "h(x::Type{Vector{T}}, y) where T = h(T, 1)\nh(x::Type{Int}, y) = 1\nf() = h(Vector{Vector{Int}}, 1)"
    @test status("f, ()", shrink) === :accepted
    @test phrases_of("f, ()", grow("Int")) == [:native]
    @test status("f, ()", grow("Vector{Vector{Vector{Vector{Int}}}}")) === :accepted
    BCL = run_check(load("f, ()", grow("Int")), core_table(); upto=:gate).ledger
    w = BC.AccountWalk(Base.get_world_counter(), BCL)
    for fn in BCL.order, t in fn.tickets
        t.kind === BC.T_BODY && push!(w.calls, (fn.key, t.callee))
    end
    invokelatest(BC.account_recursion!, w)
    @test length(w.found) == 1 && occursin("A12", w.found[1].text)
end

# Methods and globals in Base, which records can be about
define(code) = Base.include_string(Base, code, "bcktypes.jl")
fn(name) = invokelatest(getglobal, Base, name)
one(name) = only(invokelatest(methods, fn(name)))
# mutants.jl runs this file again and again: nothing is left of the last time, also if it ended with a failure
delete_methods(which_) = for m in invokelatest(collect, which_); Base.delete_method(m); end
delete_functions(names...) = for n in names; invokelatest(isdefined, Base, n) && delete_methods(methods(fn(n))); end
function both(row, table, ts)
    mi = C.specialize_method(C._findsup(exact_call(ts), nothing, Base.get_world_counter())[1])
    return invokelatest() do
        K = BC.Kernel(Base.get_world_counter(), table)
        L = K.ledger = BC.Ledger(Base.get_world_counter(), BC.FnKey(mi), table)
        (BC.closed(K, row, mi), BC.account_row(BC.AccountWalk(Base.get_world_counter(), L), row, mi), L)
    end
end
closes(x) = x[1] === nothing && x[2] == ""
refuses(x, code="A4") = x[1] isa String && startswith(x[2], code)
known!(names...) = for n in names, m in invokelatest(methods, fn(n)); m in BC.ACCOUNT_METHODS || push!(BC.ACCOUNT_METHODS, m); end

@testset "globals of audited code" begin
    Base.delete_binding(Base, :_bckt_later)
    define("const _bckt_limit = 10\nconst _bckt_name = +\nglobal _bckt_later\n_bckt_below(x) = _bckt_name(x, 1)\n_bckt_a(x) = x === 0 ? _bckt_later : (_bckt_below(x); _bckt_limit)\n_bckt_b(x) = Base._bckt_limit")
    known!(:_bckt_a, :_bckt_b, :_bckt_below)
    plus = which(+, (Int, Int))
    make(name, below...) = BC.mkrow(1, one(name), Tuple{typeof(fn(name)),Any}, BC.L_READ, (:borrow,), :static; below=Method[below...])
    alone(r) = BC.RowTable(BC.Row[r], BC.Maker[], BC.Need[])
    a, b = make(:_bckt_a, one(:_bckt_below), plus), make(:_bckt_b, which(getproperty, (Module, Symbol)))
    ask(r) = both(r, alone(r), Tuple{typeof(r.types.parameters[1].instance),Int})
    names(r) = Dict(g.ref.name => g.known for g in r.globals)
    @test names(a)[:_bckt_limit] && names(a)[:_bckt_name] && !names(a)[:_bckt_later] && names(b)[:_bckt_limit]
    @test closes(ask(a)) && closes(ask(b))
    # what it relies on is evidence
    @test any(e -> e isa BC.BindingUse && e.ref.name === :_bckt_limit && e.value === 10, ask(a)[3].evidence)
    # a constant, in the method and below; written as `Base.x`; and a name that had no value
    for (new, old, rows) in (("const _bckt_limit = 11", "const _bckt_limit = 10", (a, b)), ("const _bckt_name = -", "const _bckt_name = +", (a,)), ("const _bckt_limit = 10.0", "const _bckt_limit = 10", (a, b)))
        define(new)
        @test all(r -> refuses(ask(r), "A3"), rows)
        define(old)
        @test all(r -> closes(ask(r)), rows)
    end
    # the audit does not rely on the list of the row
    short = BC.Row((f === :globals ? filter(g -> g.ref.name !== :_bckt_limit, a.globals) : getfield(a, f) for f in fieldnames(BC.Row))...)
    r = ask(short)
    @test r[1] === nothing && startswith(r[2], "A3")
    define("const _bckt_later = 1")
    @test refuses(ask(a), "A3") && closes(ask(b))
end

@testset "calls that are not resolved" begin
    kinds(n) = "struct _BcktK{N}; end\n" * join(("_bckt_h$n(x::_BcktK{$i}) = $i" for i in 1:n), "\n") * "\n_bckt_o$n(x) = _bckt_h$n(x === 1 ? _BcktK{1}() : x === 2 ? _BcktK{2}() : x === 3 ? _BcktK{3}() : x === 4 ? _BcktK{4}() : _BcktK{5}())"
    for n in (5, 40)
        delete_functions(Symbol(:_bckt_h, n))
        define(kinds(n))
        known!(Symbol(:_bckt_h, n), Symbol(:_bckt_o, n))
        f = Symbol(:_bckt_o, n)
        hs = collect(Method, invokelatest(methods, fn(Symbol(:_bckt_h, n))))
        new = collect(Method, invokelatest(methods, fn(:_BcktK){1}))
        known!(:_BcktK)
        row(below) = BC.mkrow(1, one(f), Tuple{typeof(fn(f)),Any}, BC.L_READ, (:borrow,), :static; below)
        foreach(m -> m in BC.ACCOUNT_METHODS || push!(BC.ACCOUNT_METHODS, m), new)
        ask(r) = both(r, BC.RowTable(BC.Row[r], BC.Maker[], BC.Need[]), Tuple{typeof(fn(f)),Int})
        full = ask(row([hs; new]))
        if n == 5
            @test closes(full)
            # each method that was found is evidence
            sigs = Any[e.method for e in full[3].evidence if e isa BC.Lookup]
            @test all(m -> m in sigs, hs)
            @test refuses(ask(row([hs[2:end]; new])))
            # and a method that comes later is noticed
            define("_bckt_h5(x::_BcktK) = 0")
            @test refuses(ask(row([hs; new])))
        else
            @test refuses(full)         # too many methods to look at
        end
    end
end

@testset "calls of audited code with types that are not known" begin
    delete_functions(:_bckt_none)
    define("struct _BcktI; t::Int; end\nstruct _BcktT; t::Type{Int}; end\n_bckt_w(x) = 1\n_bckt_v(x) = _bckt_w(getfield(x, :t))\n_bckt_none(x::String) = 1\n_bckt_u(x) = (x === 1 || _bckt_none(x); 1)")
    known!(:_bckt_w, :_bckt_v, :_bckt_u)
    alone(name, below...) = (r = BC.mkrow(1, one(name), Tuple{typeof(fn(name)),Any}, BC.L_READ, (:borrow,), :static; below=Method[below...]); (r, BC.RowTable(BC.Row[r], BC.Maker[], BC.Need[])))
    v, u = alone(:_bckt_v, one(:_bckt_w)), alone(:_bckt_u)
    @test closes(both(v..., Tuple{typeof(fn(:_bckt_v)),fn(:_BcktI)}))
    @test refuses(both(v..., Tuple{typeof(fn(:_bckt_v)),fn(:_BcktT)}))
    # no method is there for a call. That is evidence too, as one may come
    r = both(u..., Tuple{typeof(fn(:_bckt_u)),Int})
    @test closes(r) && any(e -> e isa BC.Lookup && e.method === nothing && e.sig.parameters[1] === typeof(fn(:_bckt_none)), r[3].evidence)
    define("_bckt_none(x::Int) = 1")
    @test refuses(both(u..., Tuple{typeof(fn(:_bckt_u)),Int}))
end

# With methods of `getproperty`, nearly everything has to be compiled again. This is too slow for mutants.jl
haskey(ENV, "KERNEL_MUTANTS") || @testset "`reinterpret(UInt, n)`" begin
    RE, MAT = "f(n::Int) = reinterpret(UInt, n)", "f(n::Int) = (m = Matrix{Int}(undef, n, 2); m[1, 2] = 3; m[1, 2])"
    both_are(x) = (status("f, (Int,)", RE), status("f, (Int,)", MAT)) == (x, x)
    @test both_are(:accepted)
    mine(i) = (T = Symbol("BcktMine", i); Main.eval(:(struct $T end)); Main.eval(:(Base.getproperty(::Type{$T}, s::Symbol) = getfield($T, s))))
    called() = Main.eval(:(Base.getproperty(::Type{UInt64}, s::Symbol) = getfield(UInt64, s)))
    # a method that has nothing to do with it
    mine(1)
    @test both_are(:accepted)
    # one that is called there
    called()
    @test both_are(:refused)
    Base.delete_method(which(getproperty, (Type{UInt64}, Symbol)))
    @test both_are(:accepted)
    # so many that inference gives up where the type is not known, and with one that is called there. (Without it this is refused too, as the native code for
    # `isprimitivetype(::Type)` is not known then.)
    foreach(mine, 2:40)
    called()
    @test both_are(:refused)
end

@testset "a closure over a type" begin
    # the record of `_typeof_captured_variable`, for both parts
    @test status("f, (Int,)", "f(n::Int) = (T = Float64; h = x -> T === Float64 ? x : 0; h(n))") === :accepted
    r = only(r for r in core_table().rows if r.id == 14)
    for T in (Type{Float64}, Type{Vector}, Int, Vector{Int})
        @test closes(both(r, core_table(), Tuple{typeof(Core._typeof_captured_variable),T}))
    end
    @test refuses(both(BC.mkrow(14, r.method, r.types, BC.L_READ, (:borrow,), :static), core_table(), Tuple{typeof(Core._typeof_captured_variable),Type{Float64}}))
end

@testset "bits of new elements" begin
    @test BC.any_bits(Int) && BC.any_bits(String) && !BC.any_bits(Bool) && !BC.any_bits(1) && !BC.any_bits(:x) && !BC.any_bits(TypeVar(:T)) && !BC.any_bits(Union{})
end

# What was found late, and must stay fixed
@testset "found late" begin
    @testset "nothing of the user is evaluated" begin
        # In the second `g`, only the constant makes the other branch go away, and with it what forbids to evaluate the call. Inference then asks again
        for body in ("(COUNT[] += 1; true)", "(COUNT[] += 1; x > 5)", "throw(1)"), other in ("2", "(COUNT[] += 100; 2)")
            src = "const COUNT = Ref(0)\nBase.@assume_effects :foldable crash(x::Int) = $body\ng(x::Int) = x === 1 ? (crash(x) ? 1 : 2) : $other\nf() = g(1)"
            mi = load("f, ()", src)
            mod = mi.def.module
            for part in (() -> BC.check(Base.get_world_counter(), mi, core_table()), () -> BC.infer_ir(BC.KernelInterpreter(Base.get_world_counter()), BC.FnKey(mi)))
                invokelatest(part)
                @test invokelatest(getglobal, mod, :COUNT)[] == 0
            end
            @test run_check(mi, core_table()).status === :refused
        end
        for name in ("KernelInterpreter", "CompiledInterpreter"), f in (C._concrete_eval_eligible, C.abstract_call_method_with_const_args)
            @test any(m -> occursin(name, string(m.sig)), methods(f))
        end
    end
    @testset "a promise below a trusted method" begin
        src(promise) = "$(promise)k(x::Int) = x\n@noinline h(x::Int) = k(x)\n@own trusted=\"test\" g(x::Int) = h(x)\nf(x::Int) = g(x)"
        @test status("f, (Int,)", src("")) === :accepted
        @test phrases_of("f, (Int,)", src("Base.@assume_effects :effect_free ")) == [:not_readable]
    end
    @testset "bits that no constructor makes" begin
        raw(T, xs...) = Core.eval(Main, Expr(:new, T, map(QuoteNode, xs)...))
        for x in Any[reinterpret(StepRange{Int,Int}, (1, 2, 100)), reinterpret(StepRange{Int,Int}, (1, 0, 1)), reinterpret(UnitRange{Int}, (5, -7)), raw(Base.OneTo{Int}, -5), raw(SubString{String}, "abc", 5, 100),
                     raw(CartesianIndices{1,Tuple{Base.OneTo{Int}}}, (raw(Base.OneTo{Int}, -5),))]
            @test !BC.literal_ok(x) && !BC.literal_ok((1, x))
        end
        @test BC.literal_ok(1:2:99) && BC.literal_ok(1:3)
        @test status("f, (Int,)", "const R = 1:2:99\nf(x::Int) = R.stop") === :accepted
        @test status("f, (Int,)", "const R = reinterpret(StepRange{Int,Int}, (1, 2, 100))\nf(x::Int) = R.stop") === :refused
    end
    @testset "division by a constant with all bits set" begin
        div_(d, T) = BC.intrinsic_ok(Core.Intrinsics.sdiv_int, BC.Operand[BC.Operand(nothing, 0, t) for t in (C.Const(Core.Intrinsics.sdiv_int), T, C.Const(d))])
        @test div_(0x02, UInt8) && !div_(0xff, UInt8) && !div_(0x00, UInt8) && div_(2, Int) && !div_(-1, Int) && !div_(typemax(UInt), UInt)
        @test status("f, (Int,)", "f(x::Int) = Core.Intrinsics.sdiv_int(x, 2)") === :accepted
        @test status("f, (Int,)", "f(x::Int) = Core.Intrinsics.sdiv_int(x, -1)") === :refused
    end
    @testset "a reference in an `@atomic` field" begin
        for (at, want) in (("", :accepted), ("@atomic ", :refused))
            @test status("f, (S,)", "mutable struct S; $(at)s::String; end\nf(a::S) = (a.s; 1)") === want
        end
    end
    @testset "the checker runs in an old world" begin
        # a constant that has another value now. The old world still has the old one
        mi = load("f, (Int,)", "const LATE = 3\nf(x::Int) = x + LATE")
        world = Base.get_world_counter()
        Core.eval(mi.def.module, :(const LATE = 5))
        L = Base.invoke_in_world(world, BC.check, Base.get_world_counter(), mi, core_table())
        @test !BC.refused(L) && Any[e.value for e in L.evidence if e isa BC.BindingUse && e.ref.name === :LATE] == [5]
        # as it will when it is a part of the image: the bindings of the user are newer than the code of the checker
        world = Base.get_world_counter()
        for (src, want) in (("const LATE = 3\nf(x::Int) = x + LATE", true), ("LATE = 3\nf(x::Int) = x + LATE", false), ("module A; const LATE = 3; end\nf(x::Int) = x + A.LATE", true),
                            ("const LATE = [1]\nf(x::Int) = (LATE; x)", nothing))
            mi = load("f, (Int,)", src)
            now = Base.get_world_counter()
            @test now > world
            table = core_table()
            L = Base.invoke_in_world(world, BC.check, now, mi, table)
            want === nothing || @test !BC.refused(L) == want
            if want === true
                Base.invoke_in_world(world, BC.lower_all!, L); Base.invoke_in_world(world, BC.solve!, L); Base.invoke_in_world(world, BC.policy!, L)
                @test isempty(Base.invoke_in_world(world, BC.verify, L)) && isempty(Base.invoke_in_world(world, BC.account, now, mi, L))
            end
        end
    end
end

end # types

# Where inference is not to be believed: the functions of interface.jl that look for this, by their parts:
#
#     julia test/borrowck/core/inference_parts.jl
#
# types.jl and attacks.jl have whole programs. Here is what none of them has, as mutants.jl had found a change that nothing noticed.
using Test
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
isassigned(BorrowCoreTest.CORE) || load_core()

module InferenceParts
using Test
using ..BorrowCoreTest: BorrowCoreTest, C
const BC = BorrowCoreTest.CORE[]
function make(source::String)
    m = Module(:Inferred)
    Base.include_string(m, source)
    return m
end
get(m, name) = invokelatest(getglobal, m, name)
instance(@nospecialize(tt)) = C.specialize_method(C._findsup(tt, nothing, Base.get_world_counter())[1])
instance(m::Module, name::Symbol, ts...) = instance(Tuple{Core.Typeof(get(m, name)),ts...})
interpreter() = invokelatest(BC.KernelInterpreter, Base.get_world_counter())
E(f, xs...) = Expr(:call, GlobalRef(Main, f), xs...)
# the code (or `nothing`), and the interpreter that made it
function infer(m::Module, name::Symbol, ts...; consts=())
    K = interpreter()
    return invokelatest(BC.infer_ir, K, BC.FnKey(instance(m, name, ts...), consts)), K
end

@testset "where inference is not to be believed" begin

@testset "which tests give a value a smaller type" begin
    m = make("""
        struct Q; x::Integer; y; end
        struct R{T}; x::T; end
        struct Q2; x::Int; y; end
        abstract type Ab; end
        isa_(x) = x isa Signed
        twice(x) = (x isa Signed, x isa Signed)
        two(x, y) = (x isa Signed, y isa Signed)
        two_types(x) = (x isa Signed, x isa Unsigned)
        assert(x) = x::Signed
        same(x, y) = x === y
        other(x) = getfield(x, 1)
        then(x, y) = Core.ifelse(x isa Signed, y, 1)
        otherwise(x, y) = Core.ifelse(x isa Signed, 1, y)
        no_ifelse(x, y) = Core.tuple(x isa Signed, y, 1)
        bool(b, x, y) = Core.ifelse(b, x, y)
        three(x, y) = Core.ifelse(x isa Signed, y)
        many(x, y, t) = Core.ifelse(x isa Signed, y, t...)
        splat(x, t) = isa(x, t...)
        @noinline below(x) = x isa Signed ? 1 : 2
        calls(x) = below(x)
        @noinline below(x, s) = s === :a ? (x isa Signed) : x isa Unsigned
        calls2(x) = calls(x)
        @noinline calls_const(x, s) = below(x, s)
        calls_const2(x) = calls_const(x, :a)
        tuple(x, y) = (t = (x, y, 1); t isa Tuple{Signed,Any,Any})
        many_in_tuple(x, t) = (t = Core.tuple(1, x, t...); t isa Tuple{Any,Signed,Vararg{Int}})
        @eval partial(x) = (q = \$(Expr(:new, :Q, :x, 1)); q isa Q2)
        @eval new_(x, y) = \$(Expr(:new, :Q, :x, :y))
        @noinline new_below(x) = (new_(x, x); 1)
        @noinline new_below1(x) = (new_below(x); 1)
        new_below2(x) = (new_below1(x); 1)
        @eval new_less(x) = \$(Expr(:new, :Q, :x))
        @eval new_any(t, x) = \$(Expr(:new, :t, :x))
        """)
    A, Q = get(m, :Ab), get(m, :Q)
    for (name, ts, want) in Any[
        (:isa_, (Integer,), [(Integer, Signed)]), (:isa_, (Int,), []), (:isa_, (Any,), [(Any, Signed)]), (:twice, (Integer,), [(Integer, Signed)]),
        (:two, (Integer, Real), [(Integer, Signed), (Real, Signed)]), (:two_types, (Integer,), [(Integer, Signed), (Integer, Unsigned)]),
        (:assert, (Integer,), [(Integer, Signed)]), (:same, (Integer, Signed), [(Integer, Signed)]), (:same, (Int, Any), []), (:other, (Tuple{Any,Int},), []),
        (:then, (Integer, Real), [(Integer, Signed), (Real, Signed)]), (:otherwise, (Integer, Any), [(Integer, Signed), (Any, Integer)]),
        # no code comes from calls with a wrong number of operands, or an unknown one. But they do not stop inference
        (:bool, (Any, Real, Any), []), (:three, (Integer, Real), [(Integer, Signed)]), (:many, (Integer, Real, Tuple{Vararg{Any}}), [(Integer, Signed)]),
        (:splat, (Integer, Tuple{Vararg{Type}}), []),
        # A method that is called has a list of its own, but not if it is inferred for the constants of this call. What the body itself calls (`calls`) is written down too, which is not needed: inference
        # does not put the first body on the list of those that it works on, so `frame_parent` gives nothing there
        (:calls, (Integer,), [(Integer, Signed)]), (:calls2, (Integer,), []), (:calls_const2, (Integer,), [(Integer, Signed)]),
        # the elements of a tuple, but not the fields of another object
        (:tuple, (Integer, Real), [(Tuple{Integer,Real,Int}, Tuple{Signed,Any,Any}), (Integer, Signed)]),
        (:many_in_tuple, (Integer, Tuple{Vararg{Real}}), [(Tuple{Int,Integer,Vararg{Real}}, Tuple{Any,Signed,Vararg{Int}}), (Integer, Signed)]),
        (:partial, (Integer,), [(Q, get(m, :Q2))]),
        (:no_ifelse, (Integer, Real), [(Integer, Signed)]), (:new_below2, (Real,), []), (:new_, (Real, Real), [(Real, Integer)]), (:new_less, (Real,), [(Real, Integer)]), (:new_any, (Type{<:A}, Real), []), (:new_any, (Union{Type{get(m, :R){Int}},Type{Q}}, Real), []),
    ]
        ir, K = infer(m, name, ts...)
        @test (name, K.narrowed) == (name, want)
        @test (name, ir === nothing, K.why[] != "") == (name, name === :many_in_tuple, name === :many_in_tuple)
    end
end

@testset "statements in a `try`" begin
    m = make("""
        plain(x) = x + 1
        any(x) = Base.inferencebarrier(x)
        try_(x) = try; any(x) + 1; catch; 2; end
        @noinline below(x) = (try; any(x) + 1; catch; Base.donotdelete(x); end; nothing)
        @noinline calls(x) = below(x)
        calls2(x) = calls(x)
        """)
    for name in (:plain, :try_, :calls2)
        ir, K = infer(m, name, Int)
        @test (name, ir !== nothing) == (name, true)
    end
end

@testset "exceptions that inference does not expect" begin
    m = make("""
        struct E1 <: Exception; end
        deep(n::Int) = n <= 0 ? 0 : 1 + deep(n - 1)
        any(x) = Base.inferencebarrier(x)       # so that the exception has the same type for both, `Any`
        # The compiler takes `deep(n)` for something that throws nothing, so it leaves out each handler. (There are calls of `throw`, as otherwise there would be no code that uses the exception.)
        may() = (Base.inferencebarrier(false)::Bool && throw(Base.inferencebarrier(1)); nothing)  # can throw, also for the compiler
        a(n) = try; deep(n); catch; 2; end
        a_right(n) = try; may(); deep(n); catch; 2; end
        a_empty(n) = (try; deep(n); catch; end; n)
        a_finally(n) = (try; try; deep(n); finally; Base.donotdelete(1); end; catch; end; 1)
        # What the variable is after the exception. For the compiler the call that throws nothing can be left out of it, but then it has a wrong idea of `z`: of its type, its value, or if it has one
        a_number(n) = (z = 1; try; may(); z = 2; deep(n); z = 1; may(); catch; return z; end; 0)
        a_number_right(n) = (z = n; try; may(); z = n + 1; deep(n); z = n; may(); catch; return z; end; 0)
        # not assigned in the `try`, or only assigned and not read
        a_number_same(n) = (z = n; try; may(); deep(n); w = n + 1; may(); catch; return z; end; 0)
        # if the compiler leaves out the first handler, the exception comes to the second one
        a_next(n) = (z = n; try; try; z = n + 1; deep(n); z = n; catch; return 5; end; may(); catch; return z; end; 0)
        a_next_type(n) = (z = n; try; try; n isa Int8 ? deep(n) : may(); catch; return 5; end; may(); catch; return z; end; 0)
        a_next_handler(n) = (z = n; try; try; may(); catch; z = n + 1; deep(n); z = n; end; may(); catch; return z; end; 0)
        a_next_right(n) = (z = n; try; try; may(); deep(n); catch; w = 5; return w; end; may(); catch; return z; end; 0)
        # what the compiler finds out when it runs a function
        square(k) = (r = Ref(k); r[] * 1000)
        a_run(n) = square(5) + n
        a_run_right(n) = square(n) + n
        a_run_known(n) = (k -> k * 1000)(5) + n
        a_run_julia(n) = Base.power_by_squaring(2, 31) + n
        struct N; n::Int; end
        Base.:*(a::N, b::N) = (r = Ref(a.n); N(r[] * b.n))
        a_run_added(n) = Base.power_by_squaring(N(5), 2).n + n
        # without effects only for this constant, one that throws, and one in another method, which is inferred for this one
        const COUNT = Ref(0)
        spy(k) = k == 5 ? (r = Ref(k); r[] * 1000) : (COUNT[] = k; 2)
        a_run_prop(n) = spy(5) + n
        a_run_throws(n) = (n > 1 && (k -> k == 5 ? throw(k) : k)(5); n)
        @noinline inner(n) = square(5) + n
        a_run_inner(n) = inner(n)
        # the compiler is right about these calls, but it might not be
        a_number_varies(n) = (z = 1; try; may(); z = 2; may(); deep(n); z = 1; may(); catch; return z; end; 0)
        a_undefined_varies(n) = (local z; try; may(); deep(n); z = 1; may(); z = 2; catch; return z; end; 0)
        a_number_dead(n) = (z = 1; try; may(); z = 2; deep(n); z = 1; may(); catch; return 5; end; 0)
        a_after(n) = (z = 1; try; may(); z = 2; deep(n); z = 1; may(); catch; end; z)
        a_after_right(n) = (z = 1; try; may(); z = 2; deep(n); z = 1; may(); catch; end; z = n; z)
        a_type(n) = (z = 1; try; may(); z = "a"; deep(n); z = 1; may(); catch; return z; end; 0)
        a_symbol(n) = (z = :a; try; may(); z = :b; deep(n); z = :a; may(); catch; return z; end; :a)
        a_pointer(n) = (z = Ptr{Int}(0); try; may(); z = Ptr{Int}(8); deep(n); z = Ptr{Int}(0); may(); catch; return z; end; z)
        a_undefined(n) = (local z; try; deep(n); z = 1; may(); z = 2; catch; return z; end; 0)
        a_undefined_right(n) = (local z; try; may(); deep(n); z = 1; may(); z = 2; catch; return 0; end; z)
        a_isdefined(n) = (local z; try; deep(n); z = 1; may(); z = 2; catch; return @isdefined(z); end; true)
        # a variable that is an operand, and only its type at this place is wrong: `getindex` gives an `Int` in both cases
        struct S; x::Union{Int,Vector{Int}}; end
        a_operand(n, s=S(n)) = (x = s.x; try; x isa Int ? deep(n) : may(); catch; return x[1]; end; 0)
        # the code that is inferred for the constants of a call
        hidden(m, n) = (x = [n]; try; m == 1 ? deep(n) : may(); catch; return n; end; x)
        a_constant(n) = (x = hidden(1, n); x isa Int ? x : x[1])
        a_constant2(n) = a_constant3(1, n)
        a_constant3(m, n) = (x = hidden(m, n); x isa Int ? x : x[1])
        a_constant_right(n) = (x = hidden(2, n); x isa Int ? x : x[1])
        varies(m, n) = (z = m; try; may(); z = n; may(); catch; return z; end; 0)
        a_constant_varies(n) = varies(1, n)
        a_constant_varies_right(n) = varies(n + 1, n)
        # one call is right, another one of the same method is not
        a_constant_second(n) = (x = hidden(2, n); y = hidden(1, n); x isa Int ? x : y isa Int ? y : y[1])
        # other ways to read a variable: as a condition, as a function, and if it may have no value before and after
        a_bool(n) = (z = true; try; may(); z = n > 1; may(); catch; return z ? 1 : 2; end; 0)
        a_function(n) = (z = sin; try; may(); z = cos; deep(n); z = sin; may(); catch; return z(1.0); end; 0.0)
        a_maybe(n) = (local z; n > 1 && (z = n); try; may(); z = n + 1; may(); catch; return z; end; 0)
        a_maybe_right(n) = (local z; n > 1 && (z = n); try; may(); catch; return z; end; 0)
        # a `try` that is never reached, and a variable of a loop in it
        a_never(n) = (n isa String && try; may(); catch; return 5; end; n)
        a_local(n) = (try; for i in 1:n; local z; z = i; may(); z = 2; end; catch; return 5; end; n)
        makes_new() = TypeVar(:T)
        # the result of a test of the exception, as a value
        a_test_call(n) = try; n > 1 && throw(E1()); deep(n); catch e; Base.donotdelete(e isa E1); 4; end
        a_test_twice(n) = try; n > 1 && throw(E1()); deep(n); catch e; n > 5 && return 4; e isa ErrorException ? 5 : 6; end
        a_test_type(n) = try; n > 1 && throw(E1()); deep(n); catch e; Base.isa(n, e) ? 5 : 6; end
        a_test(n) = try; n > 1 && throw(E1()); deep(n); catch e; b = e isa E1; Base.donotdelete(b); 4; end
        a_test_or(n) = try; n > 1 && throw(E1()); deep(n); catch e; b = e isa E1 || n > 5; b ? 3 : 4; end
        use(n, y) = (try; n > 1 && throw(E1()); catch e; e isa E1 && return 3; end; Base.donotdelete(y); 1)
        use_isa(n) = try; n > 1 && throw(E1()); 1; catch e; Base.isa(e, E1) ? 3 : 4; end
        @eval use_isa2(n) = try; n > 1 && throw(E1()); 1; catch e; \$(isa)(e, E1) ? 3 : 4; end
        use_typeof(n) = try; n > 1 && throw(E1()); 1; catch e; typeof(e) === E1 ? 3 : 4; end
        use_typeof2(n) = try; n > 1 && throw(Base.inferencebarrier(E1())); 1; catch e; Base.donotdelete(typeof(e)); 4; end
        use_throw(n) = try; n > 1 && throw(E1()); 1; catch e; throw(e); end
        use_rethrow(n) = try; n > 1 && throw(E1()); 1; catch e; rethrow(e); end
        @eval use_isa3(n) = try; n > 1 && throw(E1()); 1; catch e; \$(GlobalRef(Core, :isa))(e, E1) ? 3 : 4; end
        use_same(n) = try; n > 1 && throw(E1()); 1; catch e; e === nothing ? 3 : 4; end
        use_call(n) = try; n > 1 && throw(any(E1())); 1; catch e; e(1); 1; end
        use_tuple(n) = try; n > 1 && throw(any(E1())); 1; catch e; Base.donotdelete((e, 1)); 1; end
        @eval use_new(n) = try; n > 1 && throw(any(E1())); 1; catch e; Base.donotdelete(\$(Expr(:new, :(Some{Any}), :e))); 1; end
        use_return(n) = try; n > 1 && throw(any(E1())); any(1); catch e; return e; end
        use_assign(n) = (try; n > 1 && throw(any(E1())); catch e; y = any(e); Base.donotdelete(y); end; 1)
        # through other variables, one of them in a loop where the use stands first
        use_slot(n) = (x = 1; try; n > 1 && throw(any(E1())); catch e; x = e; end; y = x; Base.donotdelete(y); 1)
        use_loop(n) = (a = b = 1; while n > 0; Base.donotdelete(b); b = a; try; n > 1 && throw(any(E1())); catch e; a = e; end; n -= 1; end; 1)
        # the same with an exception that the compiler knows
        use_call1(n) = try; n > 1 && throw(E1()); 1; catch e; e(1); 1; end
        use_tuple1(n) = try; n > 1 && throw(E1()); 1; catch e; Base.donotdelete((e, 1)); 1; end
        @eval use_new1(n) = try; n > 1 && throw(E1()); 1; catch e; Base.donotdelete(\$(Expr(:new, :(Some{Any}), :e))); 1; end
        use_return1(n) = try; n > 1 && throw(E1()); any(1); catch e; return e; end
        use_assign1(n) = (try; n > 1 && throw(E1()); catch e; y = any(e); Base.donotdelete(y); end; 1)
        use_slot1(n) = (x = 1; try; n > 1 && throw(E1()); catch e; x = e; end; y = x; Base.donotdelete(y); 1)
        use_loop1(n) = (a = b = 1; while n > 0; Base.donotdelete(b); b = a; try; n > 1 && throw(E1()); catch e; a = e; end; n -= 1; end; 1)
        # a `try` without a statement: inference does not look at its handler. If there is something to compare, this is refused
        two(n) = (try; deep(n); catch; end; try; catch; Base.donotdelete(1); end; 1)
        no_statement(n) = (try; catch; Base.donotdelete(1); end; 1)
        """)
    for (name, fine) in ((:a, false), (:a_right, true), (:a_empty, false), (:a_finally, false), (:a_number, false), (:a_number_right, false), (:a_number_same, true), (:a_next, false), (:a_next_handler, false), (:a_next_right, true), (:a_number_varies, false), (:a_undefined_varies, false), (:a_number_dead, true), (:a_after, false), (:a_after_right, true), (:a_type, false),
                         (:a_symbol, false), (:a_pointer, false), (:a_undefined, false), (:a_undefined_right, true), (:a_isdefined, false), (:a_operand, false), (:a_constant, false), (:a_constant2, false),
                         (:a_constant3, true), (:a_constant_right, true), (:a_test, false), (:a_test_or, false),
                         (:a_constant_varies, false), (:a_constant_varies_right, true), (:a_constant_second, false), (:a_bool, false), (:a_function, false), (:a_maybe, false), (:a_maybe_right, true), (:a_never, true), (:a_local, true),
                         (:a_test_call, false), (:a_test_twice, true), (:a_test_type, false),
                         (:use_isa, true), (:use_isa2, true), (:use_isa3, true), (:use_typeof, false), (:use_typeof2, true), (:use_throw, true), (:use_rethrow, true), (:use_same, false),
                         # the compiler does not know what this exception is
                         (:use_call, true), (:use_tuple, true), (:use_new, true), (:use_return, true), (:use_assign, true), (:use_slot, true), (:use_loop, true), (:use_call1, false), (:use_tuple1, false), (:use_new1, false),
                         (:use_return1, false), (:use_assign1, false), (:use_slot1, false), (:use_loop1, false), (:no_statement, false), (:two, false))
        name === :a_constant3 && (@test infer(m, name, Int, Int)[1] !== nothing; continue)
        ir, K = infer(m, name, Int)
        @test (name, ir !== nothing) == (name, fine)
        @test (name, K.why[]) == (name, fine ? "" : "what is done after an exception can depend on one that the compiler does not expect")
    end
    @test infer(m, :use, Int, Vector{Int})[1] !== nothing
    @test infer(m, :a_next_type, Integer)[1] === nothing
    for (name, fine) in ((:a_run, false), (:a_run_right, true), (:a_run_known, true), (:a_run_julia, true), (:a_run_added, false), (:a_run_prop, false), (:a_run_throws, true), (:a_run_inner, false))
        ir, K = infer(m, name, Int)
        @test (name, ir !== nothing, occursin("the compiler can run a function", K.why[])) == (name, fine, !fine)
    end
    # Do all edges belong to methods of Julia? Also those of what was inferred for constants, which has no name
    ours, theirs = instance(m, :use_isa, Int), instance(Base, :isone, Int)
    local_proof(xs...) = C.LocalInferenceProof(C.WorldRange(Base.get_world_counter()), Core.svec(xs...))
    @test BC.only_julia(local_proof(theirs, theirs.def, 1, Tuple{Int})) && !BC.only_julia(local_proof(ours)) && !BC.only_julia(local_proof(theirs, ours.def)) && !BC.only_julia(local_proof(local_proof(ours)))
    code(f, ts) = (precompile(f, ts); Base.method_instance(f, ts).cache)
    @test BC.only_julia(code(isone, (Int,))) && !BC.only_julia(invokelatest(code, get(m, :use_isa), (Int,))) && invokelatest(() -> BC.only_julia(local_proof(code(isone, (Int,)))))
    # without a `try` nothing is compared: this one is another object each time
    @test infer(m, :makes_new)[1] !== nothing
    # what no source is known for, with states that are changed by hand
    function frames(name)
        K, key = interpreter(), BC.FnKey(instance(m, name, Int))
        return invokelatest(BC.infer_frame, K, key), invokelatest(BC.infer_frame, K.native, key)
    end
    K1(x) = Core.Const(x)
    same(x, y) = invokelatest(BC.same_with_exceptions, x, y)
    x, y = frames(:a_right)
    @test same(x, y)
    enter = findfirst(s -> s isa Core.EnterNode, x.src.code)
    y.bestguess = String
    @test !same(x, y)
    x, y = frames(:a_right)
    push!(y.src.code, nothing)
    @test !same(x, y)
    x, y = frames(:a_right)
    push!(x.unreachable, 1)
    @test !same(x, y)
    # a handler that is not looked at, by one of them or by both; and a `try` without one
    handler = x.src.code[enter].catch_dest
    for (one, other) in ((true, false), (false, true), (true, true))
        x, y = frames(:a_right)
        one && push!(x.unreachable, handler)
        other && push!(y.unreachable, handler)
        @test !same(x, y)
    end
    x, y = frames(:a_right)
    push!(x.unreachable, 0)
    x.src.code[enter] = Core.EnterNode(0)
    @test same(x, y)
    # what a statement reads, and if a value is only a condition
    S, L, R, J = Core.SSAValue, Core.SlotNumber, Core.ReturnNode, Core.GotoIfNot
    call(xs...) = Expr(:call, xs...)
    for (stmt, x, yes) in Any[(S(1), S(1), true), (S(2), S(1), false), (R(S(1)), S(1), true), (R(L(1)), S(1), false), (R(), S(1), false), (J(S(1), 2), S(1), true), (J(S(2), 1), S(1), false), (call(1, S(1)), S(1), true),
                              (call(S(1), 1), S(1), true), (call(1, 2), S(1), false), (Expr(:(=), L(1), L(2)), L(1), false), (Expr(:(=), L(1), L(2)), L(2), true), (Expr(:(=), L(1), call(1, L(1))), L(1), true), (nothing, S(1), false)]
        @test (stmt, x, BC.reads(stmt, x)) == (stmt, x, yes)
    end
    for (code, yes) in Any[(Any[call(1), J(S(1), 1), R(1)], true), (Any[call(1), J(S(1), 1), R(S(1))], false), (Any[call(1), J(S(1), 1), call(S(1))], false), (Any[call(1), J(S(1), 1), S(1)], false), (Any[Expr(:(=), L(1), call(1)), R(1)], false)]
        @test (code, BC.only_condition(code, 1)) == (code, yes)
    end
    # the same method for the same arguments
    result(name, ts...) = C.InferenceResult(instance(m, name, (t isa Core.Const ? Int : t for t in ts)...), Any[Core.Const(get(m, name)), ts...], falses(length(ts) + 1))
    one = result(:hidden, K1(1), Int)
    for (other, yes) in ((result(:hidden, K1(1), Int), true), (result(:hidden, K1(2), Int), false), (result(:varies, K1(1), Int), false))
        @test BC.contains_result(C.InferenceResult[one], other) == yes && !BC.contains_result(C.InferenceResult[], other)
    end
    # the variables at the start of a block
    for change in (v -> C.VarState(v.typ, v.ssadef, !v.undef), v -> C.VarState(Core.Const(77), v.ssadef, v.undef))
        x, y = frames(:a_number_right)
        live = invokelatest(BC.live_slots, x)
        b, v = first((b, v) for b in reverse(eachindex(live)) for v in live[b] if y.bb_states[b] !== nothing)
        vars = y.bb_states[b].vartable
        vars[v] = change(vars[v])
        @test !same(x, y)
    end
    PS(xs...) = C.PartialStruct(C.fallback_lattice, Tuple{Int,Int}, Any[xs...])
    # two elements of the lattice
    for x in (K1(1), Int, PS(Int, K1(1)), Any, Union{Int,Int8})
        @test BC.same_type(x, x)
    end
    @test BC.same_type(PS(Int, K1(1)), PS(Int, K1(1))) && BC.same_type(Union{Int,Int8}, Union{Int8,Int})
    for (p, q) in Any[(K1(1), K1(2)), (Int, K1(2)), (Bool, K1(true)), (Any, Int), (String, Any), (K1(1), K1(0x1)), (K1(:a), K1(:b)), (Symbol, K1(:b)), (K1(Ptr{Int}(0)), K1(Ptr{Int}(8))), (PS(Int, K1(1)), PS(Int, Int)), (Int, Union{Int,Int8})]
        @test !BC.same_type(p, q) && !BC.same_type(q, p)
    end
end

@testset "what is found does not depend on what was inferred before" begin
    # The first call finds the code for the constants. It was once not looked at again, as the result is in the cache of inference
    m = make("""
        deep(n::Int) = n <= 0 ? 0 : 1 + deep(n - 1)
        may() = (Base.inferencebarrier(false)::Bool && throw(Base.inferencebarrier(1)); nothing)
        hidden(m, n) = (x = [n]; try; m == 1 ? deep(n) : may(); catch; return n; end; x)
        f(s::Symbol, n) = (x = hidden(1, n); x isa Int ? x : x[1])
        narrow(m, x) = m == 1 && x isa Signed ? 1 : 2
        g(s::Symbol, x) = narrow(1, x)
        """)
    K = interpreter()
    key = BC.FnKey(instance(m, :f, Symbol, Int), ((2, :a),))
    for _ in 1:3
        @test invokelatest(BC.infer_ir, K, key) === nothing && occursin("exception", K.why[])
    end
    K = interpreter()
    for key in (BC.FnKey(instance(m, :g, Symbol, Integer)), BC.FnKey(instance(m, :g, Symbol, Integer), ((2, :a),)), BC.FnKey(instance(m, :g, Symbol, Integer), ((2, :b),)))
        @test invokelatest(BC.infer_ir, K, key) !== nothing && (Integer, Signed) in K.narrowed
    end
end

@testset "the flags of statements" begin
    # calls that inference calls removable stay in the code, and `@inbounds` can be seen
    m = make("f(v, x) = (abs(x); Base.donotdelete(1); @inbounds v[1])")
    flags = infer(m, :f, Vector{Int}, Int)[1].stmts.flag
    @test all(f -> f & C.IR_FLAGS_REMOVABLE == 0, flags) && any(f -> f & C.IR_FLAG_INBOUNDS != 0, flags) && any(f -> f & ~C.IR_FLAG_INBOUNDS != 0, flags)
    @test length(flags) >= 3
end

@testset "source that lowering does not make" begin
    m = make("f(x) = (y = x; y > 1 ? y : try; g(y); catch; 3; end)\ng(x) = x\nstatic(x::T) where T = T\n@generated gen(x) = :x\n")
    of(name) = copy(only(invokelatest(code_lowered, get(m, name))))
    base = of(:f)
    n, k = length(base.code), length(base.slotnames)
    @test BC.lowered(base)
    S, L, V = Core.SSAValue, Core.SlotNumber, Expr
    put(i, stmt) = (c = of(:f); c.code[i] = stmt; BC.lowered(c))
    Jump, Cond, Ret, Enter, New = Core.GotoNode, Core.GotoIfNot, Core.ReturnNode, Core.EnterNode, Core.NewvarNode
    set(xs...) = Expr(:(=), xs...)
    for x in Any[Jump(1), Jump(n), Cond(L(2), 1), Cond(L(2), n), Cond(true, 1), Ret(S(1)), Ret(L(k)), Enter(n), Enter(0), Enter(n, L(2)), New(L(1)), New(L(k)), set(L(1), 1), set(L(k), S(1)),
                 set(GlobalRef(m, :zz), 1), L(1), S(1), 1, nothing, E(:g, L(2), S(1)), set(L(1), E(:g, L(2)))]
        @test (x, put(2, x)) == (x, true)
    end
    # the end of a block that cannot be reached. Lowering makes none in the source of a method
    @test !put(2, Ret())
    bad = Any[Core.Argument(2), Jump(1), Cond(true, 1), Ret(1), Enter(1), Core.PhiNode(), Core.PhiCNode(Any[]), Core.PiNode(1, Int), Core.UpsilonNode(1), New(L(1)), base, C.IRCode(),
              S(2), S(3), S(0), L(0), L(k + 1)]
    for y in bad, x in Any[Cond(y, 1), Ret(y), Enter(n, y), E(:g, 1, y), E(:g, E(:g, y)), set(L(1), y), set(L(1), E(:g, y))]
        @test (x, put(2, x)) == (x, false)
    end
    for x in Any[Jump(0), Jump(n + 1), Cond(true, 0), Cond(true, n + 1), Enter(n + 1), Enter(-1), New(L(0)), New(L(k + 1)), set(L(0), 1), set(L(k + 1), 1), set(S(1), 1), set(1, 1), set(L(1)), set(L(1), 1, 2),
                 set(L(1), set(L(2), 1))]
        @test (x, put(2, x)) == (x, false)
    end
    # does it name a type parameter?
    T = Expr(:static_parameter, 1)
    for x in Any[T, E(:g, 1, T), E(:g, E(:g, T)), Ret(T), Cond(T, 1), Ret(E(:g, T))]
        @test BC.names_parameter(x)
    end
    for x in Any[1, E(:g, 1), Core.PiNode(T, Int), Ret(), Ret(1), Cond(true, 1), Jump(1), L(1)]
        @test !BC.names_parameter(x)
    end
    look(name) = invokelatest(BC.look_at_source, interpreter(), only(methods(get(m, name))))
    @test look(:f) == (true, false) && look(:static) == (true, true) && look(:gen) == (true, false)
    # with such a source there is no code, and it is said why
    wrong = of(:g)
    wrong.code[end] = Core.ReturnNode(Core.Argument(2))
    only(methods(get(m, :g))).source = wrong
    ir, K = infer(m, :g, Int)
    @test ir === nothing && K.why[] == BC.NOT_READABLE_SOURCE
    # a parameter that the method does not use is not looked at
    m2 = make("a(x::Tuple{Type{T}}) where T = 1\nb(x::Tuple{Type{T}}) where T = T")
    @test infer(m2, :a, Tuple{DataType})[1] !== nothing
    ir, K = infer(m2, :b, Tuple{DataType})
    @test ir === nothing && K.why[] == "inference can be wrong about which type parameters are defined"
    only(methods(get(m, :g))).source = nothing
    @test look(:g) == (true, false)
end

@testset "types that hide a type parameter" begin
    deep(n) = (t = Int; for _ in 1:n; t = Vector{t}; end; t)
    W = TypeVar(:W)
    in_bound(; lb=Union{}, ub=Any) = TypeVar(:B, lb, ub)
    # a type that is too deep is not looked at to the end, and counts as one that hides a parameter
    @test BC.hides_type(deep(25)) && !BC.hides_type(deep(15))
    for t in Any[deep(25)], x in Any[t, Tuple{t}, Tuple{Int,t}, Vector{t}, Union{Int,t}, Union{t,Int8,Int}, Union{t,AbstractString}, Union{t,Dict}, Union{t,Tuple}, Tuple{Vararg{t}}, Vararg{t}, in_bound(ub=t), in_bound(lb=t, ub=Vector), Vector{<:t}, UnionAll(W, Pair{W,t})]
        @test BC.hides_type(x)
    end
    for t in Any[W, Type, Type{Int}, Tuple{Type{Int}}, Tuple{Type,W}, Vector{W}, Int, 3, Vararg{Int}, Vararg, Tuple{Vararg{Any}}, Union{Int,W}, Vector{<:Integer}]
        @test (t, BC.hides_type(t)) == (t, false)
    end
    # one that belongs to the type itself hides nothing, unless it depends on another one
    S = TypeVar(:S)
    for t in Any[UnionAll(S, Tuple{Type{S}}), Vector{UnionAll(S, Type{S})}, Tuple{Type}, UnionAll(S, Vector{Type{Vector{S}}})]
        @test (t, BC.hides_type(t)) == (t, false)
    end
    @test BC.hides_type((B = in_bound(ub=Vector{W}); UnionAll(B, Tuple{Type{B}}))) && BC.hides_type((B = in_bound(lb=Vector{W}); UnionAll(B, Tuple{Type{B}}))) && BC.hides_type(UnionAll(S, Tuple{Type{Pair{S,W}}}))
    for t in Any[Type{W}, Tuple{Type{W}}, Tuple{Int,Type{W}}, Vector{Type{W}}, Union{Int,Type{W}}, Tuple{Vararg{Type{W}}}, in_bound(ub=Type{W})]
        @test BC.hides_type(t)
    end
    m = make("""
        a(x::Type{T}) where T = T
        b(x::Tuple{Type{T}}) where T = T
        c(x::Tuple{Type{T}}...) where T = T
        d(x::Type{T}...) where T = T
        e(x::Union{Nothing,T}) where T = T
        g(x...) = 1
        h(x::Tuple{Vararg{T}}) where T = T
        k(x::Vararg{T,N}) where {T,N} = N
        bare(x::Vararg) = 1
        const DEEP = foldl((t, _) -> Vector{t}, 1:25; init=Any)
        deep_(x::DEEP) = 1
        deep_bound(x::Type{T}) where T<:DEEP = T
        deep_many(x::DEEP...) = 1
        """)
    # as an argument, `Type{T}` itself hides nothing
    for t in Any[Type{W}, Union{Type{W},Int}, Union{Type{Vector{W}},Type{W}}, UnionAll(S, Type{Pair{S,W}}), Type{<:Vector{W}}, Int]
        @test (t, BC.hides_type_argument(t)) == (t, false)
    end
    for t in Any[Union{Tuple{Type{W}},Int}, Union{Int,Tuple{Type{W}}}, Union{Type{W},Tuple{Type{W}}}, Type{Tuple{Type{W}}}, Type{<:Tuple{Type{W}}}, Tuple{Type{W}}]
        @test (t, BC.hides_type_argument(t)) == (t, true)
    end
    known(name, ts...) = BC.parameters_known(instance(m, name, ts...))
    @test known(:a, Core.TypeEgal{Int}) && !known(:b, Tuple{DataType}) && !known(:c, Tuple{DataType}) && known(:d, Core.TypeEgal{Int}) && known(:e, Nothing) && known(:e, Int) && known(:g, Int) && known(:h, Tuple{}) && known(:k) && known(:bare, Int)
    @test !known(:deep_, get(m, :DEEP)) && !known(:deep_bound, Core.TypeEgal{get(m, :DEEP)}) && !known(:deep_many, get(m, :DEEP)) && !known(:deep_many)
    # an argument that is a type with a variable that belongs to nothing
    @test !known(:a, Core.TypeEgal{Vector{W}})
end

@testset "the methods of Julia" begin
    @test_throws ArgumentError BC.freeze_methods!()
    # once more, as at the end of the build. Tests have added methods to Base since then
    before, now_ = collect(Method, BC.JULIA_METHODS), Method[]
    try
        empty!(BC.JULIA_METHODS)
        invokelatest(BC.freeze_methods!)
        append!(now_, BC.JULIA_METHODS)
    finally
        empty!(BC.JULIA_METHODS)
        foreach(m -> push!(BC.JULIA_METHODS, m), before)
    end
    @test length(now_) > 5000 && which(sin, (Float64,)) in now_ && which(C.typeinf_frame, (C.NativeInterpreter, Core.MethodInstance, Bool)) in now_
    @test all(m -> BC.is_julia_module(m.module), now_) && !(which(make, (String,)) in now_)
    @test BC.is_julia_method(which(sin, (Float64,))) && !BC.is_julia_method(which(make, (String,)))
end

@testset "intersections" begin
    TE, I = Core.TypeEgal, Integer
    # the values of both types, right and wrong: (a, b, r)
    for (a, b, r, wrong) in Any[
        (Tuple{Union{Int,String},Any}, Tuple{Any,Int}, Tuple{Union{Int,String},Int}, Tuple{Int,Int}),
        (Tuple{Any,Vararg{Int}}, Tuple{Int,Any,Any}, Tuple{Int,Int,Int}, Tuple{Int,Int}),
        (Union{Tuple{Int},Vector{Int}}, Union{Tuple{Any},Vector{Any}}, Tuple{Int}, Vector{Int}),
        (Tuple{Union{Int,String},Any}, Tuple{Union{String,Char},Int}, Tuple{String,Int}, Tuple{String,Bool}),
        (Tuple{Any,Vararg}, Tuple{Int,Any}, Tuple{Int,Any}, Tuple{Int,Int}),
        (Tuple{T,Type{T}} where T, Tuple{Any,TE{Int}}, Tuple{Int,TE{Int}}, Tuple{Any,TE{Int8}}),
        ]
        @test BC.meets(a, b, r) && BC.meets(b, a, r)
        @test !BC.meets(a, b, wrong) && !BC.meets(b, a, wrong)
    end
    # only one of them is a tuple
    @test !BC.meets(Tuple{Any}, Any, Tuple{Int}) && !BC.meets(Any, Tuple{Any}, Tuple{Int}) && !BC.meets(Any, I, Int) && !BC.meets(I, Any, Int)
    # no number of elements, or not the same
    @test !BC.meets(Tuple{Vararg{Any}}, Tuple{Any,Vararg{Int}}, Tuple{Int}) && BC.meets(Tuple{Any}, Tuple{Any,Any,Vararg{Any}}, Union{}) && BC.meets(Tuple{Any,Any,Vararg{Any}}, Tuple{Any}, Union{})
    # an element that can have no value
    @test BC.meets(Tuple{Any,Int}, Tuple{Any,String}, Union{}) && !BC.meets(Tuple{Any,Int}, Tuple{Any,Integer}, Union{})
    # the type of an element says what a variable is: only if it is inside of the bounds, which have to be known
    with(t, xs) = BC.with_types(t, xs)
    @test with(Tuple{Type{T},T} where T, Any[TE{Int}, Any]) == Tuple{Type{Int},Int}
    for (t, xs) in Any[(Tuple{Type{T},T} where T<:AbstractString, Any[TE{Int}, Any]), (Tuple{Type{T},T} where T>:Integer, Any[TE{Int}, Any]), (Tuple{Type{T},T} where T, Any[Type{Int}, Any]),
                       (Tuple{Type{T},T} where T, Any[DataType, Any]), (Tuple{Vector{T},T} where T, Any[TE{Int}, Any]), (Tuple{Type{Vector{T}},T} where T, Any[TE{Int}, Any]), (Tuple{Type{Int},T} where T, Any[TE{Int}, Any]),
                       (Tuple{Int}, Any[TE{Int}]), (Tuple{TE{Int},T} where T, Any[TE{Int}, Any]), (Tuple{Type{T},S} where {S,T<:Vector{S}}, Any[TE{Int}, Any]), (Tuple{Type{T},S} where {S,T>:Vector{S}}, Any[TE{Int}, Any]),
                       (Tuple{Type{S},T} where {T,S}, Any[TE{Int}, Any])]
        @test with(t, xs) === t
    end
    @test with(Tuple{Type{T},S} where {T,S<:Vector{T}}, Any[TE{Int}, Any]) == (Tuple{Type{Int},S} where S<:Vector{Int})
    @test BC.only_type(TE{Int}) && !BC.only_type(Type{Int}) && !BC.only_type(Int)
    TV = TypeVar(:W)
    @test !BC.only_type(TE{Vector{TV}})
    for (a, b) in Any[(Union{}, Any), (Union{}, Tuple), (Union{}, Int), (TE{Int}, Int), (TE{Int}, TE{String}), (TE{Int}, UnionAll), (TE{Vector}, DataType), (Int, Type), (String, DataType), (Vector, Type{Int}),
                      (Int, Integer.name === nothing ? 0 : String), (Int, AbstractString), (Vector{Int}, Vector{Any}), (Vector, Dict), (Array{Int}, Dict{Int}), (AbstractString, Number), (Tuple{Union{Int,Int8}}, Tuple{Union{String,Char}}),
                      (Tuple{Int,Vararg{Any}}, Tuple{}), (Vector{Int}, Matrix{Int}), (AbstractVector{Int}, AbstractVector{Char}), (Vector{Int}, Vector{<:AbstractString})]
        @test (a, b, BC.disjoint(a, b), BC.disjoint(b, a)) == (a, b, true, true)
    end
    for (a, b) in Any[(Any, Any), (Tuple{Any}, Any), (Tuple{Any}, Tuple), (Tuple{Int}, Tuple{Any}), (Int, Integer), (Int, Any), (TE{Int}, Any), (TE{Int}, Type), (TE{Int}, Type{Int}), (TE{Int}, TE{Int}), (Type, Any), (Type{<:Integer}, Type{Int}),
                      (Type{Int}, Type{<:Integer}), (DataType, Type{Int}), (Tuple{Union{Int,Int8}}, Tuple{Union{String,Int}}), (AbstractArray, DenseArray), (DenseArray, Vector), (Vector{T} where T<:Integer, Vector{Int}), (Vector, Array{Int}),
                      (Type{Union{Int,Int8}}, Type{Union{Int8,Int}}), (Type{Tuple{Any}}, Type{Tuple{T}} where T), (Union, Type{Union{Int,Int8}}), (Vector{Int}, Vector{Int}), (Core.TypeofBottom, Type), (Union{Int,DataType}, Type), (Tuple{DataType}, Union{Tuple{Type{Int}},Int}), (AbstractVector{<:Integer}, AbstractVector{Int}), (Core.TypeofBottom, Type{Union{}}),
                      (Function, Union{Int,typeof(sin)}), (Vector{Tuple{T}} where T, Vector{Tuple{Int}})]
        @test (a, b, BC.disjoint(a, b), BC.disjoint(b, a)) == (a, b, false, false)
    end
end
end
end

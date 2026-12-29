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

@testset "shapes of code that the compiler gets wrong" begin
    m = make("""
        any(x) = Base.inferencebarrier(x)
        plain(n) = n + 1
        # a `try`: with one that inference takes for dead, and one without a statement
        try_(n) = try; any(n) + 1; catch; 2; end
        try_empty(n) = (try; catch; end; n)
        try_dead(n) = (n isa String && try; any(n); catch; return 5; end; n)
        try_finally(n) = try; n; finally; any(n); end
        try_below(n) = try_(n)                  # this is code of its own
        # a variable without a value
        unset(n) = (local y; n > 1 && (y = n); y)
        unset_loop(n) = (local y; for i in 1:n; i > 1 && Base.donotdelete(y); y = i; end; 1)
        # (nobody reads this one, and in the code it is another variable that says if it has a value)
        unset_isdefined(n) = (local y; n > 1 && (y = n); @isdefined(y) ? 1 : 2)
        unset_never(n) = (local y; if n > 1; y = 1; else; y = 2; end; y)
        # a `Bool` or something else
        bool_phi(n) = (v = n > 1 ? n > 2 : 1; v === 1 ? 1 : 2)
        bool_nothing(n) = (v = n > 1 ? n > 2 : nothing; v === nothing ? 1 : 2)
        bool_loop(n) = (v = 1; for i in 1:n; v = v === 1; end; Base.donotdelete(v); 1)
        bool_return(n) = (n > 1 && return n; n > 0)
        bool_argument(n, b) = n > 1 ? n : b
        bool_literal(n) = (v = n > 1 ? true : 1; v === 1 && return false; n)
        bool_returns(n) = (n > 1 && return n > 2; return 1)
        bool_all(n) = (v = n > 1 ? n > 2 : n > 0; v ? 1 : 2)
        bool_throws(n) = (n > 1 && return true; throw(n))
        no_bool(n) = (v = n > 1 ? n : nothing; v === nothing ? 1 : 2)
        # a type of which only the kind is known
        both(x::T, y::T) where T = 1
        one(x) = 1
        kind(t::DataType, n) = both(t, n)
        kind_tuple(t::DataType, n) = both((t, 1), n)
        kind_union(t::Union{Int,UnionAll}, n) = both(t, n)
        kind_splat(t::DataType, n) = both((t, n)...)
        kind_all(t::DataType, u::UnionAll) = both(1, u)
        kind_many(ts::DataType...) = both(ts...)
        kind_array(ts::Vector{DataType}) = both(ts...)
        kind_memory(ts::Memory{DataType}) = both(ts...)
        kind_first(n, ts::Vector{UnionAll}) = both((n,)..., ts...)
        kind_object(p) = both(p...)             # who knows what it gives
        kind_calls(f, t::DataType) = f(t)
        kind_none(t::DataType, n) = (two(t); 1) # there is no method
        kind_either(t::DataType, n) = either(t)
        either(x::Type{Int}) = 1
        either(x::T) where T = 2
        two(x::Int) = 1
        kind_no_eltype(p) = both((Base.inferencebarrier(p)::Vector)...)
        no_kind_array(ts::Vector{Int}) = both(ts...)
        four(a::T, b, c, d) where T = 1
        no_kind_args(n) = four(n, n, n, n)
        no_kind_memory(ts::Memory{Int}) = both(ts...)
        no_kind_many(ts::Int...) = both(ts...)
        no_kind_tuple(t::Tuple{Int,Int}) = both(t...)
        kind_simple(t::DataType, n) = one(t)    # no type parameter
        kind_simple_splat(t::Tuple{DataType}) = one(t...)
        kind_simple_object(p) = one(p...)
        kind_builtin(t::DataType, n) = t === Int
        kind_known(n) = both(Int, n)
        # 16 bits
        half(x) = x + x
        half_make(n) = (Core.Intrinsics.sitofp(Float16, n); 1)
        half_cut(x::Float32) = Core.Intrinsics.fptrunc(Core.BFloat16, x)
        half_same(x) = x
        half_int(x) = Core.Intrinsics.add_int(x, x)
        """)
    DT = DataType
    for (shape, names) in (("" , ((:plain, Int), (:try_below, Int), (:unset_never, Int), (:unset_isdefined, Int), (:bool_all, Int), (:bool_literal, Int), (:bool_throws, Int), (:no_bool, Int), (:kind_simple, DT, Int), (:kind_simple_splat, Tuple{DT}), (:kind_simple_object, Pair{Int,Int}), (:no_kind_array, Vector{Int}), (:no_kind_args, Int), (:no_kind_memory, Memory{Int}), (:no_kind_many, Int, Int, Int), (:no_kind_tuple, Tuple{Int,Int}), (:kind_builtin, DT, Int), (:kind_known, Int),
                                  (:half_same, Float16), (:half_int, Int16), (:half, Float16))),    # (`+` is code of its own)
                           (BC.SHAPE_TRY, ((:try_, Int), (:try_empty, Int), (:try_dead, Int), (:try_finally, Int))),
                           (BC.SHAPE_UNSET, ((:unset, Int), (:unset_loop, Int))),
                           (BC.SHAPE_BOOL, ((:bool_phi, Int), (:bool_nothing, Int), (:bool_loop, Int), (:bool_return, Int), (:bool_argument, Int, Bool), (:bool_returns, Int))),
                           (BC.SHAPE_KIND, ((:kind, DT, Int), (:kind_tuple, DT, Int), (:kind_union, Union{Int,UnionAll}, Int), (:kind_splat, DT, Int), (:kind_all, DT, UnionAll), (:kind_many, DT, DT), (:kind_array, Vector{DT}), (:kind_memory, Memory{DT}),
                                             (:kind_first, Int, Vector{UnionAll}), (:kind_object, Pair{Int,Int}), (:kind_no_eltype, Vector{Int}), (:kind_calls, Function, DT), (:kind_either, DT, Int), (:kind_none, DT, Int))),
                           (BC.SHAPE_HALF, ((:half_make, Int), (:half_cut, Float32)))), (name, ts...) in names
        ir, K = infer(m, name, ts...)
        @test (name, ir === nothing, K.why[]) == (name, shape != "", shape)
        # the audit asks in its own way
        frame = invokelatest(BC.infer_frame, interpreter(), BC.FnKey(instance(m, name, ts...)))
        code = BorrowCoreTest.without_shapes(() -> infer(m, name, ts...)[1])
        walk = invokelatest(BC.AccountWalk, Base.get_world_counter(), invokelatest(BC.Ledger, Base.get_world_counter(), BC.FnKey(instance(m, name, ts...)), BC.RowTable()))
        @test (name, isempty(invokelatest(BC.account_shape, walk, frame.src, code))) == (name, shape == "")
    end
end

# The parts of these rules, and code that lowering never makes
@testset "shapes of code, by hand" begin
    S, A, Phi, Ret, Un = Core.SSAValue, Core.Argument, Core.PhiNode, Core.ReturnNode, Union{Int,Bool}
    K = interpreter()
    key = BC.FnKey(instance(Base, :isone, Int))
    walk = invokelatest(BC.AccountWalk, Base.get_world_counter(), invokelatest(BC.Ledger, Base.get_world_counter(), key, BC.RowTable()))
    empty = Base.uncompressed_ir(which(isone, (Int,)))
    # both rules: `nothing` or a text, and if they agree
    function shape(ir)
        k, a = invokelatest(BC.wrong_shape, K, false, ir), invokelatest(BC.account_shape, walk, empty, ir)
        @test (k === nothing) == isempty(a)
        return k === nothing ? nothing : first(k)
    end
    # one block
    one(stmts, types; argtypes=Any[Any, Int, Bool, DataType, Tuple{DataType}]) = BorrowCoreTest.small_fn(Any[stmts...], Any[types...]; argtypes).ir
    E(head, xs...) = Expr(head, xs...)
    @test shape(one([E(:call, +, 1, 2)], [Int])) === nothing
    for x in (E(:throw_undef_if_not, :x, A(3)), E(:isdefined, GlobalRef(Main, :x)))
        @test shape(one([x], [Any])) == BC.SHAPE_UNSET
    end
    @test shape(one([E(:isdefined, E(:static_parameter, 1))], [Bool])) === nothing
    # (the kernel asks for the source here)
    for x in (Core.EnterNode(1), Core.UpsilonNode(1), Core.PhiCNode(Any[]), E(:the_exception), E(:leave, nothing), E(:pop_exception, S(1)))
        @test invokelatest(BC.account_shape, walk, empty, one([x], [Any])) == "a `try`"
    end
    # 16 bits, as the result or as an operand
    I = Core.Intrinsics
    for (x, T, bad) in ((E(:call, I.sitofp, Float16, 1), Float16, true), (E(:call, I.fpext, Float64, Float16(1)), Float64, true), (E(:call, I.fpext, Float64, 1f0), Float64, false),
                        (E(:call, I.add_int, 1, 1), Int, false), (E(:call, Core.tuple, Float16(1)), Tuple{Float16}, false), (E(:call, I.add_int, Int16(1), Int16(1)), Int16, false), (E(:call, I.not_int, 1), Union{}, false))
        @test shape(one([x], [T])) == (bad ? BC.SHAPE_HALF : nothing)
    end
    # two ways to one block, with a phi node: its type, the values for each way, and which ways it names
    function two(T, values, edges=Int32[1, 2]; ret=S(4), argtypes=Any[Any, Int, Bool, DataType, Tuple{DataType}])
        phi = values isa Vector{Any} ? Phi(edges, values) : values
        stmts = Any[Core.GotoIfNot(A(3), 3), E(:call, Core.tuple, 1), E(:call, identity, A(3)), phi, Ret(ret)]
        s = C.InstructionStream(5)
        for i in 1:5
            s.stmt[i], s.type[i], s.info[i], s.flag[i] = stmts[i], (Any, Tuple{Int}, Bool, T, Union{})[i], C.NoCallInfo(), UInt32(0)
        end
        # 1 -> 2, 3; 2 -> 3 would be a loop, so: 1 -> 2, 3; block 2 and 3 -> 4
        blocks = [C.BasicBlock(C.StmtRange(1, 1), Int[], Int[2, 3]), C.BasicBlock(C.StmtRange(2, 2), Int[1], Int[3]), C.BasicBlock(C.StmtRange(3, 3), Int[1], Int[4]), C.BasicBlock(C.StmtRange(4, 5), Int[2, 3], Int[])]
        cfg = C.CFG(blocks, Int[2, 3, 4])
        return C.IRCode(s, cfg, C.DebugInfoStream(s.line), argtypes, Expr[], C.VarState[])
    end
    way = Int32[2, 3]
    @test shape(two(Int, Any[1, A(2)], way)) === nothing
    @test shape(two(Bool, Any[S(3), A(3)], way)) === nothing
    @test shape(two(Un, Any[true, 1], way)) === nothing                 # a constant of the source
    @test shape(two(Un, Any[S(3), 1], way)) == shape(two(Un, Any[1, A(3)], way)) == BC.SHAPE_BOOL
    # a way without a value, one that is not there, and one too many
    hole = Phi(way, Vector{Any}(undef, 2)); hole.values[1] = 1
    for x in (hole, Phi(Int32[2], Any[1]), Phi(Int32[2, 3, 1], Any[1, 2, 3]), Phi(way, Any[1]))
        @test shape(two(Int, x)) == BC.SHAPE_UNSET
    end
    # returns
    @test shape(one([Ret(A(3)), Ret(1)], [Union{}, Union{}])) == shape(one([Ret(1), Ret(A(3))], [Union{}, Union{}])) == BC.SHAPE_BOOL
    @test shape(one([Ret(true), Ret(1)], [Union{}, Union{}])) === nothing
    @test shape(one([E(:call, throw, 1), Ret(A(2)), Ret(S(1)), Ret(), Ret(A(2))], [Union{}, Union{}, Union{}, Union{}, Union{}])) === nothing
    ir = one([E(:call, throw, 1), Ret(A(3))], [Union{}, Union{}])
    ir.stmts.stmt[3] = Ret(S(1))        # instead of `return nothing`. It is never reached
    @test shape(ir) === nothing
    # which types are only known by their kind
    DT, V = DataType, Vararg
    PS(T, xs...) = C.PartialStruct(C.fallback_lattice, T, Any[xs...])
    deep = foldl((T, _) -> Tuple{T}, 1:30; init=DT)
    for (t, yes) in Any[(DT, true), (UnionAll, true), (Union, true), (Union{Int,DT}, true), (Union{DT,Int,String}, true), (Union{Int,String,UnionAll}, true), (Core.Const(Int), false), (Any, false), (Type, false), (Type{Int}, false),
                        (Int, false), (Union{}, false), (Tuple{Int,DT}, true), (Tuple{Tuple{Union}}, true), (Tuple{V{DT}}, true), (Tuple{Int,V{Int}}, false), (Tuple{V{Any}}, false), (Tuple{T} where T<:DT, true), (Tuple{T} where T, false),
                        (Vector{DT}, false), (Pair{DT,Int}, false), (Core.Const((Int,)), false), (PS(Tuple{DT,Int}, DT, Int), true), (PS(Tuple{DT,Int}, Core.Const(Int), Int), false), (PS(Tuple{V{DT}}, V{DT}), true), (PS(Tuple{V{Int}}, V{Int}), false), (deep, true)]
        @test (t, BC.is_unknown_kind(t), BC.account_kind(t)) == (t, yes, yes)
    end
end

@testset "what the compiler finds out when it runs a function" begin
    m = make("""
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
        makes_new() = TypeVar(:T)
        """)
    for (name, fine) in ((:a_run, false), (:a_run_right, true), (:a_run_known, true), (:a_run_julia, true), (:a_run_added, false), (:a_run_prop, false), (:a_run_throws, true), (:a_run_inner, false))
        ir, K = infer(m, name, Int)
        @test (name, ir !== nothing, occursin("the compiler can run a function", K.why[])) == (name, fine, !fine)
    end
    # Do all edges belong to methods of Julia? Also those of what was inferred for constants, which has no name
    ours, theirs = instance(m, :square, Int), instance(Base, :isone, Int)
    local_proof(xs...) = C.LocalInferenceProof(C.WorldRange(Base.get_world_counter()), Core.svec(xs...))
    @test BC.only_julia(local_proof(theirs, theirs.def, 1, Tuple{Int})) && !BC.only_julia(local_proof(ours)) && !BC.only_julia(local_proof(theirs, ours.def)) && !BC.only_julia(local_proof(local_proof(ours)))
    code(f, ts) = (precompile(f, ts); Base.method_instance(f, ts).cache)
    @test BC.only_julia(code(isone, (Int,))) && !BC.only_julia(invokelatest(code, get(m, :square), (Int,))) && invokelatest(() -> BC.only_julia(local_proof(code(isone, (Int,)))))
    @test infer(m, :makes_new)[1] !== nothing
end

@testset "what is found does not depend on what was inferred before" begin
    m = make("""
        narrow(m, x) = m == 1 && x isa Signed ? 1 : 2
        g(s::Symbol, x) = narrow(1, x)
        """)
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
                      (Tuple{Int,Vararg{Any}}, Tuple{}), (Vector{Int}, Matrix{Int}), (AbstractVector{Int}, AbstractVector{Char}), (Vector{Int}, Vector{<:AbstractString}),
                      # types that are not equal
                      (Type{Vector{Int}}, Type{Vector{Char}}), (Type{Vector{Int}}, Type{Dict{K}} where K), (Type{Int}, Type{<:AbstractString}), (Type{Union{Int,Char}}, Type{Int}), (Type{Vector}, Type{Vector{Int}})]
        @test (a, b, BC.disjoint(a, b), BC.disjoint(b, a)) == (a, b, true, true)
    end
    for (a, b) in Any[(Any, Any), (Tuple{Any}, Any), (Tuple{Any}, Tuple), (Tuple{Int}, Tuple{Any}), (Int, Integer), (Int, Any), (TE{Int}, Any), (TE{Int}, Type), (TE{Int}, Type{Int}), (TE{Int}, TE{Int}), (Type, Any), (Type{<:Integer}, Type{Int}),
                      (Type{Int}, Type{<:Integer}), (DataType, Type{Int}), (Tuple{Union{Int,Int8}}, Tuple{Union{String,Int}}), (AbstractArray, DenseArray), (DenseArray, Vector), (Vector{T} where T<:Integer, Vector{Int}), (Vector, Array{Int}),
                      (Type{Union{Int,Int8}}, Type{Union{Int8,Int}}), (Type{Tuple{Any}}, Type{Tuple{T}} where T), (Union, Type{Union{Int,Int8}}), (Vector{Int}, Vector{Int}), (Core.TypeofBottom, Type), (Union{Int,DataType}, Type), (Tuple{DataType}, Union{Tuple{Type{Int}},Int}), (AbstractVector{<:Integer}, AbstractVector{Int}), (Core.TypeofBottom, Type{Union{}}),
                      (Function, Union{Int,typeof(sin)}), (Vector{Tuple{T}} where T, Vector{Tuple{Int}}),
                      # `Tuple{Union{Int,Char}}` is a `DataType`, and equal to the `Union`
                      (Type{Union{Tuple{Int},Tuple{Char}}}, DataType), (Type{Union{Tuple{Int},Tuple{Char}}}, Type{Tuple{Union{Int,Char}}}), (Type{Tuple{Union{Int,Char}}}, Union), (Type{Vector}, DataType),
                      (Type{Vector{Int}}, Type{Vector{T}} where T), (Type{Vector{Int}}, Type{<:AbstractVector})]
        @test (a, b, BC.disjoint(a, b), BC.disjoint(b, a)) == (a, b, false, false)
    end
end
end
end

# T1: what is not in the tables of the plan (3.1 to 3.3) is refused. Generated from what this Julia has: each builtin and intrinsic function,
# each type of node, each kind of `Expr`. The lists here are literals, written from the plan and not from the kernel.

using Test

const LISTED_BUILTINS = Any[===, isa, <:, typeof, nfields, Core.ifelse, typeassert, tuple, getfield, setfield!, isdefined, Core.apply_type,
    fieldtype, Core.sizeof, Core.bitsizeof, getglobal, throw, Core.donotdelete, Core.compilerbarrier, Core._apply_iterate]

const LISTED_INTRINSICS = Symbol[
    :add_int, :sub_int, :mul_int, :neg_int, :not_int, :and_int, :or_int, :xor_int, :shl_int, :lshr_int, :ashr_int, :eq_int, :ne_int, :slt_int, :sle_int,
    :ult_int, :ule_int, :flipsign_int, :bswap_int, :ctpop_int, :ctlz_int, :cttz_int, :checked_sadd_int, :checked_uadd_int, :checked_ssub_int,
    :checked_usub_int, :checked_smul_int, :checked_umul_int, :checked_sdiv_int, :checked_udiv_int, :checked_srem_int, :checked_urem_int,
    :sdiv_int, :udiv_int, :srem_int, :urem_int,
    :add_float, :sub_float, :mul_float, :div_float, :neg_float, :abs_float, :copysign_float, :fma_float, :muladd_float, :max_float, :min_float,
    :eq_float, :ne_float, :lt_float, :le_float, :fpiseq, :ceil_llvm, :floor_llvm, :trunc_llvm, :rint_llvm, :sqrt_llvm,
    :sitofp, :uitofp, :fptosi, :fptoui, :fptrunc, :fpext, :trunc_int, :sext_int, :zext_int, :bitcast]

const LISTED_NODES = Any[Nothing, Core.GotoNode, Core.GotoIfNot, Core.ReturnNode, Core.PhiNode, Core.PiNode, Core.PhiCNode, Core.UpsilonNode,
    Core.SSAValue, Core.Argument, Core.EnterNode, GlobalRef, Expr]

const LISTED_HEADS = Symbol[:call, :new, :splatnew, :static_parameter, :leave, :pop_exception, :throw_undef_if_not, :the_exception, :boundscheck,
    :meta, :code_coverage_effect, :loopinfo]

all_builtins() = unique!(Any[getglobal(M, n) for M in (Core, Base) for n in names(M; all=true)
    if isdefined(M, n) && getglobal(M, n) isa Core.Builtin && !(getglobal(M, n) isa Core.IntrinsicFunction)])
# another way to find them: each has a type of its own
number_of_builtins() = count(n -> (t = isdefined(Core, n) ? getglobal(Core, n) : nothing; t isa DataType && t <: Core.Builtin && t !== Core.Builtin &&
    t !== Core.IntrinsicFunction && isconcretetype(t)), unique!(Symbol[n for n in names(Core; all=true)]))
all_intrinsics() = Symbol[n for n in names(Core.Intrinsics; all=true)
    if isdefined(Core.Intrinsics, n) && getglobal(Core.Intrinsics, n) isa Core.IntrinsicFunction]

const A = Core.Argument
const CASE_TABLE = Ref{Any}(nothing)

"What does the kernel say about the statement `idx` in this body? A `Refusal`, or a `Vector` of tickets"
function ask(stmts::Vector{Any}, types::Vector{Any}, argtypes::Vector{Any}=Any[]; idx::Int=length(stmts), flags=nothing, mi=nothing)
    BC = BorrowCoreTest.CORE[]
    fn = small_fn(stmts, types; argtypes, flags)
    mi === nothing || (fn = invokelatest(BC.KFn, invokelatest(BC.FnKey, mi), 1, fn.ir))
    return invokelatest() do
        K = BC.Kernel(Base.get_world_counter(), CASE_TABLE[] === nothing ? BC.RowTable() : CASE_TABLE[])
        BC.authorize!(K, fn, idx)
    end
end
is_refused(r) = invokelatest(isa, r, BorrowCoreTest.CORE[].Refusal)

# A call with arguments of these types
const FNTYPE = typeof(identity)
function ask_call(f, argtypes::Vector{Any}, @nospecialize(rt=Any); flags=nothing)
    args = Any[t isa Core.Const ? QuoteNode(t.val) : A(i + 1) for (i, t) in enumerate(argtypes)]
    types = Any[FNTYPE; (t isa Core.Const ? Any : t for t in argtypes)...]
    return ask(Any[Expr(:call, f, args...)], Any[rt], types; flags)
end

struct UserStruct; x::Int; v::Vector{Int}; end
mutable struct UserMutable; x::Int; v::Vector{Int}; end
mutable struct UserAtomic; @atomic x::Int; end
struct UserPointer; p::Ptr{Int}; end
K(x) = Core.Const(x)
"An instance of a constructor that stands in the `struct`"
constructor(T::DataType) = Base.Compiler.specialize_method(only(Iterators.take((m for m in methods(T) if Base.uncompressed_ir(m).slotnames[1] === Symbol("#ctor-self#")), 1)), Tuple{Core.TypeEgal{T},Any[Any for _ in 2:0]...}, Core.svec())

# Listed functions with arguments that do not meet the conditions
wrong_builtin_calls() = Any[
    (===, Any[Int]), (===, Any[Int, Int, Int]), (isa, Any[Int]), (typeof, Any[]), (typeof, Any[Int, Int]), (nfields, Any[]),
    (Core.ifelse, Any[Any, Int, Int]), (Core.ifelse, Any[Int, Int, Int]), (Core.ifelse, Any[Bool, Int]),
    (typeassert, Any[Any]), (typeassert, Any[Any, K(Int), Int]),
    # getfield: Base's mutable types, pointers, types that are not concrete, no check, an order
    (getfield, Any[Vector{Int}, K(:ref)]), (getfield, Any[Vector{Int}, K(:size)]), (getfield, Any[Matrix{Int}, K(1)]), (getfield, Any[Memory{Int}, K(:length)]),
    (getfield, Any[Memory{Int}, K(:ptr)]), (getfield, Any[MemoryRef{Int}, K(:mem)]), (getfield, Any[Module, K(:x)]), (getfield, Any[K(Base), K(:DEPOT_PATH)]),
    (getfield, Any[Task, K(:result)]), (getfield, Any[Dict{Int,Int}, K(:count)]), (getfield, Any[IOBuffer, K(:data)]), (getfield, Any[ReentrantLock, K(:locked_by)]),
    (getfield, Any[SubArray{Int,1,Vector{Int},Tuple{UnitRange{Int}},true}, K(:parent)]), (getfield, Any[SubString{String}, K(:string)]),
    (getfield, Any[DataType, K(:name)]), (getfield, Any[Any, K(:x)]), (getfield, Any[Tuple{Int,Int}, Int, K(false)]), (getfield, Any[Tuple{Int,Int}, Int, Bool]),
    (getfield, Any[UserMutable, Symbol]), (getfield, Any[UserMutable, Int]), (getfield, Any[UserPointer, K(:p)]), (getfield, Any[UserAtomic, K(:x)]),
    (getfield, Any[UserAtomic, K(:x), K(:monotonic)]), (getfield, Any[UserMutable, K(:x), K(:not_atomic)]), (getfield, Any[UserMutable, K(:x), K(:not_atomic), K(false)]),
    (getfield, Any[UserMutable]), (getfield, Any[Union{UserMutable,Vector{Int}}, K(1)]), (getfield, Any[Vector, K(:ref)]), (getfield, Any[Base.Threads.Atomic{Int}, K(:value)]),
    # setfield!
    (setfield!, Any[Vector{Int}, K(:size), Tuple{Int}]), (setfield!, Any[Vector{Int}, K(:ref), MemoryRef{Int}]), (setfield!, Any[UserStruct, K(:x), Int]),
    (setfield!, Any[Tuple{Int}, K(1), Int]), (setfield!, Any[UserMutable, Symbol, Int]), (setfield!, Any[UserMutable, K(:x)]), (setfield!, Any[Any, K(:x), Int]),
    (setfield!, Any[UserMutable, K(:x), Int, K(:monotonic)]), (setfield!, Any[UserAtomic, K(:x), Int]), (setfield!, Any[UserAtomic, K(:x), Int, K(:monotonic)]),
    (setfield!, Any[Task, K(:sticky), Bool]), (setfield!, Any[Dict{Int,Int}, K(:count), Int]), (setfield!, Any[IOBuffer, K(:size), Int]), (setfield!, Any[Module, K(:x), Int]),
    (setfield!, Any[Base.Threads.Atomic{Int}, K(:value), Int]),
    (isdefined, Any[Module, K(:x)]), (isdefined, Any[K(Base), K(:x)]), (isdefined, Any[Any, K(:x)]), (isdefined, Any[UserMutable, Symbol]), (isdefined, Any[UserMutable]),
    (Core.apply_type, Any[K(Vector), DataType]), (Core.apply_type, Any[Any]), (fieldtype, Any[DataType, Symbol]),
    (Core.sizeof, Any[Vector{Int}]), (Core.sizeof, Any[Memory{Int}]), (Core.sizeof, Any[Any]), (Core.bitsizeof, Any[Vector{Int}]), (Core.bitsizeof, Any[Any]),
    (getglobal, Any[Module, K(:x)]), (getglobal, Any[K(Base), Symbol]), (getglobal, Any[K(Base), K(:DEPOT_PATH), K(:monotonic)]), (getglobal, Any[K(Base), K(:no_such_name)]),
    (Core.compilerbarrier, Any[Symbol, Int]), (Core.compilerbarrier, Any[K(:type)]),
    (throw, Any[]), (throw, Any[Int, Int]),
    (Core._apply_iterate, Any[K(iterate), K(tuple), Vector{Int}]), (Core._apply_iterate, Any[K(iterate), K(tuple), Tuple{Vararg{Int}}]),
    (Core._apply_iterate, Any[K(first), K(tuple), Tuple{Int}]), (Core._apply_iterate, Any[Any, K(tuple), Tuple{Int}]), (Core._apply_iterate, Any[K(iterate)]),
    (Core._apply_iterate, Any[K(iterate), K(Core.memorynew), Tuple{Type{Memory{Int}},Int}]), (Core._apply_iterate, Any[K(iterate), Any, Tuple{Int}])]

wrong_intrinsic_calls() = Any[
    ((f, Any[T, d]) for f in (:sdiv_int, :udiv_int, :srem_int, :urem_int) for (T, d) in ((Int, Int), (Int, K(0)), (Int, K(-1)), (Int8, K(Int8(-1))), (Float64, K(2.0))))...,
    (:add_int, Any[Int, Int32]), (:add_int, Any[Float64, Float64]), (:add_int, Any[Int]), (:add_int, Any[Int, Int, Int]), (:add_int, Any[Union{Int,Int32}, Int]),
    (:add_float, Any[Int, Int]), (:add_float, Any[Float64, Float32]), (:sqrt_llvm, Any[Int]), (:fma_float, Any[Float64, Float64]),
    (:bitcast, Any[K(Bool), UInt8]), (:bitcast, Any[K(Ptr{Int}), UInt]), (:bitcast, Any[K(UInt), Ptr{Int}]), (:bitcast, Any[DataType, Int]), (:bitcast, Any[K(Int), Float32]),
    (:bitcast, Any[K(UserStruct), Int]), (:trunc_int, Any[K(Int64), Int32]), (:trunc_int, Any[DataType, Int]), (:sext_int, Any[K(Int8), Int64]), (:zext_int, Any[K(Int8), Int64]),
    (:sitofp, Any[K(Int), Int]), (:fptosi, Any[K(Float64), Float64]), (:fpext, Any[K(Float32), Float64]), (:fptrunc, Any[K(Float64), Float32]),
    (:trunc_int, Any[K(Ptr{Int}), Int])]

macro_scope_enter() = Core.EnterNode(0, Core.SSAValue(1))
const NOT_CONSTANT = 1
global not_constant::Int = 2

# Listed statements that do not meet the conditions
wrong_statements() = Any[
    ("condition that is not a Bool", Any[Core.GotoIfNot(A(2), 1)], Any[Any], Any[FNTYPE, Any]),
    ("condition of a union type", Any[Core.GotoIfNot(A(2), 1)], Any[Any], Any[FNTYPE, Union{Bool,Missing}]),
    ("handler with a scope", Any[Core.EnterNode(0, A(2))], Any[Any], Any[FNTYPE, Any]),
    ("a global that is not constant", Any[GlobalRef(@__MODULE__, :not_constant)], Any[Int], Any[FNTYPE]),
    ("a global that does not exist", Any[GlobalRef(@__MODULE__, :there_is_no_such_name)], Any[Any], Any[FNTYPE]),
    ("loop information that is not known", Any[Expr(:loopinfo, :whatever)], Any[Nothing], Any[FNTYPE]),
    ("ivdep", Any[Expr(:loopinfo, Symbol("julia.simdloop"), Symbol("julia.ivdep"))], Any[Nothing], Any[FNTYPE]),
    ("a promise", Any[Expr(:meta, Expr(:purity, true, true, true, true, true, true, true, true, true, true, true))], Any[Nothing], Any[FNTYPE]),
    ("a promise as a statement", Any[Expr(:purity)], Any[Nothing], Any[FNTYPE]),
    ("the exception is returned", Any[Expr(:the_exception), Core.PiNode(Core.SSAValue(1), Any), Core.ReturnNode(Core.SSAValue(2))], Any[Any, Any, Union{}], Any[FNTYPE]),
    ("new without a known type", Any[Expr(:new, A(2), 1)], Any[Any], Any[FNTYPE, DataType]),
    ("new of a type of Base", Any[Expr(:new, UnitRange{Int}, 5, 1)], Any[UnitRange{Int}], Any[FNTYPE]),
    ("new of an array", Any[Expr(:new, Vector{Int}, A(2), A(3))], Any[Vector{Int}], Any[FNTYPE, MemoryRef{Int}, Tuple{Int}]),
    ("new of a type with a pointer", Any[Expr(:new, UserPointer, A(2))], Any[UserPointer], Any[FNTYPE, Ptr{Int}]),
    ("new with a missing field of plain data", Any[Expr(:new, UserMutable)], Any[UserMutable], Any[FNTYPE]),
    ("new of a DataType", Any[Expr(:new, DataType)], Any[DataType], Any[FNTYPE]),
    ("a literal that is not accepted", Any[Core.PiNode(QuoteNode(Core.SlotNumber(1)), Any)], Any[Any], Any[FNTYPE])]

function test_default_no()
    failed = String[]
    must(r, what) = is_refused(r) || push!(failed, what)
    # functions
    builtins, intrinsics = all_builtins(), all_intrinsics()
    generic = Any[Any, Int, Vector{Int}, Ptr{Int}, Module]
    for f in builtins
        any(g -> g === f, LISTED_BUILTINS) && continue
        for n in 0:5, T in generic
            must(ask_call(f, Any[T for _ in 1:n]), "$f with $n arguments of type $T")
        end
    end
    for name in intrinsics
        f = GlobalRef(Core.Intrinsics, name)
        listed = name in LISTED_INTRINSICS
        for n in 0:5, T in generic
            listed && T === Int && continue
            must(ask_call(f, Any[T for _ in 1:n]), "$name with $n arguments of type $T")
        end
    end
    for (f, ts) in wrong_builtin_calls()
        must(ask_call(f, ts), "$f with $ts")
    end
    for (name, ts) in wrong_intrinsic_calls()
        must(ask_call(GlobalRef(Core.Intrinsics, name), ts), "$name with $ts")
    end
    # any call with `@inbounds`
    must(ask_call(GlobalRef(Core, :typeof), Any[Int]; flags=UInt32[Base.Compiler.IR_FLAG_INBOUNDS]), "typeof with @inbounds")
    # a function that is not known, and one that is not a function
    must(ask(Any[Expr(:call, A(2), 1)], Any[Any], Any[FNTYPE, Any]), "a call of a value that is not known")
    must(ask(Any[Expr(:call, A(2), 1)], Any[Any], Any[FNTYPE, Function]), "a call of a function that is not known")
    must(ask(Any[Expr(:call)], Any[Any], Any[FNTYPE]), "a call of nothing")
    # nodes
    nodes = Any[QuoteNode(:x), LineNumberNode(1), Core.SlotNumber(1), Core.NewvarNode(Core.SlotNumber(1)), 1, "text", :symbol, Int, Base, sin, [1],
        first(methods(sin)), Base.method_instance(sin, (Float64,)), UserMutable(1, [1]), Base.uncompressed_ir(first(methods(test_default_no))), (1, 2), missing,
        Core.Const(1), Core.InterConditional(2, Int, Int), Core.PartialStruct(Base.Compiler.fallback_lattice, Tuple{Int}, Any[Core.Const(1)]),
        Base.uncompressed_ir(first(methods(test_default_no))).debuginfo, (sin(1.0); Base.method_instance(sin, (Float64,)).cache)]
    for x in nodes
        any(T -> x isa T, LISTED_NODES) && error("test: listed node")
        must(ask(Any[x], Any[Any], Any[FNTYPE]), "the statement $(typeof(x))")
    end
    covered = Set{Any}(typeof(x) for x in nodes)
    kinds = Any[getglobal(Core.IR, n) for n in names(Core.IR) if isdefined(Core.IR, n) && getglobal(Core.IR, n) isa DataType]
    # kinds of expressions
    heads = union(collect(Symbol, keys(Base.Compiler.VALID_EXPR_HEADS)), [:unheard_of, :block, :body, :inbounds, :foreignglobal, :latestworld, :invoke_modify, :purity,
        :global, :const, :method, :opaque_closure_method, :unnecessary, :lambda, Symbol("="), :error, :incomplete, :toplevel, :return, :gc_transition])
    for h in heads
        h in LISTED_HEADS && continue
        for args in (Any[], Any[1], Any[A(2)], Any[A(2), A(2)], Any[A(2), 1, 2])
            must(ask(Any[Expr(h, args...)], Any[Any], Any[FNTYPE, Any]), "Expr(:$h) with $(length(args)) arguments")
        end
    end
    for (what, stmts, types, argtypes) in wrong_statements()
        # the statement that is not allowed is one of them
        rs = Any[ask(stmts, types, argtypes; idx) for idx in eachindex(stmts)]
        any(is_refused, rs) || push!(failed, what)
    end
    return (; failed, builtins, intrinsics, kinds, covered, heads)
end

@testset "T1: the default is no" begin
    r = test_default_no()
    @test r.failed == String[]
    # nothing was forgotten
    @test length(r.builtins) == number_of_builtins()
    @test length(r.intrinsics) == Int(Base.Compiler.N_IFUNC)
    @test issubset(LISTED_BUILTINS, r.builtins)
    @test issubset(LISTED_INTRINSICS, r.intrinsics)
    @test issubset(LISTED_HEADS, r.heads)
    @test setdiff(nameof.(r.kinds), nameof.(LISTED_NODES), nameof.(r.covered)) == Symbol[]
end

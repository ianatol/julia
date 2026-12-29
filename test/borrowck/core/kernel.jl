# Tests of the kernel (tables.jl, kinds.jl, gate.jl):
#
#     julia test/borrowck/core/kernel.jl
#
# T1 (from default_no.jl), T2 (for each condition a statement or program that breaks only this one, next to one that is right), T5 (promises and unused calls),
# the functions that the compiler knows, the programs of stage 1, and the limits. mutants.jl changes the kernel, one condition at a time, and prints the changes
# that no test here notices.

using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    include("corpus/rows1.jl")
    include("corpus/corpus.jl")
    include("corpus/history.jl")
    include("corpus/progs.jl")
    include("corpus/examples.jl")
    load_core()
end
include("default_no.jl")
# mutants.jl runs this file hundreds of times in one process. It leaves out the few tests after which nearly everything has to be compiled again, or that make thousands of
# methods; a change that survives is tried with the whole file, in a process of its own
const FOR_MUTANTS = haskey(ENV, "KERNEL_MUTANTS")

@testset "T1 with rows" begin
    # nothing changes if there are rows
    CASE_TABLE[] = stage1_table()
    @test test_default_no().failed == []
    CASE_TABLE[] = nothing
end

# The table of stage 1, or the same with other rows
function kernel_table(; change=identity)
    t = stage1_table()
    return change === identity ? t : BorrowCoreTest.CORE[].RowTable(change(t.rows), t.makers, t.needs)
end
# The same with one field of one row changed
change_row(id::Int; with...) = kernel_table(; change=rows -> [r.id == id ? typeof(r)((get(with, f, getfield(r, f)) for f in fieldnames(typeof(r)))...) : r for r in rows])

phrase_of(r) = is_refused(r) ? r.phrase : nothing

# What the kernel says about a program: the phrases of all refusals
verdict(source::String, call::String; table=kernel_table()) = sort!(unique!(Symbol[x[3].phrase for x in gate(source, call; table).refusals]))
function gate(source::String, call::String; table=kernel_table())
    r = run_check(load_case(Case("kernel", :may, 1, call, Symbol[], "", source)), table; upto=:gate)
    r.status === :error && error(r.text)
    return r
end

##################
# Statements: T2 #
##################

struct UserInner; p::UserPointer; end
struct UserEmpty; end
struct UserMaybe; p::Union{Nothing,Ptr{Int}}; end
mutable struct UserMaybeMutable; x::Int; p::Union{Ptr{Int},Nothing}; end
mutable struct UserCounter; n::Int; end
mutable struct UserFixed; const n::Int; end
global a_flag::Bool = true
mutable struct UserToken; end
mutable struct UserLater; x::Int; v::Vector{Int}; UserLater(x) = new(x); end
mutable struct UserLatePlain; v::Vector{Int}; x::Int; UserLatePlain(v) = new(v); end
struct UserPoint; x::Int; y::Float64; end
struct UserUnset; s::String; UserUnset() = new(); end
struct UserText; s::String; end
struct UserTypeField; t::Type{Int}; end
primitive type UserBits 8 end
abstract type UserAbstract end
@enum UserEnum red green
const POINT = UserPoint(1, 2.0)
const VECTOR = [1]
const BAD_RANGE = eval(Expr(:new, UnitRange{Int}, 5, -7))
const BAD_ONETO = eval(Expr(:new, Base.OneTo{Int}, -5))
const BAD_STEPS = eval(Expr(:new, StepRange{Int,Int}, 1, 2, 4))
const NO_STEP = eval(Expr(:new, StepRange{Int,Int}, 1, 0, 1))

const RIGHT_CALLS = Any[
    (===, Any[Any, Int]), (isa, Any[Any, K(Int)]), (<:, Any[K(Int), DataType]), (typeof, Any[Any]), (nfields, Any[Any]), (Core.ifelse, Any[Bool, Int, Any]),
    (typeassert, Any[Any, K(Int)]), (tuple, Any[]), (tuple, Any[Any, Int]), (throw, Any[Any]), (Core.donotdelete, Any[Any]), (Core.compilerbarrier, Any[K(:type), Any]),
    (getfield, Any[UserStruct, K(:x)]), (getfield, Any[UserStruct, K(2)]), (getfield, Any[UserStruct, Int]), (getfield, Any[UserStruct, Symbol]), (getfield, Any[UserMutable, K(:v)]), (getfield, Any[UserMutable, K(1)]),
    (getfield, Any[Tuple{Int,Int}, Int]), (getfield, Any[Tuple{Int,Int}, Int, K(true)]), (getfield, Any[@NamedTuple{a::Int}, K(:a)]), (getfield, Any[UnitRange{Int}, K(:start)]),
    (getfield, Any[Base.RefValue{Int}, K(:x)]), (getfield, Any[Core.Box, K(:contents)]), (getfield, Any[Union{UserStruct,UserMutable}, K(:x)]),
    (setfield!, Any[UserMutable, K(:x), Any]), (setfield!, Any[Base.RefValue{Int}, K(:x), Int]), (setfield!, Any[Core.Box, K(:contents), Any]),
    (isdefined, Any[UserMutable, K(:v)]), (Core.sizeof, Any[K(Int)]), (Core.sizeof, Any[Int]), (getglobal, Any[K(@__MODULE__), K(:POINT)]), (getglobal, Any[K(@__MODULE__), K(:VECTOR)]),
    (Core._apply_iterate, Any[K(iterate), K(tuple), Tuple{Int,Any}]), (Core._apply_iterate, Any[K(iterate), K(getfield), Tuple{UserStruct}, K((1,))])]
const RIGHT_TYPE_CALLS = Any[(Core.apply_type, Any[K(Vector), K(Int)], K(Vector{Int})), (fieldtype, Any[K(UserStruct), K(:x)], K(Int))]
const RIGHT_INTRINSICS = Any[(:neg_int, Any[Int8]), (:bswap_int, Any[Int32]), (:add_int, Any[UInt8, UInt8]), (:checked_sdiv_int, Any[Int, Int]), (:not_int, Any[Bool]), (:and_int, Any[Bool, Bool]), (:eq_int, Any[Int, Int]),
    (:shl_int, Any[Int, UInt8]), (:sdiv_int, Any[Int, K(2)]), (:urem_int, Any[UInt, K(UInt(3))]), (:neg_float, Any[Float16]), (:add_float, Any[Float64, Float64]), (:fma_float, Any[Float32, Float32, Float32]),
    (:sitofp, Any[K(Float32), Int]), (:uitofp, Any[K(Float64), UInt]), (:fptosi, Any[K(Int), Float64]), (:fptoui, Any[K(UInt8), Float64]), (:fptrunc, Any[K(Float32), Float64]), (:fpext, Any[K(Float64), Float32]),
    (:trunc_int, Any[K(Int8), Int]), (:sext_int, Any[K(Int), Int8]), (:zext_int, Any[K(Int), Bool]), (:zext_int, Any[K(UInt), Char === UInt32 ? Char : UInt32]), (:bitcast, Any[K(UInt), Float64]),
    (:bitcast, Any[K(UInt8), Bool]), (:bitcast, Any[K(Char), UInt32]), (:bitcast, Any[K(UInt32), Char])]
# besides those of default_no.jl
const MORE_WRONG_CALLS = Any[
    (getfield, Any[UserMutable, K(:zz)]), (getfield, Any[UserMaybe, K(:p)]), (getfield, Any[UserMaybeMutable, K(:x)]), (getfield, Any[UserMutable, K(3)]), (getfield, Any[UserMutable, K(0)]), (getfield, Any[UserInner, K(:p)]), (getfield, Any[UserStruct, Any]), (getfield, Any[UserStruct, K("x")]),
    (getfield, Any[UnionAll, K(:body)]), (getfield, Any[Base.RefValue{Int}, Symbol]), (getfield, Any[Union{UserStruct,Module}, K(:x)]), (getfield, Any[UserAbstract, K(:x)]), (getfield, Any[UserStruct, K(:x), Int]),
    (getfield, Any[Core.TypeName, K(:name)]), (getfield, Any[Tuple{Int,Int}, Any]), (setfield!, Any[@NamedTuple{a::Int}, K(:a), Int]), (setfield!, Any[UserMutable, K(:x), Int, Any]),
    (setfield!, Any[Union{UserMutable,UserStruct}, K(:x), Int]), (setfield!, Any[UserStruct, K(:v), Vector{Int}]), (setfield!, Any[UnitRange{Int}, K(:stop), Int]), (isdefined, Any[UserMutable, K("x")]), (Core.sizeof, Any[String]),
    (Core.apply_type, Any[K(Vector), K(Int)]), (Core._apply_iterate, Any[K(iterate), K(getfield), Tuple{UserStruct}, K((1, false))]), (Core.compilerbarrier, Any[K(1), Any]),
    (getglobal, Any[K(1), K(:x)]), (getglobal, Any[K(@__MODULE__), K(:not_constant)]), (getglobal, Any[K(@__MODULE__), K(:BAD_RANGE)]), (getglobal, Any[Module, K(:x)]), (typeof, Any[K(Base)]), (tuple, Any[K(red)])]
const MORE_WRONG_INTRINSICS = Any[(:add_int, Any[Bool, Bool]), (:neg_int, Any[Bool]), (:shl_int, Any[Bool, Int]), (:and_int, Any[Float64, Float64]), (:sdiv_int, Any[Int, Int]), (:sdiv_int, Any[Int, K(0)]), (:srem_int, Any[Int, K(-1)]), (:add_int, Any[Union{Int8,Int16}, Union{Int8,Int16}]), (:and_int, Any[Char, Char]), (:shl_int, Any[Int, Float64]), (:shl_int, Any[Int, Union{Int8,Int16}]), (:shl_int, Any[Float64, Int]),
    (:sdiv_int, Any[Int]), (:add_int, Any[UserBits, UserBits]), (:add_int, Any[Ptr{Int}, Ptr{Int}]), (:bitcast, Any[K(Char), Int32]), (:bitcast, Any[K(Int32), Char]), (:bitcast, Any[K(UserBits), Int8]),
    (:bitcast, Any[K(Int8), UserBits]), (:bitcast, Any[K(Int), Union{Int,UInt}]), (:bitcast, Any[K(Union{Int,UInt}), Int]), (:trunc_int, Any[K(Int8), Union{Int,UInt}]), (:sitofp, Any[K(Float64), Float64]), (:fptosi, Any[K(Int), Int]),
    (:fpext, Any[K(Float64), Int]), (:zext_int, Any[K(Int), Char]), (:sitofp, Any[K(Float64), Int, Int]), (:fptosi, Any[K(Bool), Float64]), (:sitofp, Any[K(Int), Int]), (:fptrunc, Any[K(Float32), Float32]), (:fpext, Any[K(Float64), Float64]),
    (:sext_int, Any[K(Int8), Int8]), (:trunc_int, Any[K(Int8), Int8]), (:add_float, Any[Union{Float32,Float64}, Union{Float32,Float64}]), (:sub_int, Any[Int, UInt]), (:sdiv_int, Any[Int, K(Int8(3))]), (:neg_float, Any[Float64, Float64])]

const LITERALS = Any[1, 0x1, 1.5, true, 'c', "text", :symbol, nothing, missing, Int, Vector, sin, (1, :a), (a=1,), 1 => "x", UserEmpty(), POINT, UserText("a"), 1:3, 3:2, Base.OneTo(3), 1:2:5, IndexLinear(), VECTOR]
const WRONG_LITERALS = Any[red, Base, BAD_RANGE, BAD_ONETO, BAD_STEPS, NO_STEP, (1, BAD_RANGE), UserToken(), UserFixed(1), UserUnset(), 1.0 + 2.0im, Int8(1):Int8(2), reinterpret(UserBits, 0x01), reinterpret(UserBits, 0x00), (Base,)]

const ENTER = Core.EnterNode(0)
const S = Core.SSAValue
# (statements, types, argument types)
const RIGHT_STATEMENTS = Any[
    (Any[nothing], Any[Nothing], Any[FNTYPE]), (Any[Core.GotoIfNot(A(2), 1)], Any[Any], Any[FNTYPE, Bool]), (Any[Core.GotoNode(1)], Any[Any], Any[FNTYPE]), (Any[A(2)], Any[Any], Any[FNTYPE, Any]),
    (Any[ENTER, Expr(:leave, S(1), nothing), Expr(:pop_exception, S(1))], Any[Any, Any, Any], Any[FNTYPE]), (Any[Core.UpsilonNode()], Any[Any], Any[FNTYPE]), (Any[Core.UpsilonNode(1), Core.PhiCNode(Any[S(1)])], Any[Any, Any], Any[FNTYPE]),
    (Any[Core.PhiNode(Int32[1, 2], Vector{Any}(undef, 2))], Any[Any], Any[FNTYPE]), (Any[Core.PhiNode(Int32[1], Any[A(1)])], Any[Any], Any[FNTYPE]), (Any[Core.ReturnNode()], Any[Union{}], Any[FNTYPE]),
    (Any[Expr(:throw_undef_if_not, :x, A(2))], Any[Any], Any[FNTYPE, Bool]), (Any[Expr(:static_parameter, 1)], Any[Any], Any[FNTYPE]), (Any[Expr(:boundscheck)], Any[Bool], Any[FNTYPE]), (Any[Expr(:boundscheck, true)], Any[Bool], Any[FNTYPE]),
    (Any[Expr(:boundscheck), Expr(:call, getfield, A(2), 1, S(1))], Any[Bool, Int], Any[FNTYPE, Tuple{Int}]), (Any[Expr(:meta, :inline)], Any[Nothing], Any[FNTYPE]), (Any[Expr(:code_coverage_effect)], Any[Nothing], Any[FNTYPE]),
    (Any[Expr(:loopinfo, Symbol("julia.simdloop"), nothing)], Any[Nothing], Any[FNTYPE]), (Any[Expr(:loopinfo, Symbol("julia.simdloop"))], Any[Nothing], Any[FNTYPE]),
    (Any[Expr(:the_exception), Expr(:call, isa, S(1), ErrorException), Expr(:call, typeof, S(1))], Any[Any, Bool, DataType], Any[FNTYPE]), (Any[GlobalRef(@__MODULE__, :POINT)], Any[UserPoint], Any[FNTYPE]), (Any[GlobalRef(Base, :add_int)], Any[Any], Any[FNTYPE]),
    # new objects
    (Any[Expr(:new, UserStruct, 1, A(2))], Any[UserStruct], Any[FNTYPE, Vector{Int}]), (Any[Expr(:new, A(2), 1, A(3))], Any[UserStruct], Any[FNTYPE, Core.TypeEgal{UserStruct}, Vector{Int}]), (Any[Expr(:new, UserMutable, 1, A(2))], Any[UserMutable], Any[FNTYPE, Vector{Int}]),
    (Any[Expr(:new, UserLater, 1)], Any[UserLater], Any[FNTYPE]), (Any[Expr(:new, UserAtomic, 1)], Any[UserAtomic], Any[FNTYPE]), (Any[Expr(:new, Tuple{Int,Int}, 1, 2)], Any[Tuple{Int,Int}], Any[FNTYPE]), (Any[Expr(:new, IndexLinear)], Any[IndexLinear], Any[FNTYPE]),
    (Any[Expr(:new, UserToken)], Any[UserToken], Any[FNTYPE]), (Any[Expr(:splatnew, UserPoint, A(2))], Any[UserPoint], Any[FNTYPE, Tuple{Int,Float64}])]
# (phrase, statements, types, argument types): the last statement is refused
const MORE_WRONG_STATEMENTS = Any[
    (:new, Any[Expr(:new, A(2), 1, A(3))], Any[UserStruct], Any[FNTYPE, Type{UserStruct}, Vector{Int}]), (:not_concrete, Any[Expr(:new, UserTypeField, A(2))], Any[UserTypeField], Any[FNTYPE, Type{Int}]),
    (:operand, Any[Core.GotoIfNot(QuoteNode(red), 1)], Any[Any], Any[FNTYPE]), (:form, Any[Core.GotoIfNot(QuoteNode(1), 1)], Any[Any], Any[FNTYPE]), (:operand, Any[Core.ReturnNode(QuoteNode(Base))], Any[Any], Any[FNTYPE]),
    (:operand, Any[Core.UpsilonNode(QuoteNode(red))], Any[Any], Any[FNTYPE]), (:operand, Any[Core.PhiNode(Int32[1], Any[QuoteNode(red)])], Any[Any], Any[FNTYPE]), (:operand, Any[Core.PhiCNode(Any[QuoteNode(red)])], Any[Any], Any[FNTYPE]),
    (:operand, Any[Core.PiNode(Core.PiNode(A(2), Vector{Int}), Any)], Any[Any], Any[FNTYPE, Any]), (:operand, Any[Expr(:call, typeof, Expr(:boundscheck))], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:leave, A(2))], Any[Any], Any[FNTYPE, Any]),
    (:form, Any[nothing, Expr(:pop_exception, S(1))], Any[Any, Any], Any[FNTYPE]), (:form, Any[Expr(:throw_undef_if_not, :x, A(2))], Any[Any], Any[FNTYPE, Any]), (:form, Any[Expr(:throw_undef_if_not, :x)], Any[Any], Any[FNTYPE]),
    (:form, Any[Expr(:throw_undef_if_not, :x, GlobalRef(@__MODULE__, :no_such_name))], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:throw_undef_if_not, :x, GlobalRef(@__MODULE__, :a_flag))], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:boundscheck, false)], Any[Bool], Any[FNTYPE]), (:form, Any[Expr(:boundscheck, true, true)], Any[Bool], Any[FNTYPE]),
    (:form, Any[Expr(:meta, :purity)], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:loopinfo)], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:loopinfo, Symbol("julia.simdloop"), nothing, 1)], Any[Any], Any[FNTYPE]), (:form, Any[Expr(:call)], Any[Any], Any[FNTYPE]),
    (:global, Any[GlobalRef(@__MODULE__, :BAD_RANGE)], Any[Any], Any[FNTYPE]), (:global, Any[Expr(:call, typeof, GlobalRef(@__MODULE__, :not_constant))], Any[Any], Any[FNTYPE]),
    # new objects
    (:new, Any[Expr(:new)], Any[Any], Any[FNTYPE]), (:operand, Any[Expr(:new, UserPoint, QuoteNode(red), 1.0)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, UserMutable, 1)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, UserLatePlain, A(2))], Any[Any], Any[FNTYPE, Vector{Int}]),
    (:new, Any[Expr(:new, UserPoint, 1, 2.0, 3)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Tuple{Vector{Int}})], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Tuple{Vararg{Int}}, 1)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, UserAbstract)], Any[Any], Any[FNTYPE]),
    (:new, Any[Expr(:new, UserInner, A(2))], Any[Any], Any[FNTYPE, UserPointer]), (:new, Any[Expr(:new, UserBits)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Int)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, String)], Any[Any], Any[FNTYPE]),
    (:new, Any[Expr(:new, Symbol)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Module)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Core.SimpleVector)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Core.Box, 1)], Any[Any], Any[FNTYPE]),
    (:new, Any[Expr(:new, QuoteNode(1))], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Base.RefValue{Int})], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Base.Compiler.NewvarNode, 1)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:new, Base.Compiler.StmtRange, 1, 2)], Any[Any], Any[FNTYPE]),
    (:new, Any[Expr(:splatnew, UserPoint, A(2))], Any[Any], Any[FNTYPE, Tuple{Int,Vararg{Float64}}]), (:new, Any[Expr(:splatnew, UserPoint, A(2))], Any[Any], Any[FNTYPE, Tuple{Int}]), (:new, Any[Expr(:splatnew, UserPoint, A(2))], Any[Any], Any[FNTYPE, UserPoint]),
    (:new, Any[Expr(:splatnew, UserPoint)], Any[Any], Any[FNTYPE]), (:new, Any[Expr(:splatnew, UserPoint, A(2), A(2))], Any[Any], Any[FNTYPE, Tuple{Int,Float64}]), (:new, Any[Expr(:splatnew, UserPoint, A(2))], Any[Any], Any[FNTYPE, Any])]
const WRONG_EXCEPTIONS = Any[Expr(:call, isa, 1, S(1)), Expr(:call, isa, S(1), S(1)), Expr(:call, tuple, S(1)), Core.ReturnNode(S(1)), Core.PhiNode(Int32[1], Any[S(1)]), Expr(:new, UserText, S(1)), Expr(:call, throw, S(1)), Expr(:call, S(1))]

@testset "T2: statements" begin
    intrinsic(name) = GlobalRef(Core.Intrinsics, name)
    bad = Any[]
    must(ok, what) = ok || push!(bad, what)
    for (f, ts) in RIGHT_CALLS
        must(!is_refused(ask_call(f, ts)), ("refused", f, ts))
    end
    for (f, ts, rt) in RIGHT_TYPE_CALLS
        must(!is_refused(ask_call(f, ts, rt)), ("refused", f, ts))
    end
    for (f, ts) in RIGHT_INTRINSICS
        must(!is_refused(ask_call(intrinsic(f), ts)), ("refused", f, ts))
    end
    for (f, ts) in MORE_WRONG_CALLS
        must(is_refused(ask_call(f, ts)), ("accepted", f, ts))
    end
    # conversions between all kinds of types
    PI, PF = Base.BitInteger, Base.IEEEFloat
    conversions = Any[(:sitofp, PF, PI, (a, b) -> true), (:uitofp, PF, PI, (a, b) -> true), (:fptosi, PI, PF, (a, b) -> true), (:fptoui, PI, PF, (a, b) -> true), (:fptrunc, PF, PF, <), (:fpext, PF, PF, >),
        (:trunc_int, PI, PI, <), (:sext_int, PI, PI, >), (:zext_int, PI, Union{PI,Bool}, >), (:bitcast, Union{PI,PF}, Union{PI,PF,Bool}, ==)]
    samples = Any[Int8, UInt8, Int32, UInt32, Int64, UInt64, Int128, Float16, Float32, Float64, Bool, Char, UserBits, UserEnum, Ptr{Int}, UserPoint, Nothing, UserToken, String]
    for (name, to, from, sizes) in conversions, T in samples, X in samples
        fits = T <: to && X <: from && sizes(sizeof(T), sizeof(X)) || name === :bitcast && (T, X) in ((Char, UInt32), (UInt32, Char))
        must(is_refused(ask_call(intrinsic(name), Any[K(T), X])) == !fits, (fits ? "refused" : "accepted", name, T, X))
    end
    # one argument too many, one too few
    for f in unique(first.(RIGHT_CALLS))
        n = [length(ts) for (g, ts) in RIGHT_CALLS if g === f]
        longest = last(sort([ts for (g, ts) in RIGHT_CALLS if g === f]; by=length))
        f in (tuple, Core.donotdelete, Core._apply_iterate) && continue
        must(phrase_of(ask_call(f, longest[1:minimum(n)-1])) === :builtin, ("accepted: too few arguments", f))
        must(phrase_of(ask_call(f, Any[longest; Int])) === :builtin, ("accepted: too many arguments", f))
    end
    must(phrase_of(ask_call(Core.apply_type, Any[], K(Int))) === :builtin, "accepted: apply_type()")
    must(phrase_of(ask_call(fieldtype, Any[K(UserStruct)], K(Int))) === :builtin, "accepted: fieldtype(T)")
    must(phrase_of(ask_call(fieldtype, Any[K(UserStruct), K(:x), Int], K(Int))) === :builtin, "accepted: fieldtype(T, x, y)")
    # a type that is known up to equality is not the type itself
    must(phrase_of(ask_call(fieldtype, Any[K(UserStruct), K(:x)], Type{Int})) === :builtin, "accepted: fieldtype with the result Type{Int}")
    for T in (Type{Int}, Type, Type{<:Real}, Union{Int,Type{Int}}, Tuple{Type{Int},Int}, Tuple{Vararg{Type}}, Tuple{Tuple{Type{<:Real}}}), f in (typeof, ===, tuple, isa)
        must(phrase_of(ask_call(f, Any[T, K(Int)][1:(f === typeof ? 1 : 2)])) === :not_concrete, ("accepted", f, T))
    end
    for T in (Core.TypeEgal{Int}, DataType, Vector{Type{Int}}, @NamedTuple{a::Type{Int}}, Tuple{DataType,Int}, Tuple{Vector{Type}}, Core.TypeofBottom)
        must(!is_refused(ask_call(===, Any[T, K(Int)])), ("refused", T))
    end
    for (f, ts) in MORE_WRONG_INTRINSICS
        must(phrase_of(ask_call(intrinsic(f), ts)) === :intrinsic, ("accepted", f, ts))
    end
    for (i, (stmts, types, argtypes)) in enumerate(RIGHT_STATEMENTS), idx in eachindex(stmts)
        t = types[idx]
        if Meta.isexpr(stmts[idx], (:new, :splatnew)) && t isa DataType && parentmodule(t) === (@__MODULE__)
            # only a constructor may do this, or no `new` would go past it
            must(phrase_of(ask(stmts, types, argtypes; idx)) === :new, ("accepted outside of the constructors", i, stmts[idx]))
            must(!is_refused(ask(stmts, types, argtypes; idx, mi=constructor(t))), ("refused", i, stmts[idx]))
            must(phrase_of(ask(stmts, types, argtypes; idx, mi=constructor(t === UserText ? UserPoint : UserText))) === :new, ("accepted in the constructor of another type", i, stmts[idx]))
            continue
        end
        must(!is_refused(ask(stmts, types, argtypes; idx)), ("refused", i, stmts[idx]))
    end
    for (i, (phrase, stmts, types, argtypes)) in enumerate(MORE_WRONG_STATEMENTS)
        # also in a constructor
        T = Meta.isexpr(stmts[end], (:new, :splatnew)) && !isempty(stmts[end].args) ? stmts[end].args[1] : nothing
        T isa DataType && parentmodule(T) === (@__MODULE__) && !isabstracttype(T) && !isprimitivetype(T) &&
            must(phrase_of(ask(stmts, types, argtypes; mi=constructor(T))) === phrase, ("not refused with $phrase in a constructor", i, stmts[end]))
        must(phrase_of(ask(stmts, types, argtypes)) === phrase, ("not refused with $phrase", i, stmts[end], phrase_of(ask(stmts, types, argtypes))))
    end
    for use in WRONG_EXCEPTIONS
        must(phrase_of(ask(Any[Expr(:the_exception), use], Any[Any, Any], Any[FNTYPE]; idx=1)) === :form, ("accepted: use of the exception", use))
    end
    for x in LITERALS
        must(!is_refused(ask(Any[Core.PiNode(QuoteNode(x), Any)], Any[Any], Any[FNTYPE])), ("refused: a literal", x))
    end
    for x in WRONG_LITERALS
        must(phrase_of(ask(Any[Core.PiNode(QuoteNode(x), Any)], Any[Any], Any[FNTYPE])) === :operand, ("accepted: a literal", x))
    end
    # `@inbounds` anywhere
    for s in Any[Expr(:call, typeof, 1), Expr(:boundscheck), Expr(:new, UserEmpty)]
        must(phrase_of(ask(Any[s], Any[Any], Any[FNTYPE]; flags=UInt32[Base.Compiler.IR_FLAG_INBOUNDS])) === :bounds, ("accepted with @inbounds", s))
    end
    # functions that the compiler replaces, whatever the arguments
    for f in BorrowCoreTest.CORE[].COMPILER_KNOWS, ts in Any[Any[Any], Any[Int, Int], Any[Any, Any, Any]]
        must(phrase_of(ask_call(f, ts)) === :form, ("accepted", f, ts))
    end
    for f in Any[Core.typename, UnionAll, Tuple, Core.OptimizedGenerics.KeyValue.get, Core.OptimizedGenerics.KeyValue.set, Base.Compiler.return_type]
        must(phrase_of(ask_call(f, Any[Any, Any])) === :form, ("accepted", f))
    end
    # an operand that is not a check
    must(phrase_of(ask(Any[A(2), Expr(:call, getfield, A(3), 1, S(1))], Any[Bool, Any], Any[FNTYPE, Bool, Tuple{Int}])) === :field, "accepted: an unknown check")
    @test bad == []
end

# `M.x` for a module `M` is what `GlobalRef(M, :x)` is, and a module is nowhere else
module KernelModule
const plain, list, inner = 1, [1], Base.Iterators
variable = 1
const wrong = eval(Expr(:new, UnitRange{Int}, 5, -7))
end
@testset "globals of modules" begin
    M, dot = KernelModule, Base.getproperty
    said(stmts, types=Any[Any for _ in stmts], argtypes=Any[FNTYPE]; idx=length(stmts)) = phrase_of(ask(stmts, types, argtypes; idx))
    for f in (dot, getglobal), (x, phrase) in Any[(:plain, nothing), (:list, nothing), (:variable, :global), (:no_such_name, :global), (:wrong, :global)]
        @test said(Any[Expr(:call, f, M, QuoteNode(x))]) === phrase
        @test said(Any[Expr(:call, f, GlobalRef(@__MODULE__, :KernelModule), QuoteNode(x))]) === phrase
        @test said(Any[GlobalRef(M, x)]) === phrase
    end
    @test said(Any[Expr(:call, dot, M, QuoteNode(:plain))]) === nothing
    t = invokelatest(() -> ask(Any[Expr(:call, dot, M, QuoteNode(:plain))], Any[Int], Any[FNTYPE]))
    @test [(x.kind, x.callee) for x in t] == [(0x01, nothing)]
    # the module or the name is not known, or there is another argument
    @test said(Any[Expr(:call, getglobal, A(2), QuoteNode(:plain))], Any[Any], Any[FNTYPE, Module]) === :global
    @test said(Any[Expr(:call, dot, A(2), QuoteNode(:plain))], Any[Any], Any[FNTYPE, Any]) === :not_concrete
    # (this is a call of a body like others. In it, `getglobal` is refused, see the programs)
    @test [x.kind for x in ask(Any[Expr(:call, dot, A(2), QuoteNode(:plain))], Any[Any], Any[FNTYPE, Module])] == [0x06]
    @test said(Any[Expr(:call, dot, M, A(2))], Any[Any], Any[FNTYPE, Symbol]) === :operand
    @test said(Any[Expr(:call, dot, M, 1)]) === :operand && said(Any[Expr(:call, dot, M, QuoteNode(:plain), 1)]) === :operand && said(Any[Expr(:call, dot, M)]) === :operand
    @test said(Any[Expr(:call, getfield, M, QuoteNode(:plain))]) === :operand && said(Any[Expr(:call, Base.setproperty!, M, QuoteNode(:plain), 1)]) === :operand
    # the value is a module: it can only be used for the next name
    for first in Any[GlobalRef(M, :inner), Expr(:call, dot, M, QuoteNode(:inner)), Expr(:call, getglobal, M, QuoteNode(:inner))]
        types = Any[K(Base.Iterators), Any]
        @test said(Any[first, Expr(:call, dot, S(1), QuoteNode(:zip))], types; idx=1) === nothing
        @test said(Any[first, Expr(:call, dot, S(1), QuoteNode(:zip))], types) === nothing
        @test said(Any[first, Expr(:call, getglobal, S(1), QuoteNode(:zip))], types; idx=1) === nothing
        for use in Any[Core.ReturnNode(S(1)), Expr(:call, typeof, S(1)), Expr(:call, tuple, S(1)), Expr(:call, dot, S(1), A(2)), Expr(:call, dot, S(1), S(1)), Expr(:call, dot, A(2), S(1)), Expr(:call, sin, S(1)),
                       Core.PiNode(S(1), Module), Core.PhiNode(Int32[1], Any[S(1)]), Expr(:new, UserEmpty, S(1)), Expr(:call, S(1), 1), Core.UpsilonNode(S(1)), S(1)]
            @test (use, said(Any[first, use], types, Any[FNTYPE, Any]; idx=1)) == (use, :global)
        end
        @test said(Any[first, Expr(:call, dot, S(1), QuoteNode(:zip)), Core.ReturnNode(S(1))], Any[types; Any]; idx=1) === :global
    end
end

# `@isdefined(T)`
@testset "is a type parameter defined" begin
    P(xs...) = Expr(:static_parameter, xs...)
    said(x, T=Bool) = phrase_of(ask(Any[x], Any[T], Any[FNTYPE, Any]))
    @test said(Expr(:isdefined, P(1))) === nothing && said(Expr(:isdefined, P(1)), K(true)) === nothing && said(P(1), Any) === nothing
    for x in Any[Expr(:isdefined), Expr(:isdefined, P(1), true), Expr(:isdefined, P(1), P(1)), Expr(:isdefined, P(0)), Expr(:isdefined, P(2)), Expr(:isdefined, P()), Expr(:isdefined, P(1, 1)), Expr(:isdefined, P(0x01)),
                 Expr(:isdefined, :x), Expr(:isdefined, 1), Expr(:isdefined, A(2)), Expr(:isdefined, S(1)), Expr(:isdefined, GlobalRef(Base, :sin)), Expr(:isdefined, Expr(:boundscheck)), P(0), P(2), P(), P(1, 1)]
        @test (x, said(x)) == (x, :form)
    end
    for T in (Any, Int, Union{Bool,Int}, K(1), Union{Bool,Nothing})
        @test said(Expr(:isdefined, P(1)), T) === :form
    end
end

@testset "globals" begin
    # A constant in another world
    mod = Module(:KernelGlobals)
    Core.eval(mod, :(global later))
    before = Base.get_world_counter()
    Core.eval(mod, :(const later = 1))
    Core.eval(mod, :(module Other; const old = 1; Base.deprecate(Other, :old); end))
    BC = BorrowCoreTest.CORE[]
    at(world, ref) = invokelatest() do
        K = BC.Kernel(world)
        K.ledger = BC.Ledger(world, BorrowCoreTest.dummy_key(BC), BC.RowTable())
        r = BC.authorize!(K, small_fn(Any[ref], Any[Any]), 1)
        (is_refused(r) ? r.phrase : nothing, K.ledger.evidence)
    end
    @test at(before, GlobalRef(mod, :later))[1] === :global
    phrase, evidence = at(Base.get_world_counter(), GlobalRef(mod, :later))
    @test phrase === nothing && only(evidence).value === 1 && Base.get_world_counter() in only(evidence).worlds && !(before in only(evidence).worlds)
    @test at(Base.get_world_counter(), GlobalRef(mod.Other, :old))[1] === :global
end

struct UserEither{A,B}; p::Union{A,B}; end
struct UserLoop; next::Union{UserLoop,Nothing}; end
mutable struct UserLoopFixed; const next::Union{UserLoopFixed,Nothing}; end
struct UserNever{T}; x::T; end
struct UserFlag; b::Bool; end

@testset "--check-bounds=no" begin
    # a process of its own. mutants.jl changes only this one
    if !FOR_MUTANTS
        script = """
            include($(repr(joinpath(@__DIR__, "core.jl"))))
            BorrowCoreTest.load_core()
            f(x::Int) = x
            r = BorrowCoreTest.run_check(f, Tuple{Int}, nothing; upto=:gate)
            print(BorrowCoreTest.phrases(r))
            """
        out(flag) = readchomp(pipeline(`$(Base.julia_cmd()) --check-bounds=$flag --startup-file=no -e $script`; stderr=devnull))
        @test endswith(out("no"), "[:setup]")
        @test endswith(out("auto"), "Symbol[]")
    end
end

@testset "kinds" begin
    BC = BorrowCoreTest.CORE[]
    for T in Any[Nothing, Int, Float64, String, UserPoint, Vector{Int}, UserMutable]
        @test invokelatest(BC.has_pointer, UserEither{T,Ptr{Int}}) && !invokelatest(BC.has_pointer, UserEither{T,UInt8})
        @test !invokelatest(BC.field_ok, UserEither{T,Ptr{Int}}, K(:p), false) && invokelatest(BC.field_ok, UserEither{T,UInt8}, K(:p), false)
    end
    # An object that is made without the value of a primitive type has random bits, which can be the right ones
    @test !any(i -> invokelatest(BC.literal_ok, reinterpret(UserBits, i % UInt8)), 1:20_000)
    # the fields of other mutable types of Julia are not those of `Ref` and `Box`
    for (name, field) in ((:KernelRef, :x), (:KernelBox, :contents))
        T = Core.eval(Base, :(mutable struct $name; $field::Int; end; $name))
        @test !invokelatest(BC.field_ok, T, K(field), false) && !invokelatest(BC.field_ok, T, K(field), true)
    end
    @test invokelatest(BC.field_ok, Base.RefValue{Int}, K(:x), true) && invokelatest(BC.field_ok, Core.Box, K(:contents), true)
    any_bits(T) = invokelatest(BC.any_bits, T)
    kind(T) = invokelatest(BC.kind, T)
    for T in Any[Int, UInt8, Float32, Char, Any, Vector{Int}, String, AbstractFloat, Function, UserMutable, UserStruct, UserPoint, Tuple{Int,Char}, @NamedTuple{a::Int}, Pair{Int,String}, ComplexF64, Union{Int,Float64}, NTuple{20,Int}, UserToken]
        @test any_bits(T)
    end
    for T in Any[Union{}, Bool, UnitRange{Int}, Base.OneTo{Int}, UserEnum, UserBits, Ptr{Int}, UserPointer, Tuple{Int,Bool}, Pair{Bool,Int}, Union{Int,Bool}, Union{Bool,Int8}, Union{Int,UnitRange{Int}}, Union{UserEnum,Float64}, Union{Int,UserEnum,Float64}, Nothing, Tuple{Tuple{UnitRange{Int}}}, MemoryRef{Int}]
        @test !any_bits(T)
    end
    foreign = ccall(:jl_new_foreign_type, Any, (Any, Any, Any, Ptr{Cvoid}, Ptr{Cvoid}, Cint, Cint), :UserForeign, @__MODULE__, Any, C_NULL, C_NULL, 0, 0)
    for (T, k) in Any[(UserPoint, BC.K_PLAIN), (UserEmpty, BC.K_SHARED), (UserToken, BC.K_SHARED), (UserText, BC.K_SHARED), (UserMutable, BC.K_TRACKED), (UserAtomic, BC.K_TRACKED), (Core.SimpleVector, BC.K_TRACKED), (foreign, BC.K_TRACKED),
                      (UserPointer, BC.K_TRACKED), (Core.CodeInstance, BC.K_TRACKED), (Base.Iterators.Enumerate{Any}, BC.K_TRACKED), (typeof(isa), BC.K_SHARED), (UserAbstract, BC.K_TRACKED), (Tuple{Int,Int,String}, BC.K_SHARED), (Tuple{Vararg{Int}}, BC.K_TRACKED),
                      (Union{}, BC.K_PLAIN), (Union{Int,Nothing}, BC.K_SHARED), (Union{Int,Float64}, BC.K_PLAIN), (Union{String,Vector{Int}}, BC.K_TRACKED), (Union{Vector{Int},String}, BC.K_TRACKED), (K(1), BC.K_PLAIN), (UserCounter, BC.K_TRACKED), (UserFixed, BC.K_SHARED), (K(VECTOR), BC.K_TRACKED),
                      (Type{Int}, BC.K_SHARED), (DataType, BC.K_SHARED), (Ptr{Int}, BC.K_TRACKED), (Module, BC.K_SHARED), (Symbol, BC.K_SHARED), (Function, BC.K_TRACKED), (Pair{Int,Vector{Int}}, BC.K_TRACKED), (Pair{Int,Float64}, BC.K_PLAIN)]
        @test kind(T) === k
    end
    @test phrase_of(ask(Any[Expr(:new, foreign)], Any[Any], Any[FNTYPE])) === :new
    # mutable types of Julia: without fields, and with one that never changes
    @test kind(Core.eval(Base, :(mutable struct KernelNoField end; KernelNoField))) === BC.K_TRACKED && kind(Core.eval(Base, :(mutable struct KernelConst; const n::Int; end; KernelConst))) === BC.K_SHARED
    # mutable types of Core
    core = unique(t for t in (getglobal(Core, n) for n in names(Core; all=true) if isdefinedglobal(Core, n)) if t isa Type && isconcretetype(t) && ismutabletype(t) && !(t <: Type) && t !== String && t !== Symbol && t !== Module)
    @test length(core) > 10 && all(t -> kind(t) === BC.K_TRACKED, core)
    @test all(t -> any(i -> !isconst(t, i) || kind(fieldtype(t, i)) === BC.K_TRACKED, 1:fieldcount(t)) || fieldcount(t) == 0, core)
    # the types of a field that go on forever, and one without a value
    @test kind(UserLoop) === BC.K_TRACKED && kind(UserLoopFixed) === BC.K_TRACKED && invokelatest(BC.has_pointer, UserLoop) && !invokelatest(BC.has_pointer, UserNever{Union{}})
    nested(n) = foldl((T, _) -> Tuple{T}, 1:n; init=Int)
    @test any_bits(nested(8)) && !any_bits(nested(9)) && !any_bits(1)
    # a `Bool` with other bits than 0 and 1
    @test invokelatest(BC.literal_ok, reinterpret(UserFlag, 0x01)) && !invokelatest(BC.literal_ok, reinterpret(UserFlag, 0x02))
    # wide and deep types end soon
    deep = foldl((T, _) -> NTuple{8,T}, 1:7; init=Int)
    mixed = foldl((T, _) -> Tuple{T,Int,T,Int}, 1:12; init=Int)
    @test (@elapsed kind(deep)) < 1 && (@elapsed any_bits(deep)) < 1 && (@elapsed kind(mixed)) < 1
end

#################
# Programs: T2  #
#################

const PROGRAM_PAIRS = Any[
    # what, phrase, right, wrong, call
    ("more than 16 cases", :cases, "g(a, b, c, d, e) = 1\nf(a::Union{Int8,Int16}) = g(a, a, a, a, 1)", "g(a, b, c, d, e) = 1\nf(a::Union{Int8,Int16}) = g(a, a, a, a, a)", "f, (Union{Int8,Int16},)"),
    ("the type is not known", :not_concrete, "g(x) = 1\nf(x) = g(1)", "g(x) = 1\nf(x) = g(x)", "f, (Any,)"),
    ("a type that is not known", :not_concrete, "g(x) = 1\nf(x) = g(1)", "g(x) = 1\nf(x) = g(x)", "f, (DataType,)"),
    ("no method", :no_method, "g(x::Int) = 1\nf(x::Int) = g(x)", "g(x::String) = 1\nf(x::Int) = g(x)", "f, (Int,)"),
    ("ambiguous methods", :no_method, "g(x::Int, y) = 1\nf(x::Int) = g(x, x)", "g(x::Int, y) = 1\ng(x, y::Int) = 2\nf(x::Int) = g(x, x)", "f, (Int,)"),
    ("a promise on a method", :not_readable, "g(x::Int) = x\nf(x::Int) = g(x)", "Base.@assume_effects :nothrow g(x::Int) = x\nf(x::Int) = g(x)", "f, (Int,)"),
    ("a promise at a call", :not_readable, "g(x::Int) = x\nf(x::Int) = g(x)", "g(x::Int) = x\nf(x::Int) = Base.@assume_effects :nothrow g(x)", "f, (Int,)"),
    ("a promise on the entry point", :not_readable, "f(x::Int) = x", "Base.@assume_effects :consistent f(x::Int) = x", "f, (Int,)"),
    ("a generated function", :not_readable, "g(x::Int) = x\nf(x::Int) = g(x)", "@generated g(x::Int) = :(x)\nf(x::Int) = g(x)", "f, (Int,)"),
    ("a function for C", :not_readable, "g(x::Int) = x\nf(x::Int) = g(x)", "Base.@ccallable kernel_test_c(x::Int)::Int = x\nf(x::Int) = kernel_test_c(x)", "f, (Int,)"),
    ("a comparison of the user, with wider types", :no_method, "f(a, b) = a !== b", "mutable struct S; a::Int; end\nBase.:(!==)(a::S, b::S) = true\nf(a, b) = a !== b", "f, (Any, Any)"),
    ("a global of a module", :operand, "f(x::Int) = Base.Threads.nthreads === nothing ? 1 : x", "f(x::Int) = (m = Base.Threads; m === nothing ? 1 : x)", "f, (Int,)") ,
    ("a global of a module that is not known", :global, "f(m::Module) = 1", "f(m::Module) = m.x", "f, (Module,)"),
    ("a global of a module with a name that is not known", :global, "f(s::Symbol) = Base.sin", "f(s::Symbol) = getproperty(Base, s)", "f, (Symbol,)"),
    ("a comparison of the user", :no_method, "mutable struct S; a::Int; end\nf(a::S, b::S) = a !== b", "mutable struct S; a::Int; end\nBase.:(!==)(a::S, b::S) = true\nf(a::S, b::S) = a !== b", "f, (S, S)"),
    ("`>:` with one argument", :no_method, "f(a) = a >: Int", "f(a) = (>:)(a, Int, Int)", "f, (Type{Int},)"),
    ("`return_type`", :form, "f() = 1", "f() = Base.Compiler.return_type", "f, ()"),
    ("`Core.typename`", :form, "f(x::Int) = typeof(x)", "f(x::Int) = (g = Core.typename; g(Int); 1)", "f, (Int,)"),
    ("`TypeVar`", :form, "f(x::Int) = typeof(x)", "f(x::Int) = (TypeVar(:T); 1)", "f, (Int,)"),
    ("`UnionAll`", :form, "f(x::TypeVar) = typeof(x)", "f(x::TypeVar) = (UnionAll(x, Int); 1)", "f, (TypeVar,)"),
    ("`Tuple`", :form, "f(x::Tuple{Int}) = x", "f(x::Tuple{Int}) = Tuple(x)", "f, (Tuple{Int},)"),
    ("C code", :form, "f(x::Int) = x", "f(x::Int) = ccall(:abs, Cint, (Cint,), 1 % Cint)", "f, (Int,)"),
    ("an object of Base", :new, "f(x::Int) = x:x", "@eval f(x::Int) = \$(Expr(:new, UnitRange{Int}, 5, :x))", "f, (Int,)"),
    ("an opaque closure", :form, "f(x::Int) = (() -> x)()", "f(x::Int) = (Base.Experimental.@opaque () -> x)()", "f, (Int,)"),
    ("a scope", :form, "f(x::Int) = try; [1][x]; catch; 1; end", "@eval f(x::Int) = \$(Expr(:tryfinally, :([1][x]), nothing, 1))", "f, (Int,)"),
    # rows
    ("types of a row", :types, "f(v::Vector{Int}) = size(v)", "f(v::Array{Int,3}) = size(v)", "f, (typeof(ARG),)"),
    ("the row of a more specific method", :form, "f(v::Vector{Int}) = v[1]", "struct T; a::Int; end\nBase.getindex(v::Vector{T}, i::Int) = ccall(:abs, Cint, (Cint,), 1)\nf(v::Vector{T}) = v[1]", "f, (typeof(ARG),)"),
    ("any bits", :premise, "f(n::Int) = Vector{Int}(undef, n)", "f(n::Int) = Vector{Bool}(undef, n)", "f, (Int,)"),
    ("any bits, matrix", :premise, "f(n::Int) = Matrix{Int}(undef, n, n)", "f(n::Int) = Matrix{UnitRange{Int}}(undef, n, n)", "f, (Int,)"),
    ("rethrow", :premise, "f(n::Int) = try; n == 5 && throw(n); n; catch; rethrow(); end", "f(n::Int) = (try; [1][n]; catch; end; n == 5 && rethrow(); n)", "f, (Int,)"),
    ("rethrow in the block", :premise, "f(n::Int) = try; n == 5 && throw(n); n; catch; rethrow(); end", "f(n::Int) = try; n == 5 && rethrow(); n; catch; 1; end", "f, (Int,)"),
]

const TRUSTED = """
    @own trusted=because v=:mut g(v::Vector{Int}) = (ccall(:abs, Cint, (Cint,), 1); nothing)
    f(v::Vector{Int}) = g(v)
    """

# The methods of the programs for `!==` would change the next run in this process, see mutants.jl
remove_comparisons() = foreach(m -> m.module in (Core, Base) || Base.delete_method(m), methods(!==))

@testset "T2: programs" begin
    remove_comparisons()
    for (what, phrase, right, wrong, call) in PROGRAM_PAIRS
        FOR_MUTANTS && what == "a comparison of the user" && continue
        calls = !occursin("ARG", call) ? (call, call) : what == "types of a row" ? ("f, (Vector{Int},)", "f, (Array{Int,3},)") : ("f, (Vector{Int},)", "f, (Vector{T},)")
        startswith(call, "f, (S") && (calls = (call, call))
        @testset "$what" begin
            shaped(f) = occursin("try", right) ? BorrowCoreTest.without_shapes(f) : f()
            @test shaped(() -> verdict(right, calls[1])) == Symbol[]
            @test phrase in shaped(() -> verdict(what == "`return_type`" ? "f() = Base.Compiler.return_type(+, Tuple{Int,Int})\nconst R = Base.Compiler.return_type\nf() = R(+, Tuple{Int,Int})" : wrong, calls[2]))
        end
    end
    remove_comparisons()
    FOR_MUTANTS || @testset "another method for the fields of modules" begin
        program = "const X = 1\nf(x::Int) = (Base.identity; x)"
        @test verdict(program, "f, (Int,)") == []
        # it does the same as that of Base
        own = Core.eval(Module(), :(Base.getproperty(m::Module, s::Symbol) = getglobal(m, s)))
        try
            method = invokelatest(which, getproperty, (Module, Symbol))
            @test method.module !== Base && invokelatest(verdict, program, "f, (Int,)") == [:no_method]
        finally
            invokelatest(foreach, m -> parentmodule(m) in (Base, Core) || Base.delete_method(m), invokelatest(methods, getproperty, (Module, Symbol)))
        end
        @test invokelatest(verdict, program, "f, (Int,)") == []
    end
    @testset "trusted" begin
        r = gate(TRUSTED, "f, (Vector{Int},)")
        @test r.status === :gate && length(r.ledger.order) == 1
        @test only(t for t in r.ledger.order[1].tickets if t.callee !== nothing).kind === 0x07
    end
    @testset "needs" begin
        BC = BorrowCoreTest.CORE[]
        t = kernel_table()
        m = which(Base._growend!, (Vector{Int}, Int))
        table = BC.RowTable(t.rows, t.makers, [BC.Need(m, "new elements are visible")])
        p = "using Base: _growend!\nf(v::Vector{Int}) = (_growend!(v, 1); nothing)"
        @test verdict(p, "f, (Vector{Int},)") == [:not_readable]
        @test verdict(p, "f, (Vector{Int},)"; table) == [:needs]
    end
    @testset "one row or maker less, or wrong" begin
        get1, call = "f(v::Vector{Int}) = v[1]", "f, (Vector{Int},)"
        n = "f, (Int,)"
        BC = BorrowCoreTest.CORE[]
        @test verdict(get1, call) == []
        @test verdict(get1, call; table=nothing) == [:not_readable]
        # the types
        @test verdict(get1, call; table=change_row(3; types=Tuple{typeof(getindex),Vector{Char},Int})) == [:types]
        # a mode that does not fit
        @test verdict(get1, call; table=change_row(3; modes=[BC.MODE_VALUE, BC.MODE_VALUE, BC.MODE_VALUE], groups=Int8[0, 0, 0], ret=Int8(BC.RET_NEW))) == [:types]
        # what the audit has read
        @test verdict(get1, call; table=change_row(3; below=Method[])) == [:closure]
        lit = "f(n::Int) = [n]"
        @test verdict(lit, n) == []
        @test verdict(lit, n; table=change_row(11; needs=Method[])) == [:closure]
        # premises of later stages never hold
        for p in (BC.P_LENGTH, BC.P_STATE, 0x77)
            @test verdict(get1, call; table=change_row(3; premises=Tuple{UInt8,Int}[(p, 2)])) == [:premise]
        end
        @test verdict(get1, call; table=change_row(3; premises=Tuple{UInt8,Int}[(BC.P_ANY_BITS, 3)])) == [:premise]
        # C functions
        re = "f(n::Int) = try; n == 5 && throw(n); n; catch; rethrow(); end"
        name = "(:jl_rethrow,)"
        @test BorrowCoreTest.without_shapes(() -> verdict(re, n; table=change_row(15; foreign=[(name, false)]))) == []
        @test BorrowCoreTest.without_shapes(() -> verdict(re, n; table=change_row(15; foreign=[("jl_rethrow", false)]))) == []
        @test BorrowCoreTest.without_shapes(() -> verdict(re, n; table=change_row(15; foreign=[(name, true)]))) == [:closure]
        @test BorrowCoreTest.without_shapes(() -> verdict(re, n; table=change_row(15; foreign=[("jl_throw", false)]))) == [:closure]
        @test BorrowCoreTest.without_shapes(() -> verdict(re, n; table=change_row(15; foreign=Tuple{String,Bool}[]))) == [:closure]
        # every method of the tuple `f(x...)` in it is followed
        two = "f(n::Int) = Matrix{Int}(undef, n, n)"
        @test verdict(two, n) == []
        mul = which(Core._checked_mul_dims, (Int, Int))
        eight = only(r for r in kernel_table().rows if r.id == 8)
        @test mul in eight.below && verdict(two, n; table=change_row(8; below=filter(!=(mul), eight.below))) == [:closure]
        # makers
        t = kernel_table()
        unit(; types=t.makers[1].types, makes=t.makers[1].makes) = BC.RowTable(t.rows, [BC.Maker(31, t.makers[1].method, types, makes, ""); t.makers[2:end]], BC.Need[])
        rng = "f(n::Int) = n:n"
        @test verdict(rng, n; table=unit()) == []
        # the record is for another method
        @test verdict(rng, n; table=BC.RowTable(t.rows, [BC.Maker(31, which(sin, (Float64,)), t.makers[1].types, t.makers[1].makes, ""); t.makers[2:end]], BC.Need[])) == [:new]
        @test verdict(rng, n; table=unit(types=Tuple{Type{UnitRange{Int8}},Int8,Int8})) == [:new]
        @test verdict(rng, n; table=unit(makes=Base.unwrap_unionall(Pair).name)) == [:new]
        r = gate(rng, n; table=unit())
        @test count(k -> k.kind === 0x05 && k.id == 31, reduce(vcat, [fn.tickets for fn in r.ledger.order])) == 1
    end
    # Rows for methods of a test, whose code has one call that `closed` must not pass
    @testset "closed" begin
        BC = BorrowCoreTest.CORE[]
        function row_for(source; table=(m, mod) -> (;), extra=(;))
            mod = Module(:KernelRow)
            Base.include_string(mod, source)
            arg = occursin("RefValue", source) ? Base.RefValue{Int} : Int
            f, g = invokelatest(getglobal, mod, :f), invokelatest(getglobal, mod, :g)
            m = only(methods(g))
            r = invokelatest(BC.mkrow, 1, m, Tuple{typeof(g),Any}, BC.L_READ, (:borrow,), :static; table(m, mod)...)
            rows = [r; get(extra, :rows, BC.Row[])...]
            t = BC.RowTable(rows, BC.Maker[], BC.Need[])
            report = run_check(Base.method_instance(f, (arg,)), t; upto=:gate)
            get(ENV, "WHY", "") == "" || println(report)
            return sort!(unique!(Symbol[x[3].phrase for x in report.refusals]))
        end
        call = "\nf(x::Int) = g(x)"
        @test row_for("g(@nospecialize x) = 1" * call) == []
        for (body, what) in Any[("Core.invoke(sin, Tuple{Int}, 1)", :invoke), ("invokelatest(sin, x)", :invokelatest), ("Core.invoke_in_world(0x0000000000000001, sin, x)", :invokelatest), ("modifyfield!(Ref(1), :x, +, 1)", :modifyfield!),
                                ("Core.finalizer(sin, x)", :finalizer), ("Core._task(sin, 0)", :_task), ("(Base.Experimental.@opaque () -> 1)", :opaque_closure), ("sin(x...)", :_apply_iterate), ("sin(Base.inferencebarrier(x))", :dynamic)]
            below = (m, mod) -> (; below=Method[which(Ref, (Int,)), which(Base.RefValue{Int}, (Int,)), which(Base.inferencebarrier, (Any,)), which(Ref{Int}, (Int,)), which(convert, (Type{Int}, Int)), which(convert, (Type{Ref{Int}}, Int)), which(getproperty, (Module, Symbol))])
            src = "@noinline g(x) = ($body; 1)" * call
            what === :_apply_iterate && (src = "g(x) = (h = Base.inferencebarrier(x); sin(h...); 1)" * call)
            what === :modifyfield! && (src = "g(x::Base.RefValue{Int}) = (modifyfield!(x, :x, +, 1); 1)\nf(x::Base.RefValue{Int}) = g(x)")
            @test (what, row_for(src; table=below)) == (what, [:closure])
        end
        # nor these
        for body in ("Core.Intrinsics.llvmcall(\"ret i64 1\", Int, Tuple{})", "Core.setglobal!(Main, :x, 1)", "@cfunction(sin, Cint, (Cint,))", "Core._setsuper!(Int, Any)")
            @test (body, row_for("g(x) = ($body; 1)" * call)) == (body, [:closure])
        end
        # each instance is walked: the method of the user is not in the audit
        src = "h(x) = 1\ng(x) = h(x)" * call
        hm(mod) = invokelatest(methods, invokelatest(getglobal, mod, :h))
        @test row_for(src) == [:closure]
        @test row_for(src; table=(m, mod) -> (; below=collect(Method, hm(mod)))) == []
        @test row_for("h(x) = 1\nh(x::Int) = 2\ng(x) = h(x)" * call; table=(m, mod) -> (; below=Method[which(invokelatest(getglobal, mod, :h), (Char,))])) == [:closure]
        # two steps
        two = "h(x) = k(x)\nk(x) = 1\ng(x) = h(x)" * call
        @test row_for(two; table=(m, mod) -> (; below=Method[only(hm(mod))])) == [:closure]
    end
    @testset "a row below a row" begin
        BC = BorrowCoreTest.CORE[]
        mod = Module(:KernelRows)
        Base.include_string(mod, "k(x) = 1\nh(x) = k(x)\ng(x) = h(x)\nf(x::Int) = g(x)")
        f, g, h, k = (invokelatest(getglobal, mod, n) for n in (:f, :g, :h, :k))
        one(x) = only(methods(x))
        row(id, x; kw...) = BC.mkrow(id, one(x), Tuple{typeof(x),Any}, BC.L_READ, (:borrow,), :static; kw...)
        ask2(outer, inner) = (r = run_check(Base.method_instance(f, (Int,)), BC.RowTable([outer, inner], BC.Maker[], BC.Need[]); upto=:gate); [x[3].phrase for x in r.refusals])
        # `k` belongs to the record of `h`, and not to that of `g`
        @test ask2(row(1, g; below=[one(h)]), row(2, h; below=[one(k)])) == []
        @test ask2(row(1, g; below=[one(h), one(k)]), row(2, h)) == [:closure]
        @test ask2(row(1, g; below=Method[]), row(2, h; below=[one(k)])) == [:closure]
        premise = Tuple{UInt8,Int}[(BC.P_ANY_BITS, 1)]
        @test ask2(row(1, g; below=[one(h)]), row(2, h; below=[one(k)], premises=premise)) == [:closure]
        @test ask2(row(1, g; below=[one(h)], needs=[one(h)]), row(2, h; below=[one(k)], premises=premise)) == []
        # the row is for other types: then it does not count
        other = BC.mkrow(2, one(h), Tuple{typeof(h),Char}, BC.L_READ, (:borrow,), :static; premises=premise)
        @test ask2(row(1, g; below=[one(h)]), other) == [:closure]
        @test ask2(row(1, g; below=[one(h), one(k)]), other) == []
        # the row is for a method that is not called
        mod2 = Module(:KernelRows2)
        Base.include_string(mod2, "k(x) = 1\nh(x) = 2\nh(x::Int) = k(x)\ng(x) = h(x)\nf(x::Int) = g(x)")
        f, g, h, k = (invokelatest(getglobal, mod2, n) for n in (:f, :g, :h, :k))
        exact, wide = which(h, (Int,)), which(h, (Char,))
        inner(m) = BC.mkrow(2, m, Tuple{typeof(h),Any}, BC.L_READ, (:borrow,), :static; below=[one(k)])
        @test ask2(row(1, g; below=[exact]), inner(exact)) == []
        @test ask2(row(1, g; below=[exact]), inner(wide)) == [:closure]
        # `k` is reached with two records, and `l` is only part of the first one
        mod3 = Module(:KernelRows3)
        Base.include_string(mod3, "l(x) = 1\nk(x) = l(x)\nh(x) = k(x)\ng(x) = (h(x); k(x))\nf(x::Int) = g(x)")
        f, g, h, k, l = (invokelatest(getglobal, mod3, n) for n in (:f, :g, :h, :k, :l))
        @test ask2(row(1, g; below=[one(h), one(k), one(l)]), row(2, h; below=[one(k), one(l)])) == []
        @test ask2(row(1, g; below=[one(h), one(k), one(l)]), row(2, h; below=[one(k)])) == [:closure]
    end
    @testset "keys" begin
        r = gate("struct P; a::Int; b::Int; end\nv(s::Symbol...) = 1\nw(n::Int, s::Symbol) = 1\nu(s::Symbol, r...) = 1\nf(p::P) = (u(:q, :r); v(:x, :y); w(1, :z); w(2, :z); p.a + p.b)", "f, (P,)")
        @test r.status === :gate
        consts = [fn.key.consts for fn in r.ledger.order]
        @test count(==(((3, :a),)), consts) == 1 && count(==(((3, :b),)), consts) == 1 && count(==(((3, :z),)), consts) == 1
        @test all(c -> all(x -> x[2] in (:a, :b, :z, :q), c), consts)
        @test ((2, :q),) in consts
    end
    @testset "limits" begin
        many(n) = join(("g$i(x::Int) = $(i == n ? "x" : "g$(i + 1)(x)")" for i in 1:n), "\n") * "\nf(x::Int) = g1(x)"
        @test verdict(many(100), "f, (Int,)") == []
        # one method for many types
        types(n) = "struct W{N}; end\ng(::W) = 1\nf() = (" * join(("g(W{$i}())" for i in 1:n), "; ") * "; 1)"
        @test verdict(types(60), "f, ()") == []
        @test verdict(types(201), "f, ()") == [:too_large]
        r = gate(types(201), "f, ()")
        @test any(x -> x.phrase === :too_large, r.ledger.refusals)
        if !FOR_MUTANTS
            many_methods = join(("h$i(x::Int) = x" for i in 1:3001), "\n") * "\nf(x::Int) = (" * join(("h$i(x)" for i in 1:3001), "; ") * "; x)"
            @test verdict(many_methods, "f, (Int,)") == [:too_large]
        end
    end
end

######
# T5 #
######

@testset "T5: nothing runs, nothing is left out" begin
    # The function would be evaluated by the compiler, as it promises to be foldable. The counter must not move, neither for a promise on the method nor at the call
    for (method, call) in (("Base.@assume_effects :foldable", ""), ("", "Base.@assume_effects :foldable "))
        mod = Module(:KernelRuns)
        mi = begin
            Base.include_string(mod, "const RAN = Ref(0)\n$method @noinline g(x::Int) = (RAN[] += 1; x)\nf() = $(call)g(1)")
            invokelatest(entry_instance, mod, "f, ()")
        end
        r = run_check(mi, kernel_table(); upto=:gate)
        @test BorrowCoreTest.phrases(r) == [:not_readable]
        @test invokelatest(getglobal, mod, :RAN)[] == 0
    end
    # Readable functions that inference finds to be foldable are not evaluated either: each call is a statement, also if its result is not used
    r = gate("@noinline g(x::Int) = x + 1\nf() = (g(1); g(2))", "f, ()")
    @test r.status === :gate
    @test count(t -> t.kind === 0x06, r.ledger.order[1].tickets) == 2
    # a removable call in the source is there
    r = gate("f(x::Int) = (x + 1; x)", "f, (Int,)")
    @test r.status === :gate && any(fn -> fn.key.mi.def.name === :+, r.ledger.order)
    # a file is not written
    file = tempname()
    r = gate("Base.@assume_effects :total g() = (write($(repr(file)), \"x\"); 1)\nf() = g()", "f, ()")
    @test r.status === :refused && !isfile(file)
    # a method of the user that would be called to print a type or a value in a message
    r = gate("struct Loud; x::Int; end\nBase.show(io::IO, ::Loud) = error(\"printed\")\nstruct W{T}; end\nf() = Base._growend!(W{Loud(1)}(), 1)", "f, ()")
    @test r.status === :refused
end

################################
# Functions the compiler knows #
################################

# The functions and types with which these methods of the compiler compare a called function
function compared_functions(m::Method)
    src = Base.uncompressed_ir(m)
    values = Dict{Int,Any}()
    value(x) = x isa Core.SSAValue ? get(values, x.id, nothing) : x isa QuoteNode ? x.value : x isa GlobalRef ? (isdefinedglobal(x.mod, x.name) && isconst(x.mod, x.name) ? getglobal(x.mod, x.name) : nothing) :
        x isa Union{Core.SlotNumber,Core.Argument} ? nothing : x
    found = Any[]
    for (i, s) in enumerate(src.code)
        if s isa GlobalRef
            values[i] = value(s)
        elseif Meta.isexpr(s, :call)
            f = value(s.args[1])
            if (f === getproperty || f === Base.Compiler.getproperty) && value(s.args[2]) isa Module
                values[i] = getproperty(value(s.args[2]), value(s.args[3]))
            elseif f === (===)
                append!(found, Any[value(s.args[2]), value(s.args[3])])
            end
        end
    end
    return unique!(filter(x -> x isa Union{Function,Type} && !(x isa Core.Builtin) && x !== Bool, found))
end

@testset "functions the compiler knows" begin
    BC = BorrowCoreTest.CORE[]
    CC = Base.Compiler
    known = Any[Any[f for (f, _) in BC.EXACT_FORMS]; BC.COMPILER_KNOWS]
    names = (:abstract_call_known, :early_inline_special_case, :late_inline_special_case!, :sroa_pass!, :is_return_type)
    found = unique!(reduce(vcat, [compared_functions(m) for n in names for m in methods(getglobal(CC, n)) if m.module === CC]))
    @test setdiff(found, known) == Any[CC.return_type]
    @test (!==) in found && Core.typename in found && Core.OptimizedGenerics.KeyValue.get in found
    @test invokelatest(CC.is_return_type, CC.return_type)
    for (f, m) in BC.EXACT_FORMS
        @test m === only(x for x in methods(f) if x.sig == Tuple{typeof(f),Any,Any})
    end
end

##########################
# The programs of stage 1 #
##########################

@testset "programs" begin
    table = kernel_table()
    n = 0
    for c in PROGS
        r = run_check(load_case(c), table; upto=:gate)
        ps = BorrowCoreTest.phrases(r)
        if c.id == "bounds"
            @test (c.id, ps) == (c.id, [:bounds])
        elseif c.id == "s_try"
            @test (c.id, ps) == (c.id, [:native])
        elseif c.stage == 1
            @test (c.id, ps) == (c.id, [])
            n += isempty(ps)
        else
            @test (c.id, r.status) == (c.id, :refused)
        end
    end
    println("programs of stage 1 without refusals: ", n, " of ", count(c -> c.stage == 1 && c.id != "bounds", PROGS))
end

@testset "ledgers" begin
    @isdefined(TICKET_LEDGERS) || include("corpus/ledgers.jl")
    BC = BorrowCoreTest.CORE[]
    for e in invokelatest(() -> TICKET_LEDGERS)
        L = invokelatest(() -> ticket_ledger(e))
        K = invokelatest(BC.check, Base.get_world_counter(), L.entry.mi, kernel_table())
        @test [fn.key for fn in K.order] == [fn.key for fn in L.order]
        @test all(fn -> K.fns[fn.key].tickets == fn.tickets && isempty(K.fns[fn.key].refusals), L.order)
    end
end

@testset "examples" begin
    table = kernel_table()
    results = map(example_cases(joinpath(@__DIR__, ".."))) do c
        case = load_case(c)
        time = @elapsed r = run_check(case, table; upto=:gate)
        # no other one can be accepted with the rows of stage 1
        @test (c.id, r.status) == (c.id, c.id == "14_quicksort" ? :gate : :refused)
        @test !(:too_large in BorrowCoreTest.phrases(r))
        (length(r.ledger.order), time, c.id)
    end
    println("largest example: ", maximum(results))
end

@testset "trusted methods and divisors" begin
    for c in HISTORY
        startswith(c.id, r"L[24]") || continue
        r = run_check(load_case(c), kernel_table(); upto=:gate)
        # with a promise, the compiler may also run the method while it compiles, and then already the caller is refused
        @test (c.id, r.status, BorrowCoreTest.phrases(r) in (c.ways, startswith(c.id, "L2") ? [:native] : c.ways)) == (c.id, :refused, true)
    end
    # without a promise. The method calls itself, a builtin with a function as an operand, and a function with a splatted call
    ok = Case("trusted", :accepted, 1, "f, (Int,)", Symbol[], "", raw"""
        fill1(n::Int, m::Int...) = n < 0 ? fill1(-n, m...) : fill(1.0, n)
        @own trusted=:new_array array(n::Int) = n == 0 ? array(1) : Core._apply_iterate(iterate, fill1, (n,), (1, 2))
        @borrowck f(n::Int) = (v = array(5); v[1] = n; 1 ÷ 3)
        """)
    r = run_check(load_case(ok), kernel_table(); upto=:gate)
    @test r.status === :gate
    r.status === :gate || println(r)
    # code in which a promise cannot be excluded: too much of it, or none
    trusts(source, body) = gate("$source\n@own trusted=because g(x::Int) = ($body; nothing)\nf(x::Int) = (g(x); x)", "f, (Int,)")
    many(n) = join(("h$i(x::Int) = x" for i in 1:n), "\n"), join(("h$i(x)" for i in 1:n), "; ")
    @test trusts(many(20)...).status === :gate
    if !FOR_MUTANTS
        r = trusts(many(3001)...)
        @test BorrowCoreTest.phrases(r) == [:not_readable] && occursin("too much code", only(r.refusals)[3].text)
    end
    r = trusts("@generated h(x::Int) = error(\"no code\")", "h(x)")
    @test BorrowCoreTest.phrases(r) == [:not_readable] && occursin(BorrowCoreTest.CORE[].NOT_READABLE_GENERATED, only(r.refusals)[3].text)
end

@testset "`@inbounds` that is never reached" begin
    r = run_check(load_case(Case("dead", :refused, 1, "f, (Vector{Int},)", Symbol[], "", "@borrowck f(v::Vector{Int}) = (throw(1); @inbounds v[1])")), kernel_table(); upto=:gate)
    @test r.status === :refused && BorrowCoreTest.phrases(r) == [:bounds]
end

##########################
# Found by mutants.jl    #
##########################

@testset "why a method cannot be read" begin
    BC = BorrowCoreTest.CORE[]
    mod = Module(:KernelReasons)
    Base.include_string(mod, """
        using Base: @own, @borrowck
        @generated generated(x::Int) = :(x)
        Base.@ccallable kernel_reason_c(x::Int)::Int = x
        Base.@assume_effects :nothrow promise(x::Int) = x
        at_call(x::Int) = Base.@assume_effects :nothrow promise(x)
        nosource(x::Int) = x
        fine(x::Int) = x
        """)
    m(name) = only(invokelatest(methods, invokelatest(getglobal, mod, name)))
    m(:nosource).source = nothing
    text(m) = (r = invokelatest(BC.readable, m); r === nothing ? nothing : (r.phrase, last(split(r.text, "audited: "))))
    @test text(m(:fine)) === nothing
    @test text(m(:generated)) == (:not_readable, BC.NOT_READABLE_GENERATED)
    @test text(m(:nosource)) == (:not_readable, BC.NOT_READABLE_NO_SOURCE)
    @test text(only(methods(isa))) == (:not_readable, BC.NOT_READABLE_NO_SOURCE)     # here there is no field `source`
    @test text(m(:kernel_reason_c)) == (:not_readable, BC.NOT_READABLE_CCALLABLE)
    @test text(m(:promise)) == (:not_readable, BC.NOT_READABLE_PROMISE)
    @test text(m(:at_call)) == (:not_readable, BC.NOT_READABLE_CALL_PROMISE)
    # below a trusted method, the question is only if there is a promise. Without a source there is none that the compiler could use
    @test invokelatest(BC.promise_of, m(:nosource)) === nothing && invokelatest(BC.promise_of, only(methods(isa))) === nothing
    # a method of Julia cannot say that it is to be trusted
    Core.eval(Base, :(@own trusted=because kernel_test_trusted(x::Int) = x))
    how(m) = invokelatest(() -> BC.how_to_read(BC.Kernel(Base.get_world_counter()), m))
    @test endswith(how(only(methods(Base.kernel_test_trusted))).text, BC.NOT_READABLE_TRUSTED)
    Base.delete_method(only(methods(Base.kernel_test_trusted)))
    # a statement with `@inbounds` is the fault of the program, but not if it stands in a method of Julia
    inbounds(m, types) = invokelatest(() -> BC.refusal_inbounds(BC.KFn(BC.FnKey(C.specialize_method(m, types, Core.svec())), 1, nothing), 1)).phrase
    @test inbounds(m(:fine), m(:fine).sig) === :bounds && inbounds(which(sin, (Float64,)), Tuple{typeof(sin),Float64}) === :form
end

@testset "statements that are nearly right" begin
    W, V = Base.Some{Nothing}, UserEmpty
    # an object of Julia with a field, also if there is only one of this type
    @test phrase_of(ask(Any[Expr(:new, W, nothing)], Any[W], Any[FNTYPE])) === :new
    # an object of another kind than a type
    @test phrase_of(ask(Any[Expr(:new, 1)], Any[Any], Any[FNTYPE])) === :new
    # the parts of a tuple with a pointer can be read. The pointer itself is tracked
    @test !is_refused(ask(Any[Expr(:call, getfield, A(2), 1)], Any[Int], Any[FNTYPE, Tuple{Int,Ptr{Int}}]))
    # only the first operand of `getglobal` can be a module
    @test phrase_of(ask(Any[Expr(:call, getglobal, KernelModule, KernelModule)], Any[Any], Any[FNTYPE])) === :operand
    @test ask(Any[Core.GotoNode(1), Core.NewvarNode(Core.SlotNumber(1))], Any[Any, Any], Any[FNTYPE]; idx=2).text |> endswith("NewvarNode")
    @test ask(Any[Expr(:gc_preserve_begin)], Any[Any], Any[FNTYPE]).text |> endswith("gc_preserve_begin")
    # the size of a constant that is not a type and not plain
    @test phrase_of(ask_call(Core.sizeof, Any[K("text")])) === :builtin && !is_refused(ask_call(Core.sizeof, Any[K(Int)]))
    @test phrase_of(ask_call(Core.bitsizeof, Any[K("text")])) === :builtin && !is_refused(ask_call(Core.bitsizeof, Any[K(Int)]))
    # the exception as the operand of `isa` without a type
    @test :builtin in BorrowCoreTest.without_shapes(() -> verdict("f(n::Int) = try; n == 5 && throw(n); 1; catch e; isa(e); 2; end", "f, (Int,)"))
end

@testset "audited code" begin
    BC = BorrowCoreTest.CORE[]
    get1, call = "f(v::Vector{Int}) = v[1]", "f, (Vector{Int},)"
    # the globals of a row
    for (value, known, phrases) in ((sin, true, []), (cos, true, [:closure]), (sin, false, [:closure]))
        table = change_row(3; globals=[BC.RowGlobal(GlobalRef(Base, :sin), known, value)])
        r = gate(get1, call; table)
        @test BorrowCoreTest.phrases(r) == phrases
        @test (phrases == []) == any(e -> e isa BC.BindingUse && e.ref == GlobalRef(Base, :sin), r.ledger.evidence)
    end
    r = gate(get1, call; table=change_row(3; globals=[BC.RowGlobal(GlobalRef(Base, :no_such_name), false, nothing)]))
    @test BorrowCoreTest.phrases(r) == [] && !(nothing in r.ledger.evidence)
    @test verdict(get1, call; table=change_row(3; globals=[BC.RowGlobal(GlobalRef(Base, :no_such_name), true, nothing)])) == [:closure]
    # premises: for the value of an array, for a type that is no concrete one, and for one that nobody knows, also in a handler
    @test verdict(get1, call; table=change_row(3; premises=Tuple{UInt8,Int}[(BC.P_ANY_BITS, 2)])) == []
    @test verdict("f(v::Vector{Bool}) = v[1]", "f, (Vector{Bool},)"; table=change_row(3; premises=Tuple{UInt8,Int}[(BC.P_ANY_BITS, 2)])) == [:premise]
    @test !BC.premise_ok(small_fn(Any[], Any[]), 1, Any[Core.TypeEgal{Vector}], BC.P_ANY_BITS, 1)
    # no reference, and a range whose length is right
    none(T) = BC.premise_ok(small_fn(Any[], Any[]), 1, Any[T], BC.P_NO_REFERENCE, 1)
    for T in Any[Int, Bool, Float64, Tuple{Int,Char}, UnitRange{Int}]
        @test (T, none(T)) == (T, true)
    end
    for T in Any[String, Symbol, Vector{Int}, Any, Integer, Ref{Int}, Tuple{Int,String}, Union{Int,String}]
        @test (T, none(T)) == (T, false)
    end
    counted(t) = invokelatest(BC.countable, t), invokelatest(BC.account_countable, t)
    from(a) = Base.Compiler.PartialStruct(Base.Compiler.fallback_lattice, UnitRange{Int}, Any[a, Int])
    for t in Any[Base.OneTo{Int}, Core.Const(1:0), Core.Const(Base.OneTo(5)), Core.Const(typemin(Int)+1:typemax(Int)), from(Core.Const(1)), from(Core.Const(typemin(Int) + 1))]
        @test (t, counted(t)) == (t, (true, true))
    end
    for t in Any[UnitRange{Int}, Core.Const(typemin(Int):0), Core.Const(typemin(Int):typemax(Int)), from(Core.Const(typemin(Int))), from(Int), UnitRange{Int8}, Base.OneTo{Int8}, StepRange{Int,Int}, Any, Int, Core.Const(1), UnitRange]
        @test (t, counted(t)) == (t, (false, false))
    end
    again = "f(n::Int) = try; n == 5 && throw(n); n; catch; rethrow(); end"
    @test BorrowCoreTest.without_shapes(() -> verdict(again, "f, (Int,)"; table=change_row(15; premises=Tuple{UInt8,Int}[(0x77, 1)]))) == [:premise]
    # Methods of a test with a row for `g`, and `h` below it
    function below(source)
        mod = Module(:KernelBelow)
        Base.include_string(mod, "$source\nf(x::Int) = g(x)")
        ms(name) = isdefinedglobal(mod, name) ? collect(Method, invokelatest(methods, invokelatest(getglobal, mod, name))) : Method[]
        g = only(ms(:g))
        row = invokelatest(BC.mkrow, 1, g, Tuple{g.sig.parameters[1],Any}, BC.L_READ, (:borrow,), :static; below=[ms(:h); ms(:k); which(getproperty, (Module, Symbol))])
        r = run_check(Base.method_instance(invokelatest(getglobal, mod, :f), (Int,)), BC.RowTable([row], BC.Maker[], BC.Need[]); upto=:gate)
        r.status === :error && error(r.text)
        return r
    end
    reasons(source) = (r = below(source); Any[(x[3].phrase, last(split(x[3].text, ": "; limit=2))) for x in r.refusals])
    @test reasons("h(x) = 1\ng(x) = h(x)") == []
    @test reasons("g(x) = (Core.Intrinsics.have_fma(Float64); 1)") == []
    # A name that is a constant stays one in the method that is called. For another name there would be a call of `other`
    names = "k(x) = 1\nother(x) = 1\nh(x, name::Symbol) = name === :a ? k(x) : other(x)\n"
    @test reasons(names * "g(x) = h(x, :a)") == [] && startswith(only(reasons(names * "g(x) = h(x, :b)"))[2], "the method other")
    @test startswith(only(reasons(names * "g(x) = h(x, Core.compilerbarrier(:type, :a)::Symbol)"))[2], "the method other")
    # `(v...,)` calls nothing, but `f(v...)` does
    vector = "g(x) = (v = Core.compilerbarrier(:type, x)::Vector{Symbol}; "
    @test reasons(vector * "(v...,); 1)") == [] && length(reasons("h(xs...) = 1\n" * vector * "h(v...))")) == 1
    @test only(reasons("@generated h(x::Int) = error(\"no code\")\ng(x) = h(x)"))[2] |> startswith("no code for h")
    # one of two functions, and more combinations of types than there are cases
    @test reasons("h(x) = 1\nk(x) = 2\ng(x) = (x === 1 ? h : k)(x)") == []
    @test reasons("h(a, b, c, d, e) = 1\ng(x) = (u = x === 1 ? 0x01 : x; h(u, u, u, u, u))") == []
    if !FOR_MUTANTS
        values = ("1", "0x01", "1.0", "'c'", "nothing")
        calls = vec(["h($(join(xs, ", ")))" for xs in Iterators.product(values, values, values, values, values)])
        @test reasons("h(a, b, c, d, e) = 1\ng(x) = (" * join(calls[1:2900], "; ") * "; 1)") == []
        @test only(reasons("h(a, b, c, d, e) = 1\ng(x) = (" * join(calls, "; ") * "; 1)"))[2] |> startswith("too much code")
    end
    # a method that calls itself is only looked at once
    @test reasons("h(x) = x === 1 ? 1 : h(x)\ng(x) = h(x)") == []
    # the names of C functions
    named(x, name) = BC.is_foreign_name(x, name)
    T(xs...) = Expr(:tuple, xs...)
    @test named(T(QuoteNode(:f)), "f") && named(T(QuoteNode(:f)), "(:f,)") && named(T(QuoteNode(:f), "lib"), BC.str(T(QuoteNode(:f), "lib")))
    @test !named(T(QuoteNode(:f), "lib"), "f") && !named(T("f"), "f") && !named(T(:f), "f") && !named(T(), "f")
    @test !named(S(1), "%1") && !named(QuoteNode(:f), ":f") && !named(Expr(:call, QuoteNode(:f)), "f") && !named(T(S(1)), BC.str(T(S(1)))) && !named(A(2), BC.str(A(2)))
    # the code that the compiler makes for all types, and an operand that is a type
    @test only(reasons("h(x::Type) = 1\nk(x::Int) = 1\nk(x) = h(Union{})\ng(@nospecialize(x)) = k(x)"))[2] |> startswith("an argument is `Union{}`")
    vague = "Core.compilerbarrier(:type, Int)::Some"
    @test only(reasons("const Some = Type{<:Integer}\nh(x) = 1\ng(x) = h($vague)"))[2] |> startswith("a call with a type of which it is not known which one it is")
    @test only(reasons("const Some = Type{<:Integer}\nh(x) = 1\nk(x::Int) = 1\nk(x) = h($vague)\ng(@nospecialize(x)) = k(x)"))[2] |> contains("the compiler makes one code for many types of an argument, and it has a call with a type of which it is not known which one it is")
    # what a call can reach
    row = only(r for r in kernel_table().rows if r.id == 3)
    function follow(types...)
        K = BC.Kernel(Base.get_world_counter())
        K.ledger = BC.Ledger(K.world, BorrowCoreTest.dummy_key(BC), BC.RowTable())
        why = BC.follow_case!(K, Tuple{BC.Row,BC.FnKey}[], row, K.ledger.entry.mi, Any[types...], BC.Operand[BC.Operand(nothing, 0, t) for t in types])
        return why, K.ledger.evidence
    end
    mod = Module(:KernelReached)
    Base.include_string(mod, "abstract type Callable end\nstruct One <: Callable; end\n(::Callable)(x) = 1\nno_method(x::String) = 1")
    abstract_, no_method = invokelatest(getglobal, mod, :Callable), typeof(invokelatest(getglobal, mod, :no_method))
    for F in Any[abstract_, Function, Any, typeof(isa), Core.OpaqueClosure{Tuple{Int},Int}]
        why, evidence = follow(F, Int)
        @test startswith(why, "a call of something that is not known") && isempty(evidence)
    end
    @test startswith(follow(typeof(+), Any, Any)[1], "a call that can reach more than")
    @test follow(typeof(+), Union{}) == (nothing, [])
    # it matters for the answer that there is no method, and that there is one
    @test [(e.method, e.sig) for e in follow(no_method, Int)[2]] == [(nothing, Tuple{no_method,Int})]
    @test [e.method for e in follow(typeof(length), Vector{Int})[2]] == [which(length, (Vector{Int},))]
end

@testset "the code of the compiler" begin
    # `g` has one code for all types
    said(source) = [(x[3].phrase, x[3].text) for x in gate("$source\nf(x::Int) = (g(x); 1)", "f, (Int,)").refusals]
    @test said("h(x) = 1\ng(@nospecialize(x)) = h(1)") == []
    (phrase, text) = first(said("@generated h(x::Int) = error(\"no code\")\ng(@nospecialize(x)) = h(1)"))
    @test phrase === :native && occursin("there is no code for h", text)
    # a method that calls itself is only looked at once
    @test said("h(x) = x === 1 ? 1 : h(x)\ng(@nospecialize(x)) = h(1)") == []
    # two instances of a method that call each other
    @test said("g(x) = x === 1 ? g(1.0) : x === 2.0 ? 1 : g(3)") == []
    # `Union{}` as an argument, below, only below in the code for all types, and as one of many
    for g in ("h(x::Type) = 1\nk(x::Int) = 1\nk(x) = h(Union{})\ng(@nospecialize(x)) = k(x)", "h(x::Type) = 1\ng(@nospecialize(x)) = h(Union{})", "h(xs...) = 1\ng(x) = h(1, 2, 3, 4, 5, 6, 7, 8, Union{})")
        phrase, text = only(said(g))
        @test phrase === :native && occursin("an argument is `Union{}`", text)
    end
    bottom = [(x[3].phrase, x[3].text) for x in gate("g(x::Type) = 1\nf() = (g(Union{}); 1)", "f, ()").refusals]
    @test length(bottom) == 1 && bottom[1][1] === :native && occursin("an argument is `Union{}`", bottom[1][2])
    if !FOR_MUTANTS
        values = ("1", "0x01", "1.0", "'c'", "nothing")
        calls = vec(["h($(join(xs, ", ")))" for xs in Iterators.product(values, values, values, values, values)])
        phrase, text = first(said("h(a, b, c, d, e) = 1\ng(@nospecialize(x)) = (" * join(calls, "; ") * "; 1)"))
        @test phrase === :native && occursin("too much code to look at", text)
    end
end

@testset "code that inference cannot read" begin
    for x in (Expr(:call), Core.GotoNode(99))
        broken = "g(x::Int) = 1\nlet m = only(methods(g)), s = Base.uncompressed_ir(m); s.code[end] = $(x isa Expr ? "Expr(:call)" : "Core.GotoNode(99)"); m.source = s; end"
        @test verdict("$broken\nf(x::Int) = (g(x); 1)", "f, (Int,)") == [:inference]
    end
end

# A trusted method does not speak for a promise about effects of what it calls, however it calls it
@testset "promises below a trusted method" begin
    said(source, g) = verdict("$source\n@own trusted=because g(x::Int) = ($g; nothing)\nf(x::Int) = (g(x); x)", "f, (Int,)")
    for (promise, phrases) in (("", []), ("Base.@assume_effects :total ", [:not_readable]))
        # with an unknown number of elements of `f(x...)`
        @test said("$(promise)h(xs::Int...) = 1", "h(Base.inferencebarrier((x,))::Tuple{Vararg{Int}}...)") == phrases
        # with a builtin function that has the function as an operand
        @test said("$(promise)h(x::Int) = 1", "invokelatest(h, x)") == phrases
        # inference looks at more methods than usually, if a function says so
        many = "abstract type A end\n" * join(("struct T$i <: A; end\n$(i == 20 ? promise : "")h(::T$i; k=1) = 1" for i in 1:20), "\n") * "\nconst TS = A[T20()]"
        @test said("Base.Experimental.@max_methods 30 function h end\n$many", "h(TS[x])") == phrases
        P = "struct P; n::Int; end\n$(promise)(p::P)(x::Int) = 1\nconst M = which(P(1), (Int,))"
        # an object with only plain fields can be called too
        @test said(P, "invoke(P(x), M, 1)") == [:not_readable]       # `invoke` can also have a method that is found nowhere
        @test said(P, "invokelatest(P(x), 1)") == phrases
        # a call with keyword arguments is one of `Core.kwcall`, but inference takes the number of methods of the function
        @test said("Base.Experimental.@max_methods 30 function h end\n$many", "h(TS[x]; k=2)") == phrases
    end
    @test said("", "Core._apply_iterate(iterate)") == [:not_readable]
end

@testset "the entry point" begin
    BC = BorrowCoreTest.CORE[]
    # the types of the entry point have to be known
    @test verdict("f(x) = 1", "f, (Type{<:Integer},)") == [:not_concrete] && verdict("f(x) = 1", "f, (Type,)") == []
    # the code of a module is no method
    thunk = ccall(:jl_new_method_instance_uninit, Ref{Core.MethodInstance}, ())
    thunk.def, thunk.specTypes = @__MODULE__, Tuple{}
    L = BC.check(Base.get_world_counter(), thunk, BC.RowTable())
    @test only(only(L.order).refusals).phrase === :not_readable
end

@testset "the largest number of bodies" begin
    # the body that is the last one can be called again
    calls = join(("g(W{$i}())" for i in 1:200), "; ")
    @test verdict("struct W{N}; end\ng(::W) = 1\nf() = ($calls; g(W{1}()); 1)", "f, ()") == []
end

@testset "size and words" begin
    dir = BorrowCoreTest.COREDIR
    text(f) = read(joinpath(dir, f), String)
    for word in ("effects", "CallInfo", "nameof"), f in ("tables.jl", "kinds.jl", "gate.jl")
        @test !occursin(word, replace(text(f), r"#.*" => "", "NUM_EFFECTS_OVERRIDES" => ""))
    end
    @test !occursin("moduleroot", text("gate.jl")) && !occursin("moduleroot", text("tables.jl"))
    println("lines: ", join((string(f, " ", countlines(joinpath(dir, f))) for f in ("tables.jl", "kinds.jl", "gate.jl", "lower.jl")), ", "))
end

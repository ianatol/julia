# This file is a part of Julia. License is MIT: https://julialang.org/license

# Tests of the validator of early releases, Compiler/src/ssair/borrowck/validate.jl. It does not need the checker, and must not:
#
#     julia test/borrowck/validate.jl [--no-mutants]
#
# `run_cases` runs all programs with one version of the validator and returns the names of those with a wrong answer. The mutants at the end are versions
# with one rule taken out. Each of them must give a wrong answer.
module ValidatorTest

using Test
using Core: SSAValue, Argument, GotoNode, GotoIfNot, ReturnNode, PhiNode, PiNode, PhiCNode, UpsilonNode, EnterNode
const C = Base.Compiler
const I = Core.Intrinsics
const FILE = joinpath(@__DIR__, "..", "..", "Compiler", "src", "ssair", "borrowck", "validate.jl")
const SOURCE = read(FILE, String)

function load_validator(source::String)
    redirect_stderr(devnull) do # "replacing module"
        Base.include_string(C, source, FILE)
    end
    return invokelatest(getglobal, C, :HintValidator)::Module
end

latest(HV::Module, name::Symbol, args...) = invokelatest(invokelatest(getglobal, HV, name), args...)

##################
# Code by hand   #
##################

S(i) = SSAValue(i)
A(i) = Argument(i)
Q(x) = QuoteNode(x)
call(f, args...) = Expr(:call, f, args...)
cfun(name, ret, types, args...) = Expr(:foreigncall, Expr(:tuple, Q(name)), ret, Core.svec(types...), 0, Q(:ccall), args...)
release(m) = cfun(:jl_gc_release_memory, Cint, (Any,), m, m) => Cint
function invoke(f, types, args...)
    tt = Tuple{Core.Typeof(f), types...}
    mi = Base.isdispatchtuple(tt) ? Base.method_instance(f, types) :
        Base.Compiler.specialize_method(only(methods(f, types)), tt, Core.svec())
    return Expr(:invoke, mi, f, args...)
end

const Mem = Memory{Int}
const MRef = MemoryRef{Int}
const P = Ptr{Cvoid}
mutable struct Two; a::Any; b::Any; end
struct Pair2; a::Mem; b::Mem; end
new() = call(Core.memorynew, Mem, 1000) => Mem
newof(T) = call(Core.memorynew, Memory{T}, 1000) => Memory{T}
ref(m, T=MRef) = call(Core.memoryrefnew, m) => T
load(r, T=Int) = call(Core.memoryrefget, r, Q(:not_atomic), true) => T
use(x) = call(Core.donotdelete, x) => Nothing
ret(x=nothing) = ReturnNode(x) => Any
address(r) = call(getfield, r, Q(:ptr_or_offset)) => P

# The code has numbers of statements in jumps, as a `CodeInfo`
function make_ir(argtypes, code)
    ci = copy(only(code_lowered(() -> nothing, ())))
    ci.code = Any[x.first for x in code]
    ci.ssavaluetypes = Any[x.second for x in code]
    ci.ssaflags = zeros(UInt32, length(code))
    ci.debuginfo = Core.DebugInfo(:none)
    ci.slotnames = Symbol[Symbol(:a, k) for k in 0:length(argtypes)]
    ci.slotflags = zeros(UInt8, length(argtypes) + 1)
    return C.inflate_ir(ci, C.VarState[], Any[Nothing, argtypes...])
end
# Like an ordinary refusal, but there is no rule behind it
const FAILED = "the validator failed"
is_release(x) = Meta.isexpr(x, :foreigncall) && x.args[1] == Expr(:tuple, Q(:jl_gc_release_memory))
releases(ir) = Int[i for i in 1:length(ir.stmts) if is_release(ir.stmts[i][:stmt])]

function verdict(HV::Module, ir)
    v = latest(HV, :Validator, C.NativeInterpreter(Base.get_world_counter()))
    return latest(HV, :validate_hints, v, ir, releases(ir))
end

struct Case
    name::String
    keep::Vector{Bool}      # for each release in the code
    argtypes::Vector{Any}
    code::Any               # a vector of `statement => type`, or a function with its argument types
end
yes(name, code...; args=Any[]) = Case(name, [true], args, Any[code...])
no(name, code...; args=Any[]) = Case(name, [false], args, Any[code...])
some(name, keep, code...; args=Any[]) = Case(name, keep, args, Any[code...])

# An operation that makes something from `%1`: a later use of it is refused, an earlier one is not
renames(name, op, T, before...) = [
    yes("$name, used before", new(), before..., op => T, use(S(2 + length(before))), release(S(1)), ret()),
    no("$name, used after", new(), before..., op => T, release(S(1)), use(S(2 + length(before))), ret())]
# An operation with `%1` and `%2` that must not link them, must not put them into OUT, and is a use
only_uses(name, op, T) = [
    yes("$name, before", new(), new(), op => T, release(S(1)), use(S(2)), ret()),
    no("$name, after", new(), new(), release(S(1)), op => T, ret())]
# An operation that links `%1` and `%2`
links(name, op, T) = [
    yes("$name, neither used", new(), new(), op => T, release(S(1)), ret()),
    no("$name, the other one is used", new(), new(), op => T, release(S(1)), use(S(2)), ret())]
# An operation that lets others see `%1`
escapes(name, op, T, before...) = [
    no("$name", new(), before..., op => T, release(S(1)), ret()),
    yes("$name, another memory", new(), before..., op => T, new(), release(S(3 + length(before))), ret())]

const TWO = (new(), new())
const GLOBAL = fill(1.0, 1000)
const EMPTY = Mem()

##############
# Functions  #
##############

@inline drop(v::Vector) = drop(getfield(v, :ref).mem)
@inline drop(m::Memory) = (ccall(:jl_gc_release_memory, Cint, (Any,), m); nothing)

const POOL = Any[]
@noinline nothing_with(x, y) = nothing
@noinline first_of(x, y) = x
@noinline pair_of(x, y) = (x, y)
@noinline put_in(x::Two, y) = (x.a = y; nothing)
@noinline keep(x, y) = (push!(POOL, x); nothing)
@noinline keep_rest(x, ys...) = (x.a = ys[1]; ys[1].a = ys[2]; nothing)
@noinline link_parts(t::Tuple{Two,Two}) = (t[1].a = t[2]; nothing)
@noinline read_rest(x, ys...) = length(ys)
@noinline is_even(x::Two, y, n::Int) = n == 0 ? (x.a = y; true) : is_odd(x, y, n - 1)
@noinline is_odd(x::Two, y, n::Int) = n == 0 ? false : is_even(x, y, n - 1)
@noinline quiet_even(x::Two, y, n::Int) = n == 0 ? true : quiet_odd(x, y, n - 1)
@noinline quiet_odd(x::Two, y, n::Int) = n == 0 ? false : quiet_even(x, y, n - 1)
@noinline rotate(x::Two, y::Two, z::Two, n::Int) = n == 0 ? (x.a = y; nothing) : rotate(y, z, x, n - 1)
@noinline field(@nospecialize(x), s::Symbol) = getfield(x, s)
@noinline boxed(x) = (r = Ref{Any}(x); r)
@noinline fails(x) = throw(x)
@noinline globals() = GLOBAL
@noinline unknown(x) = (Base.inferencebarrier(identity)(x); nothing)
@noinline swallow(x) = try
        Base.inferencebarrier(identity)(1) == 1 ? throw(x) : nothing
    catch e
        e
    end

################################
# One or more for each rule    #
################################

function hand_cases()
    cases = Case[]
    add(x::Case) = push!(cases, x)
    add(x::Vector{Case}) = append!(cases, x)

    ##### Arguments, `return`, jumps
    add(yes("a release", new(), release(S(1)), ret()))
    add(no("argument: the caller still has it", release(A(2)), ret(); args=Any[Mem]))
    add(yes("argument: another memory", new(), release(S(1)), use(A(2)), ret(); args=Any[Mem]))
    add(no("argument: a field", call(getfield, A(2), Q(:ref)) => MRef, call(getfield, S(1), Q(:mem)) => Mem, release(S(2)), ret(); args=Any[Vector{Int}]))
    add(yes("return: another one", new(), new(), release(S(1)), ret(S(2))))
    add(no("return: the memory", new(), release(S(1)), ret(S(1))))
    add(yes("jump: released in one branch, used in the other", new(), GotoIfNot(A(2), 5) => Any, release(S(1)), ret(), use(S(1)), ret(); args=Any[Bool]))
    add(no("jump: released in one branch, used after both", new(), GotoIfNot(A(2), 4) => Any, release(S(1)), use(S(1)), ret(); args=Any[Bool]))
    add(no("jump: the branch with the release comes first", new(), GotoIfNot(A(2), 5) => Any, release(S(1)), GotoNode(6) => Any, use(1), use(S(1)), ret(); args=Any[Bool]))
    add(no("jump: the branch with the release comes first, the other one links something", TWO..., GotoIfNot(A(2), 6) => Any, release(S(1)), GotoNode(7) => Any,
        call(setfield!, A(3), Q(:a), S(2)) => Mem, use(S(2)), use(S(1)), ret(); args=Any[Bool,Two]))
    add(no("jump: a dead condition", new(), call(getfield, S(1), A(2)) => Any, release(S(1)), GotoIfNot(S(2), 6) => Any, ret(), ret(); args=Any[Symbol]))
    add(yes("loop: a new one each time", new(), use(S(1)), release(S(1)), GotoIfNot(A(2), 6) => Any, GotoNode(1) => Any, ret(); args=Any[Bool]))
    add(no("loop: used again the next time", new(), nothing => Nothing, use(S(1)), release(S(1)), GotoIfNot(A(2), 7) => Any, GotoNode(2) => Any, ret(); args=Any[Bool]))
    add(no("loop: released twice", new(), nothing => Nothing, release(S(1)), GotoIfNot(A(2), 6) => Any, GotoNode(2) => Any, ret(); args=Any[Bool]))

    ##### Phi nodes. x = y in a loop: the old x can go, y not
    swap(m) = (new(), PhiNode(Int32[1, 7], Any[S(1), S(3)]) => Mem, new(), release(S(m)), use(S(3)), GotoIfNot(A(2), 8) => Any, GotoNode(2) => Any, ret())
    add(yes("phi: the old one in a loop", swap(2)...; args=Any[Bool]))
    add(no("phi: the new one in a loop", swap(3)...; args=Any[Bool]))
    add(yes("phi: another one in each iteration", new(), PhiNode(Int32[1, 6], Any[S(1), S(4)]) => Mem, use(S(2)), new(), release(S(2)), GotoIfNot(A(2), 2) => Any,
        ret(); args=Any[Bool]))
    add(no("phi: dead on one edge", new(), GotoIfNot(A(2), 5) => Any, release(S(1)), GotoNode(6) => Any, new(),
        PhiNode(Int32[4, 5], Any[S(1), S(5)]) => Mem, use(S(6)), ret(); args=Any[Bool]))
    add(yes("phi: dead on one edge, not used", new(), GotoIfNot(A(2), 5) => Any, release(S(1)), GotoNode(6) => Any, new(),
        PhiNode(Int32[4, 5], Any[S(1), S(5)]) => Mem, ret(); args=Any[Bool]))
    add(no("phi: a shared literal on one edge", GotoIfNot(A(2), 4) => Any, new(), GotoNode(5) => Any, nothing => Nothing,
        PhiNode(Int32[3, 4], Any[S(2), Q(GLOBAL.ref.mem)]) => Memory, call(typeassert, S(5), Mem) => Mem, release(S(6)), ret(); args=Any[Bool]))
    add(no("join: linked on one path", TWO..., GotoIfNot(A(2), 5) => Any, call(setfield!, A(3), Q(:a), S(1)) => Mem, release(S(1)), ret(); args=Any[Bool,Two]))

    ##### The default
    add(escapes("default: an unknown C function", cfun(:my_function, Cvoid, (Any,), S(1)), Nothing))
    add(escapes("default: a call that is not resolved", call(Q(identity), S(1)), Any))
    add(escapes("default: `finalizer`", call(Core.finalizer, Q(identity), S(1)), Nothing))
    add(escapes("default: `memoryrefunset!`", call(Core.memoryrefunset!, S(2), Q(:not_atomic), true), Nothing, ref(S(1))))
    add(escapes("default: `svec`", call(Core.svec, S(1)), Core.SimpleVector))
    add(escapes("default: `invokelatest`", call(Core.invokelatest, Q(identity), S(1)), Any))
    add(escapes("default: an unknown kind of expression", Expr(:something, S(1)), Any))
    add(escapes("default: `llvmcall`", call(I.llvmcall, "", Cvoid, Tuple{Any}, S(1)), Nothing))
    add(no("default: the result is outside", new(), call(Q(identity), 1) => Any, call(setfield!, S(2), Q(:a), S(1)) => Mem, release(S(1)), ret()))
    add(yes("default: the result is not linked with what others do not see", new(), call(Q(identity), 1) => Any, use(S(2)), release(S(1)), ret()))

    ##### Names for the same thing
    add(renames("getfield", call(getfield, S(2), Q(:mem)), Mem, ref(S(1))))
    add(renames("typeassert", call(typeassert, S(1), Mem), Mem))
    add(renames("PiNode", PiNode(S(1), Mem), Mem))
    add(renames("ifelse", call(Core.ifelse, true, S(1), S(2)), Mem, new()))
    add(renames("compilerbarrier", call(Core.compilerbarrier, Q(:type), S(1)), Any))
    add(renames("memoryrefnew", call(Core.memoryrefnew, S(1)), MRef))
    add(renames("tuple", call(tuple, S(1), 1), Tuple{Mem,Int}))
    add(renames("new, immutable", Expr(:new, Pair2, S(1), S(1)), Pair2))
    add(yes("memoryrefget: before", new(), ref(S(1)), load(S(2)), release(S(1)), ret(S(3))))
    add(no("memoryrefget: after", new(), ref(S(1)), release(S(1)), load(S(2)), ret()))
    add(no("memoryrefget: an element leads to what is stored", newof(Any), ref(S(1), MemoryRef{Any}), new(),
        call(Core.memoryrefset!, S(2), S(3), Q(:not_atomic), true) => Mem, load(S(2), Any), release(S(3)), use(S(5)), ret()))
    add(yes("memoryrefget: an element, used before", newof(Any), ref(S(1), MemoryRef{Any}), new(),
        call(Core.memoryrefset!, S(2), S(3), Q(:not_atomic), true) => Mem, load(S(2), Any), use(S(5)), release(S(3)), ret()))
    add(yes("dead: a field, `===`, `PiNode`", new(), ref(S(1)), release(S(1)), call(getfield, S(1), Q(:length)) => Int, call(getfield, S(2), Q(:mem)) => Mem,
        call(===, S(5), S(1)) => Bool, PiNode(S(1), Mem) => Mem, ret(S(4))))
    add(no("dead: a field, and then the data", new(), ref(S(1)), release(S(1)), call(getfield, S(2), Q(:mem)) => Mem, ref(S(4)), ret()))
    add(no("dead: a `PiNode`, and then the data", new(), release(S(1)), PiNode(S(1), Mem) => Mem, ref(S(3)), ret()))
    add(no("dead: the name of a field", new(), release(S(1)), call(getfield, A(2), S(1)) => Any, ret(); args=Any[Two]))
    # an address
    add(no("a `Ptr` from memory is outside", newof(Ptr{Int}), ref(S(1), MemoryRef{Ptr{Int}}), load(S(2), Ptr{Int}), new(),
        Expr(:new, Two, S(3), S(4)) => Two, release(S(4)), ret()))
    add(yes("a `Ptr` from memory, not linked", newof(Ptr{Int}), ref(S(1), MemoryRef{Ptr{Int}}), load(S(2), Ptr{Int}), new(), release(S(4)), ret()))

    ##### New objects
    add(yes("tuple: the other part is used", TWO..., call(tuple, S(1), S(2)) => Tuple{Mem,Mem}, release(S(1)), use(S(2)), ret()))
    add(no("tuple: a part is taken out after", TWO..., call(tuple, S(1), S(2)) => Tuple{Mem,Mem}, release(S(1)), call(getfield, S(3), 2) => Mem, use(S(5)), ret()))
    add(yes("new, immutable: the other part is used", TWO..., Expr(:new, Pair2, S(1), S(2)) => Pair2, release(S(1)), use(S(2)), ret()))
    add(links("new, mutable", Expr(:new, Two, S(1), S(2)), Two))
    add(no("new, mutable: the object is used", TWO..., Expr(:new, Two, S(1), S(2)) => Two, release(S(1)), use(S(3)), ret()))
    add(links("new: the type is not known", Expr(:new, A(2), S(1), S(2)), Any))
    add(yes("memorynew: two are not linked", TWO..., release(S(1)), use(S(2)), ret()))
    add(yes("setfield!: another object", TWO..., Expr(:new, Two, 1, 2) => Two, call(setfield!, S(3), Q(:a), S(1)) => Mem, release(S(2)), use(S(3)), ret()))
    add(no("setfield!: the object is used", new(), Expr(:new, Two, 1, 2) => Two, call(setfield!, S(2), Q(:a), S(1)) => Mem, release(S(1)), use(S(2)), ret()))
    add(no("setfield!: into an argument", new(), call(setfield!, A(2), Q(:a), S(1)) => Mem, release(S(1)), ret(); args=Any[Two]))
    add(no("setfield!: the result is the value", new(), Expr(:new, Two, 1, 2) => Two, call(setfield!, S(2), Q(:a), S(1)) => Mem, release(S(1)), use(S(3)), ret()))
    add(no("setfield!: into a field of a type", new(), call(setfield!, Mem, Q(:a), S(1)) => Mem, release(S(1)), ret()))
    add(no("memoryrefset!: the container is used", new(), newof(Any), ref(S(2), MemoryRef{Any}), call(Core.memoryrefset!, S(3), S(1), Q(:not_atomic), true) => Mem,
        release(S(1)), use(S(2)), ret()))
    add(yes("memoryrefset!: a number", TWO..., ref(S(2)), call(Core.memoryrefset!, S(3), 1, Q(:not_atomic), true) => Int, release(S(1)), use(S(2)), ret()))

    ##### Only uses
    add(only_uses("===", call(===, S(1), S(2)), Bool)[1])
    for (name, f, T) in (("isa", isa, Bool), ("<:", <:, Bool), ("donotdelete", Core.donotdelete, Nothing), ("isdefined", isdefined, Bool))
        add(only_uses(name, call(f, S(1), S(2)), T))
    end
    for (name, f, T) in (("typeof", typeof, DataType), ("sizeof", Core.sizeof, Int), ("nfields", nfields, Int))
        add(only_uses(name, call(f, S(1)), T))
    end
    for (name, op, T) in (("memoryrefoffset", call(Core.memoryrefoffset, S(2)), Int), ("memoryref_isassigned", call(Core.memoryref_isassigned, S(2), Q(:not_atomic), true), Bool))
        add(yes("$name, before", new(), ref(S(1)), op => T, release(S(1)), ret()))
        add(no("$name, after", new(), ref(S(1)), release(S(1)), op => T, ret()))
    end
    add(yes("throw: another one", TWO..., release(S(1)), call(throw, S(2)) => Union{}, ReturnNode() => Union{}))
    add(no("throw: a dead one", new(), release(S(1)), call(throw, S(1)) => Union{}, ReturnNode() => Union{}))
    for head in (:static_parameter, :boundscheck, :leave, :pop_exception, :loopinfo, :meta, :isdefined, :throw_undef_if_not)
        head in (:leave, :pop_exception) && continue    # they have no operand that can be dead; see `try`
        add(only_uses(string(head), Expr(head, S(1), S(2)), Nothing))
    end

    ##### Shared objects
    add(no("a literal", new(), call(setfield!, Q(Two(1, 2)), Q(:a), S(1)) => Mem, release(S(1)), ret()))
    add(no("a literal without quotes", new(), Expr(:new, Two, S(1), Two(1, 2)) => Two, release(S(1)), ret()))
    add(no("a literal is released", PiNode(Q(GLOBAL.ref.mem), Memory{Float64}) => Memory{Float64}, release(S(1)), ret()))
    add(yes("harmless literals", new(), call(tuple, S(1), 1, "text", Q(:a), Mem, EMPTY, Main, nothing) => Any, release(S(1)), ret()))
    add(no("a global", call(getfield, GlobalRef(@__MODULE__, :GLOBAL), Q(:ref)) => MemoryRef{Float64}, call(getfield, S(1), Q(:mem)) => Memory{Float64}, release(S(2)), ret()))
    add(no("a global as a statement", GlobalRef(@__MODULE__, :GLOBAL) => Vector{Float64}, call(getfield, S(1), Q(:ref)) => MemoryRef{Float64},
        call(getfield, S(2), Q(:mem)) => Memory{Float64}, release(S(3)), ret()))
    add(no("a constant that inference knows", new(), PiNode(S(1), Mem) => Core.Const(Mem(undef, 3)), release(S(2)), ret()))
    add(yes("an empty `Memory` that inference knows", new(), PiNode(S(1), Mem) => Core.Const(EMPTY), release(S(2)), ret()))
    add(no("a field of a module", call(getfield, Main, Q(:x)) => Mem, release(S(1)), ret()))
    add(no("a field of something that should have none", call(getfield, A(2), 1) => Mem, release(S(1)), ret(); args=Any[Tuple{Int}]))
    add(no("a field of what may be a module", call(Core.compilerbarrier, Q(:type), Main) => Any, call(getfield, S(1), Q(:x)) => Mem, release(S(2)), ret()))
    add(no("a field of what may be a type", call(Core.compilerbarrier, Q(:type), Mem) => Any, new(), call(setfield!, S(1), Q(:x), S(2)) => Mem, release(S(2)), ret()))
    add(no("getglobal", call(getglobal, Main, Q(:x)) => Mem, release(S(1)), ret()))

    ##### Preserve
    preserve(k, T=Any) = (x = Any[new(), ref(S(1)), Expr(:gc_preserve_begin, S(2)) => T, use(1), Expr(:gc_preserve_end, S(3)) => Nothing, use(1), ret()]; x[k] = release(S(1)); x)
    add(no("release before the end of a preserve", preserve(4)...))
    add(no("release before the end of a preserve, whatever type the token has", preserve(4, Nothing)...))
    add(yes("release after the end of a preserve", preserve(6)...))

    ##### Numbers and addresses
    base = (new(), ref(S(1)), address(S(2)))
    add(yes("intrinsics on numbers", new(), call(I.add_int, A(2), 1) => Int, call(I.sitofp, Float64, S(2)) => Float64, release(S(1)), ret(S(3)); args=Any[Int]))
    for (name, op, T) in (("bitcast", call(I.bitcast, Ptr{Int}, S(3)), Ptr{Int}), ("add_ptr", call(I.add_ptr, S(3), 8 % UInt), P), ("sub_ptr", call(I.sub_ptr, S(3), 8 % UInt), P))
        add(yes("$name: used before", base..., op => T, use(S(4)), release(S(1)), ret()))
        add(no("$name: used after", base..., op => T, release(S(1)), use(S(4)), ret()))
    end
    add(no("a number from an address", base..., call(I.bitcast, UInt, S(3)) => UInt, release(S(1)), ret()))
    add(no("a comparison of addresses", base..., call(I.ult_int, S(3), S(3)) => Bool, release(S(1)), ret()))
    add(no("an address from a number is outside", new(), call(I.bitcast, Ptr{Int}, A(2)) => Ptr{Int}, Expr(:new, Two, S(1), S(2)) => Two, release(S(1)), ret(); args=Any[UInt]))
    pint = call(I.bitcast, Ptr{Int}, S(3)) => Ptr{Int}
    add(yes("pointerref: a number, before", base..., pint, call(I.pointerref, S(4), 1, 1) => Int, release(S(1)), ret()))
    add(no("pointerref: a number, after", base..., pint, release(S(1)), call(I.pointerref, S(4), 1, 1) => Int, ret()))
    add(no("pointerref: an object", base..., call(I.bitcast, Ptr{Any}, S(3)) => Ptr{Any}, call(I.pointerref, S(4), 1, 1) => Any, release(S(1)), ret()))
    add(yes("pointerset: a number, before", base..., pint, call(I.pointerset, S(4), 1, 1, 1) => Ptr{Int}, release(S(1)), ret()))
    add(no("pointerset: a number, after", base..., pint, release(S(1)), call(I.pointerset, S(4), 1, 1, 1) => Ptr{Int}, ret()))
    add(no("pointerset: the result is the address", base..., pint, call(I.pointerset, S(4), 1, 1, 1) => Ptr{Int}, release(S(1)), use(S(5)), ret()))
    add(no("pointerset: an object", base..., call(I.bitcast, Ptr{Any}, S(3)) => Ptr{Any}, call(I.pointerset, S(4), S(1), 1, 1) => Ptr{Any}, release(S(1)), ret()))
    # The address of %1 is stored in a `Memory{Ptr}` and read from there as a number
    hide(T) = (new(), ref(S(1)), address(S(2)), newof(P), ref(S(4), MemoryRef{P}), call(Core.memoryrefset!, S(5), S(3), Q(:not_atomic), true) => P,
        address(S(5)), call(I.bitcast, Ptr{T}, S(7)) => Ptr{T}, call(I.pointerref, S(8), 1, 1) => T, release(S(1)), ret(S(9)))
    add(no("an address that is read as a number", hide(UInt)...))
    add(no("an address that is read as an address", hide(P)...))
    add(no("pointerref: the address comes from the caller", call(I.pointerref, A(2), 1, 1) => Int, new(), Expr(:new, Two, S(2), A(2)) => Two, release(S(2)), ret(); args=Any[Ptr{Int}]))

    ##### C functions
    four = (new(), ref(S(1)), address(S(2)), new(), ref(S(4)), address(S(5)))
    types = (P, P, Csize_t)
    for name in (:memmove, :memcpy, :memcmp)
        T = name === :memcmp ? Cint : P
        op = cfun(name, T, types, S(3), S(6), UInt(8)) => T
        add(yes("$name: before", four..., op, release(S(1)), use(S(4)), ret()))
        add(no("$name: the first after", four..., release(S(1)), op, ret()))
        add(no("$name: the second after", four..., release(S(4)), op, ret()))
        name === :memcmp || add(no("$name: the result after", four..., op, release(S(1)), use(S(7)), ret()))
        add(no("$name: other types", four..., cfun(name, T, (P, P, Cint), S(3), S(6), Int32(8)) => T, release(S(1)), ret()))
    end
    add(no("memmove: with a library", four..., (x = cfun(:memmove, P, types, S(3), S(6), UInt(8)); x.args[1] = Expr(:tuple, Q(:memmove), "libm"); x) => P, release(S(1)), ret()))
    add(no("memmove: with varargs", four..., (x = cfun(:memmove, P, types, S(3), S(6), UInt(8)); x.args[4] = 2; x) => P, release(S(1)), ret()))
    add(no("memmove: another convention", four..., (x = cfun(:memmove, P, types, S(3), S(6), UInt(8)); x.args[5] = Q(:llvmcall); x) => P, release(S(1)), ret()))
    add(no("memmove: elements with names", new(), ref(S(1)), address(S(2)), newof(P), ref(S(4), MemoryRef{P}), address(S(5)),
        cfun(:memmove, P, types, S(3), S(6), UInt(8)) => P, release(S(1)), ret()))
    add(no("memmove: from an address that is not known", four[1:3]..., cfun(:memmove, P, types, S(3), A(2), UInt(8)) => P, release(S(1)), ret(); args=Any[P]))
    add(yes("memmove: from a string", four[1:3]..., cfun(:jl_string_ptr, Ptr{UInt8}, (Any,), "text") => Ptr{UInt8}, call(I.bitcast, P, S(4)) => P,
        cfun(:memmove, P, types, S(3), S(5), UInt(4)) => P, release(S(1)), ret()))
    add(yes("memset: before", base..., cfun(:memset, P, (P, Cint, Csize_t), S(3), Int32(0), UInt(8)) => P, release(S(1)), ret()))
    add(no("memset: the result after", base..., cfun(:memset, P, (P, Cint, Csize_t), S(3), Int32(0), UInt(8)) => P, release(S(1)), use(S(4)), ret()))
    p8 = call(I.bitcast, Ptr{UInt8}, S(3)) => Ptr{UInt8}
    find = cfun(:memchr, Ptr{UInt8}, (Ptr{UInt8}, Int32, Csize_t), S(4), Int32(0), UInt(8)) => Ptr{UInt8}
    add(yes("memchr: before", base..., p8, find, release(S(1)), ret()))
    add(no("memchr: the result after", base..., p8, find, release(S(1)), use(S(5)), ret()))
    len = cfun(:strlen, Csize_t, (Ptr{UInt8},), S(4)) => Csize_t
    add(yes("strlen: before", base..., p8, len, release(S(1)), ret()))
    add(no("strlen: after", base..., p8, release(S(1)), len, ret()))
    alloc(T) = cfun(:jl_alloc_genericmemory, Ref{T}, (Any, Csize_t), T, UInt(1000)) => T
    add(yes("jl_alloc_genericmemory", alloc(Mem), release(S(1)), ret()))
    add(no("jl_alloc_genericmemory: elements with names", alloc(Memory{Any}), release(S(1)), ret()))
    slice(m, p) = cfun(:jl_genericmemory_copy_slice, Ref{Mem}, (Any, P, Csize_t), m, p, UInt(8)) => Mem
    add(some("jl_genericmemory_copy_slice", [true, true], base..., slice(S(1), S(3)), release(S(1)), use(S(4)), release(S(4)), ret()))
    add(no("jl_genericmemory_copy_slice: an address that is not known", new(), slice(S(1), A(2)), release(S(1)), ret(); args=Any[P]))
    add(yes("jl_alloc_string", new(), cfun(:jl_alloc_string, Ref{String}, (Csize_t,), UInt(8)) => String, Expr(:new, Two, S(1), S(2)) => Two, release(S(1)), ret()))
    add(no("jl_alloc_string: other types", new(), cfun(:jl_alloc_string, Ref{String}, (Any,), 8) => String, Expr(:new, Two, S(1), S(2)) => Two, release(S(1)), ret()))
    copyto(m, p) = cfun(:jl_genericmemory_copyto, Cvoid, (Any, P, Any, P, Int), S(1), S(3), m, p, 8) => Nothing
    add(yes("jl_genericmemory_copyto: before", four..., copyto(S(4), S(6)), release(S(1)), use(S(4)), ret()))
    add(no("jl_genericmemory_copyto: after", four..., release(S(4)), copyto(S(4), S(6)), ret()))
    add(no("jl_genericmemory_copyto: elements with names", new(), ref(S(1)), address(S(2)), newof(Any), ref(S(4), MemoryRef{Any}), address(S(5)), copyto(S(4), S(6)), release(S(1)), ret()))

    ##### `:invoke` and summaries
    obj = Expr(:new, Two, 1, 2) => Two
    inv(f, T, args...; types=(Two, Mem)) = invoke(f, types, args...) => T
    add(yes("invoke: keeps nothing", new(), obj, inv(nothing_with, Nothing, S(2), S(1)), release(S(1)), use(S(2)), ret()))
    add(no("invoke: after", new(), obj, release(S(1)), inv(nothing_with, Nothing, S(2), S(1)), ret()))
    add(no("invoke: links its arguments", new(), obj, inv(put_in, Nothing, S(2), S(1)), release(S(1)), use(S(2)), ret()))
    add(yes("invoke: links its arguments, neither used", new(), obj, inv(put_in, Nothing, S(2), S(1)), release(S(1)), ret()))
    add(no("invoke: keeps an argument", new(), obj, inv(keep, Nothing, S(1), S(2); types=(Mem, Two)), release(S(1)), ret()))
    add(yes("invoke: keeps the other argument", new(), obj, inv(keep, Nothing, S(2), S(1)), release(S(1)), ret()))
    add(no("invoke: the result is an argument", TWO..., inv(first_of, Mem, S(1), S(2); types=(Mem, Mem)), release(S(1)), use(S(3)), ret()))
    add(yes("invoke: the result is the other argument", TWO..., inv(first_of, Mem, S(1), S(2); types=(Mem, Mem)), release(S(2)), use(S(3)), ret()))
    add(yes("invoke: the result has both, which are not linked", TWO..., inv(pair_of, Tuple{Mem,Mem}, S(1), S(2); types=(Mem, Mem)), release(S(1)), use(S(2)), ret()))
    add(no("invoke: the result has both", TWO..., inv(pair_of, Tuple{Mem,Mem}, S(1), S(2); types=(Mem, Mem)), release(S(1)), use(S(3)), ret()))
    add(no("invoke: the same object twice, linked", new(), obj, Expr(:new, Two, S(2), 1) => Two, inv(put_in, Nothing, S(3), S(1)), release(S(1)), use(S(2)), ret()))
    add(no("invoke: the result is a global", inv(globals, Vector{Float64}; types=()), call(getfield, S(1), Q(:ref)) => MemoryRef{Float64},
        call(getfield, S(2), Q(:mem)) => Memory{Float64}, release(S(3)), ret()))
    add(yes("invoke: the result is new", new(), inv(boxed, Base.RefValue{Any}, S(1); types=(Mem,)), use(S(2)), release(S(1)), ret()))
    add(no("invoke: something new leads to the argument", new(), inv(boxed, Base.RefValue{Any}, S(1); types=(Mem,)), release(S(1)), use(S(2)), ret()))
    add(yes("invoke: does not return", TWO..., GotoIfNot(A(2), 6) => Any, inv(fails, Union{}, S(1); types=(Mem,)), ReturnNode() => Union{}, release(S(1)), ret(); args=Any[Bool]))
    add(no("invoke: does not return, after", new(), release(S(1)), inv(fails, Union{}, S(1); types=(Mem,)), ReturnNode() => Union{}))
    add(no("invoke: calls something unknown", new(), inv(unknown, Nothing, S(1); types=(Mem,)), release(S(1)), ret()))
    add(no("invoke: catches its argument", new(), inv(swallow, Any, S(1); types=(Mem,)), release(S(1)), ret()))
    # two things in one argument
    pair(T) = (obj, new(), Expr(:new, Two, S(2), 2) => Two)
    add(no("invoke: links two parts of a tuple", pair(1)..., call(tuple, S(1), S(3)) => Tuple{Two,Two}, inv(link_parts, Nothing, S(4); types=(Tuple{Two,Two},)), release(S(2)), use(S(1)), ret()))
    add(yes("no call: two parts of a tuple", pair(1)..., call(tuple, S(1), S(3)) => Tuple{Two,Two}, release(S(2)), use(S(1)), ret()))
    add(no("invoke: links two of the last arguments", obj, new(), Expr(:new, Two, S(2), 2) => Two, obj,
        inv(keep_rest, Nothing, S(4), S(1), S(3); types=(Two, Two, Two)), release(S(2)), use(S(1)), ret()))
    add(yes("invoke: many arguments, keeps nothing", obj, new(), inv(read_rest, Int, S(1), S(2); types=(Two, Mem)), release(S(2)), use(S(1)), ret()))
    # recursion
    add(no("invoke: two methods that call each other", new(), obj, inv(is_even, Bool, S(2), S(1), A(2); types=(Two, Mem, Int)), release(S(1)), use(S(2)), ret(); args=Any[Int]))
    add(no("invoke: two methods that call each other, the other one first", new(), obj, inv(is_odd, Bool, S(2), S(1), A(2); types=(Two, Mem, Int)), release(S(1)), use(S(2)), ret(); args=Any[Int]))
    add(yes("invoke: two methods that call each other and keep nothing", new(), obj, inv(quiet_even, Bool, S(2), S(1), A(2); types=(Two, Mem, Int)), release(S(1)), use(S(2)), ret(); args=Any[Int]))
    add(no("invoke: linked in the third round", pair(1)..., obj, inv(rotate, Nothing, S(1), S(4), S(3), A(2); types=(Two, Two, Two, Int)), release(S(2)), use(S(1)), ret(); args=Any[Int]))
    # A module or a type as `Any`: its fields are globals
    add(no("invoke: a field of a module that is passed as `Any`", inv(field, Any, @__MODULE__, Q(:GLOBAL); types=(Any, Symbol)), PiNode(S(1), Vector{Float64}) => Vector{Float64},
        call(getfield, S(2), Q(:ref)) => MemoryRef{Float64}, call(getfield, S(3), Q(:mem)) => Memory{Float64}, release(S(4)), ret()))
    add(no("invoke: not a method", new(), Expr(:invoke, Q(identity), Q(identity), S(1)) => Nothing, release(S(1)), ret()))
    add(no("invoke: wrong number of arguments", new(), Expr(:invoke, Base.method_instance(nothing_with, (Two, Mem)), nothing_with, S(1)) => Nothing, release(S(1)), ret()))

    ##### `try`
    attempt(body, handler...) = (new(), EnterNode(6) => Any, body, Expr(:leave, S(2)) => Any, GotoNode(7 + length(handler)) => Any,
        Expr(:pop_exception, S(2)) => Any, handler..., release(S(1)), ret())
    add(yes("try: not used in it", attempt(use(1))...))
    add(no("try: used in it", attempt(use(S(1)))...))
    add(no("try: used in it, and only in a comparison", attempt(call(===, S(1), 1) => Bool)...))
    add(no("try: in it", new(), EnterNode(6) => Any, release(S(1)), Expr(:leave, S(2)) => Any, GotoNode(7) => Any, Expr(:pop_exception, S(2)) => Any, ret()))
    add(no("try: a new one in it", EnterNode(6) => Any, new(), release(S(2)), Expr(:leave, S(1)) => Any, GotoNode(7) => Any, Expr(:pop_exception, S(1)) => Any, ret()))
    add(no("try: made in it, released after it", EnterNode(5) => Any, new(), Expr(:leave, S(1)) => Any, GotoNode(6) => Any, ReturnNode() => Union{}, release(S(2)), ret()))
    add(no("try: an operation in it, seen by the handler", TWO..., EnterNode(8) => Any, Expr(:new, Two, S(1), S(2)) => Two, use(1), Expr(:leave, S(3)) => Any,
        GotoNode(10) => Any, release(S(1)), Expr(:pop_exception, S(3)) => Any, ret()))
    add(yes("try: a handler, nothing used in it", TWO..., EnterNode(8) => Any, use(1), use(1), Expr(:leave, S(3)) => Any,
        GotoNode(10) => Any, release(S(1)), Expr(:pop_exception, S(3)) => Any, ret()))
    add(no("try: released before it, used in the handler", new(), release(S(1)), EnterNode(7) => Any, use(1), Expr(:leave, S(3)) => Any,
        GotoNode(9) => Any, use(S(1)), Expr(:pop_exception, S(3)) => Any, ret()))
    add(no("the exception", new(), Expr(:the_exception) => Any, call(setfield!, S(2), Q(:a), S(1)) => Mem, release(S(1)), ret()))
    add(no("PhiCNode", new(), UpsilonNode(S(1)) => Mem, PhiCNode(Any[S(2)]) => Mem, release(S(1)), ret()))
    add(no("UpsilonNode", new(), UpsilonNode(S(1)) => Mem, release(S(1)), ret()))
    add(yes("PhiCNode, UpsilonNode: a number", new(), UpsilonNode(1) => Int, PhiCNode(Any[S(2)]) => Int, release(S(1)), ret()))
    add(no("a scope", new(), EnterNode(0, S(1)) => Any, Expr(:leave, S(2)) => Any, release(S(1)), ret()))

    ##### The form of a hint, and several of them
    add(no("form: other types", new(), cfun(:jl_gc_release_memory, Cint, (Ptr{Cvoid},), S(1), S(1)) => Cint, ret()))
    add(no("form: another operand", TWO..., cfun(:jl_gc_release_memory, Cint, (Any,), S(1), S(1), S(2), S(2)) => Cint, ret()))
    add(no("form: not a `Memory`", obj, release(S(1)), ret()))
    add(yes("form: a number at the end", new(), cfun(:jl_gc_release_memory, Cint, (Any,), S(1), S(1), 3) => Cint, ret()))
    add(some("two memories", [true, true], TWO..., release(S(1)), release(S(2)), ret()))
    add(some("the same memory twice: the first is removed", [false, true], new(), release(S(1)), release(S(1)), ret()))
    add(some("one good, one bad", [false, true], TWO..., release(S(1)), use(S(1)), release(S(2)), ret()))
    add(some("two aliases", [false, true], new(), PiNode(S(1), Mem) => Mem, release(S(1)), release(S(2)), ret()))
    return cases
end

##############################################
# Hints that were wrong in earlier versions  #
##############################################

module Cfg; const B = fill(3.0, 5000); end
@noinline cfgB() = getfield(Cfg, :B)
wrong_global() = (b = cfgB(); s = sum(b); drop(b); s)
right_global(n::Int) = (b = fill(3.0, n); s = sum(b); drop(b); s)

mutable struct Store; v::Vector{Float64}; end
@noinline function (c::Store)(v::Vector{Float64}; scale::Float64=1.0)
    c.v = v
    return nothing
end
wrong_functor(n::Int) = (c = Store(Float64[]); v = fill(1.0, n); c(v; scale=1.0); drop(v); w = fill(7.0, n); c.v[1] + 0 * w[1])
right_functor(n::Int) = (c = Store(Float64[]); v = fill(1.0, n); c(v; scale=1.0); w = fill(7.0, n); r = c.v[1] + 0 * w[1]; drop(v); r)

struct Key; k::Vector{Float64}; end
@noinline Base.getindex(t::Tuple{Key,Vector{Float64}}, i::Int) = (push!(POOL, getfield(t, 2)); getfield(t, i))
@noinline total_of(k::Key, v::Vector{Float64}) = (t = (k, v); sum(t[2]) + k.k[1])
wrong_getindex(n::Int) = (k = Key(fill(1.0, n)); v = fill(2.0, n); r = total_of(k, v); drop(v); r)
@noinline total_of2(k::Key, v::Vector{Float64}) = sum(v) + k.k[1]
right_getindex(n::Int) = (k = Key(fill(1.0, n)); v = fill(2.0, n); r = total_of2(k, v); drop(v); r)

struct F; a::Vector{Float64}; end
(f::F)(x) = x + f.a[1]
@noinline Base.Generator(f::F, v::Vector{Float64}) = (push!(POOL, v); Core.invoke(Base.Generator, Tuple{Any,Any}, f, v))
wrong_generator(n::Int) = (f = F(fill(1.0, n)); v = fill(2.0, n); s = 0.0; for x in Base.Generator(f, v); s += x; end; drop(v); s)
struct F2; a::Vector{Float64}; end
(f::F2)(x) = x + f.a[1]
right_generator(n::Int) = (f = F2(fill(1.0, n)); v = fill(2.0, n); s = 0.0; for x in Base.Generator(f, v); s += x; end; drop(v); s)

function wrong_number(n::Int)
    v = fill(n, 1000)
    GC.@preserve v begin
        r = Ref(UInt(pointer(v)))
        push!(POOL, r)
        drop(v)
    end
    return (r[] % Int)
end
right_number(n::Int) = (v = fill(n, 1000); r = GC.@preserve v unsafe_load(pointer(v)); drop(v); r)

@noinline wrong_argument(v::Vector{Int}) = (r = v[1]; drop(v); r)
right_argument(n::Int) = (v = fill(n, 1000); a = wrong_argument2(v); b = v[2]; drop(v); a + b)
@noinline wrong_argument2(v::Vector{Int}) = v[1]

# Ordinary code
sum_and_copy(n::Int) = (v = fill(1.0, n); s = sum(v); w = copy(v); drop(v); r = s + w[1]; drop(w); r)
new_each_time(n::Int) = (s = 0.0; for i in 1:10; v = zeros(n); v[1] = i; s += maximum(v); drop(v); end; s)

const HISTORY = [
    ("a global through `getfield` of a module", wrong_global, right_global, (), (Int,)),
    ("a functor with keywords that keeps its argument", wrong_functor, right_functor, (Int,), (Int,)),
    ("a method for `getindex` of a tuple", wrong_getindex, right_getindex, (Int,), (Int,)),
    ("a method for `Generator`", wrong_generator, right_generator, (Int,), (Int,)),
    ("an address in a number", wrong_number, right_number, (Int,), (Int,)),
    ("an argument that the caller still uses", wrong_argument, right_argument, (Vector{Int},), (Int,)),
]

optimized(f, types) = C.typeinf_ircode(C.NativeInterpreter(Base.get_world_counter()), Base.method_instance(f, types), nothing)[1]

const CASES = hand_cases()
const PROGRAMS = vcat([(name, x[k], x[k+2], k == 2) for x in map(h -> h[2:end], HISTORY) for name in (string(x[1]),) for k in 1:2],
    [("sum_and_copy", sum_and_copy, (Int,), true), ("new_each_time", new_each_time, (Int,), true)])

function run_cases(HV::Module; verbose=false)
    wrong = String[]
    for c in CASES
        ir = make_ir(c.argtypes, c.code)
        got = verdict(HV, ir)
        ((got .=== nothing) == c.keep && !(FAILED in got)) || push!(wrong, string(c.name, ": ", got))
        verbose && println(c.name, ": ", got)
    end
    for (name, f, types, keep) in PROGRAMS
        got = verdict(HV, optimized(f, types))
        (!isempty(got) && !(FAILED in got) && all((got .=== nothing) .== keep)) || push!(wrong, string(f, ": ", got))
        verbose && println(f, ": ", got)
    end
    return wrong
end

###########
# Mutants #
###########

# `old => new` in the source. Each must be noticed by a case above
const MUTANTS = [
    # types and literals
    "t <: Ptr && return false" => "t <: Ptr && return true",
    "(ismutabletype(t) || depth > 8) && return false" => "ismutabletype(t) && return true",
    "is_plain(fieldtype(t, i), depth + 1) || return false" => "nothing",
    "    isconcretetype(t) || return false\n    t <: Ptr" => "    isconcretetype(t) || return true\n    t <: Ptr",
    "maybe_world(@nospecialize t) = typeintersect(t, Union{Type,Module}) !== Union{}" => "maybe_world(@nospecialize t) = false",
    "(x isa Memory && length(x) == 0)" => "x isa Memory",
    "(x isa Memory && length(x) == 0)" => "false",
    "x isa QuoteNode && return is_harmless(x.value) ? 0 : a.out" => "x isa QuoteNode && return 0",
    "is_harmless(t.val) : is_plain(widenconst(t))) ? 0 : a.out" => "true : is_plain(widenconst(t))) ? 0 : a.out",
    "return is_harmless(x) ? 0 : a.out" => "return 0",
    "return t isa Core.Const && !is_harmless(t.val)" => "return false",
    # classes
    "            union!(all, c)\n" => "            push!(kept, c)\n",
    "        is_part(c, out, 0) && continue\n        filter!(d -> !issubset(d, c), out)\n        push!(out, c)" => "nothing",
    "touches(c, from) && push!(c, i)" => "nothing",
    # the way through a method
    "a.is_summary ? push!(classes, BitSet((k,))) : push!(classes[1], k)" => "push!(classes, BitSet((k,)))",
    "a.is_summary ? push!(classes, BitSet((k,))) : push!(classes[1], k)" => "push!(classes[1], k)",
    "isempty(a.uses[i]) || stmt isa PhiNode || merge!(s, vcat(a.uses[i], a.out))" => "nothing",
    "h == 0 || flow!(a, start, work, s, h, 0)" => "nothing",
    "a.named[i] && has_class(s, i) && merge!(s, Int[i, a.out])" => "nothing",
    "touches(c, values[k]) && push!(new, phis[k])" => "nothing",
    "x == 0 && continue\n            has_class(s, x)" => "x == a.out && continue\n            x == 0 && continue\n            has_class(s, x)",
    "for i in phis\n        delete!(new, i)\n    end" => "",
    "union!(dead[k], old.dead[k])" => "nothing",
    "same && return nothing" => "return nothing",
    # uses of something dead
    "if was_dead && !reads_header(a, stmt, f, dead)" => "if false",
    "was_dead && a.named[i] && push!(dead, i)" => "nothing",
    "stmt isa PiNode && return true" => "",
    "f === (===) && return true" => "",
    "f === (===) && return true" => "return true",
    "return !touches(dead, names_of(a, args[3:length(args)])) && !touches(dead, names_of(a, args[1:1]))" => "return true",
    "return !touches(dead, names_of(a, args[3:length(args)])) && !touches(dead, names_of(a, args[1:1]))" => "return false",
    # statements
    "isempty(names) || merge!(s, vcat(names, a.out))" => "nothing",
    "    define!(a, s, i, Int[a.out])\n" => "    define!(a, s, i, Int[])\n",
    "    elseif stmt isa PiNode\n        define!(a, s, i, names_of(a, (stmt.val,)))" => "    elseif stmt isa PiNode\n        define!(a, s, i, Int[])",
    "a.is_summary && isdefined(stmt, :val) && return!(a, s, stmt.val)" => "nothing",
    "stmt isa PhiCNode || stmt isa UpsilonNode || stmt isa EnterNode\n        unknown!(a, s, i, uses)" => "stmt isa PhiCNode || stmt isa UpsilonNode || stmt isa EnterNode\n        define!(a, s, i, uses)",
    "    elseif !(stmt isa Expr)\n        define!(a, s, i, names_of(a, (stmt,)))" => "    elseif !(stmt isa Expr)\n        define!(a, s, i, Int[])",
    "elseif stmt.head === :gc_preserve_begin\n        define!(a, s, i, names_of(a, stmt.args))" => "elseif stmt.head === :gc_preserve_begin\n        define!(a, s, i, Int[])",
    "isexpr(stmt, :gc_preserve_begin) || " => "",
    "        only_uses!(a, s, i)\n    else\n        unknown!(a, s, i, uses)" => "        only_uses!(a, s, i)\n    else\n        nothing",
    "vcat(a.uses[i], a.out))\n\n# The object itself" => "Int[a.out])\n\n# The object itself",
    "is_immutable(widenconst(a.ir.stmts[i][:type])) || merge!(s, names)" => "nothing",
    "is_immutable(widenconst(a.ir.stmts[i][:type])) || merge!(s, names)" => "merge!(s, names)",
    "    define!(a, s, i, names)\n" => "    define!(a, s, i, Int[])\n",
    "        k == 0 || push!(names, k)\n        (k == 0 || maybe_world" => "        (k == 0 || maybe_world",
    "(k == 0 || maybe_world(type_of(a, target))) && push!(names, a.out)" => "k == 0 && push!(names, a.out)",
    "(k == 0 || maybe_world(type_of(a, target))) && push!(names, a.out)" => "maybe_world(type_of(a, target)) && k != 0 && push!(names, a.out)",
    "        merge!(s, names)\n    end\n    define!(a, s, i, names_of(a, (value,)))" => "        merge!(s, names)\n    end\n    define!(a, s, i, Int[])",
    # calls
    "(isempty(from) || maybe_world(t) || !is_immutable(t) && is_ptr(result)) && push!(from, a.out)" => "(maybe_world(t) || !is_immutable(t) && is_ptr(result)) && push!(from, a.out)",
    "(isempty(from) || is_ptr(result)) && push!(from, a.out)" => "isempty(from) && push!(from, a.out)",
    "f === Core.memoryrefget && nargs >= 1\n        from = names_of(a, (args[2],))" => "f === Core.memoryrefget && nargs >= 1\n        from = Int[a.out]",
    "f === tuple\n        define!(a, s, i, names_of(a, args[2:length(args)]))" => "f === tuple\n        define!(a, s, i, Int[])",
    "store!(a, s, i, args[2], args[4])" => "define!(a, s, i, names_of(a, (args[4],)))",
    "store!(a, s, i, args[2], args[3])" => "define!(a, s, i, names_of(a, (args[3],)))",
    "if result <: Ptr && !isempty(from)" => "if !isempty(from)",
    "if result <: Ptr && !isempty(from)" => "if result <: Ptr",
    "nargs == 4) && plain_address(a, args[2])" => "nargs == 4)",
    "isconcretetype(t) && is_plain(t.parameters[1])" => "isconcretetype(t)",
    "=== :ptr_or_offset) && is_plain(element_type(t))" => "=== :ptr_or_offset)",
    # C functions
    "args[4] === 0) || return false" => "args[4] === 0)",
    "convention === :ccall || return false" => "",
    "given[k] === types[k] || return false" => "",
    "isexpr(x, :tuple) && length(x.args) == 1 && (x = x.args[1])" => "isexpr(x, :tuple) && (x = x.args[1])",
    "is_foreign(stmt, :jl_alloc_genericmemory, (Any, Ref{result}), (Any, Csize_t)) && is_plain(element_type(result))" => "is_foreign(stmt, :jl_alloc_genericmemory, (Any, Ref{result}), (Any, Csize_t))",
    "&&\n            plain_address(a, args[7])\n        define!(a, s, i, Int[])" => "\n        define!(a, s, i, Int[])",
    "&& plain_address(a, args[6]) && plain_address(a, args[7]) ||" => "||",
    "define!(a, s, i, names_of(a, (args[6],)))" => "define!(a, s, i, Int[])",
    "is_plain(element_type(type_of(a, args[6]))) && is_plain(element_type(type_of(a, args[8]))) &&\n            plain_address(a, args[7]) && plain_address(a, args[9])" => "true",
    # invokes and summaries
    "    if summary === nothing\n        unknown!(a, s, i, a.uses[i])" => "    if summary === nothing\n        define!(a, s, i, Int[])",
    "m.isva ? length(args) < npos - 1 : length(args) != npos" => "false",
    "        merge!(s, all)\n        npos" => "        npos",
    "push!(names, Int[a.out])" => "push!(names, Int[])",
    "npos + 1 in class && append!(from, all)" => "nothing",
    "k != 0 && k in c && push!(class, npos + 1)" => "nothing",
    "a.out in c && push!(class, npos + 2)" => "nothing",
    "a.n + p in c && push!(class, p)" => "nothing",
    "for d in c.callers\n            push!(work, index[d])\n        end" => "",
    "c.ir === nothing || find_callees!(v, new, c.ir, c)" => "nothing",
    # hints
    "a.refused[k] === nothing && (a.refused[k] = \"something outside may lead to the memory\")" => "nothing",
    "union!(s.dead[k], c)" => "push!(s.dead[k], m)",
    "x === m || x isa Int || return false" => "",
    "isconcretetype(t) && t <: GenericMemory) || return false" => "true) || return false",
    "is_foreign(stmt, :jl_gc_release_memory, (Cint,), (Any,)) || return false" => "",
    "ir.stmts[hints[left[k]]][:stmt] = nothing" => "nothing",
]

function mutate(m::Pair{String,String})
    count(m.first, SOURCE) == 1 || error("a mutant does not fit the source once: ", m.first)
    return replace(SOURCE, m)
end

#############
# The tests #
#############

# What the validator may know besides Base. Nothing here says anything about particular methods
const SHARED = Set([:AbstractInterpreter, :IRCode, :OptimizationState, :WorldRange, :argextype, :cache_owner, :compute_trycatch,
    :get_enter_idx, :gethandler, :run_passes_ipo_safe, :singleton_type, :typeinf_frame, :widenconst])
const FORBIDDEN = r"\b(bck|borrowck|borrowcore|rows?|records?|signatures?|ledgers?|tickets?|gate|kernel|authorize|trusted|readable|maker|makers|reasons?_table)\b|bck_|[@:]own|Base\._|effects"i

# All names are defined, those of the compiler are in the list, and no closure has a box
function check_names(HV::Module)
    bad = String[]
    n = 0
    function walk(@nospecialize(x), where)
        if x isa GlobalRef
            isdefined(x.mod, x.name) || push!(bad, "$where: `$(x.name)` is not defined")
            x.mod === HV && isdefined(HV, x.name) && isdefined(C, x.name) && Base.binding_module(HV, x.name) === C && !(x.name in SHARED) && push!(bad, "$where: `$(x.name)`")
            x.name === :Box && push!(bad, "$where: a boxed variable")
        elseif x isa Expr
            foreach(y -> walk(y, where), x.args)
        elseif x isa Core.CodeInfo
            foreach(y -> walk(y, where), x.code)
        elseif x isa ReturnNode
            isdefined(x, :val) && walk(x.val, where)
        elseif x isa GotoIfNot
            walk(x.cond, where)
        end
    end
    Base.visit(Core.methodtable) do m
        if m isa Method && m.module === HV && isdefined(m, :source) && m.source !== nothing
            n += 1
            walk(Base.uncompressed_ir(m), "$(m.name):$(m.line)")
        end
        true
    end
    return bad, n
end

function used_edges(HV, f, types)
    ir = optimized(f, types)
    v = latest(HV, :Validator, C.NativeInterpreter(Base.get_world_counter()))
    latest(HV, :validate_hints, v, ir, releases(ir))
    return v
end

function run_tests(; mutants::Bool=true)
    @testset "validate" begin
        HV = load_validator(SOURCE)
        @testset "programs" begin
            @test run_cases(HV) == String[]
        end
        @testset "independence" begin
            @test [m.match for m in eachmatch(FORBIDDEN, SOURCE)] == []
            line = match(r"using \.\.Compiler: ([^\n]*,\n[^\n]*)\n", SOURCE)
            @test Set(Symbol.(strip.(split(line[1], ',')))) == SHARED
            @test count("Compiler.", SOURCE) == 0
            bad, n = invokelatest(check_names, HV)
            @test bad == String[]
            @test n > 40
        end
        @testset "edges" begin
            v = used_edges(HV, right_functor, (Int,))
            @test !isempty(v.edges) && !isempty(v.callees)
            @test Base.get_world_counter() in v.worlds
        end
        @testset "failure" begin
            v = latest(HV, :Validator, C.NativeInterpreter(Base.get_world_counter()))
            ir = make_ir(Any[], Any[new(), release(S(1)), ret()])
            check(hints) = latest(HV, :validate_hints, v, ir, hints)
            @test check([2]) == [nothing]
            @test check(Int[]) == []
            @test check([1]) == [FAILED] && check([9]) == [FAILED] && check([2, 2]) == [FAILED, FAILED]
            # an operand that does not exist
            bad = make_ir(Any[], Any[new(), use(S(1)), release(S(1)), ret()])
            bad.stmts[2][:stmt] = call(Core.donotdelete, S(77))
            @test latest(HV, :validate_hints, v, bad, [3]) == [FAILED]
        end
        @testset "limits" begin
            helped = findall(c -> startswith(c.name, "invoke") && all(c.keep) && !occursin("does not return", c.name), CASES)
            @test length(helped) > 5
            for (old, new) in ("MAX_CALLEES = 400 " => "MAX_CALLEES = 0 ", "MAX_ROUNDS = 20 " => "MAX_ROUNDS = 0 ", "MAX_STATEMENTS = 20000 " => "MAX_STATEMENTS = 1 ")
                @test count(old, SOURCE) == 1
                HV2 = load_validator(replace(SOURCE, old => new))
                for k in helped
                    @test !(nothing in verdict(HV2, make_ir(CASES[k].argtypes, CASES[k].code)))
                end
            end
        end
        mutants && @testset "mutants" begin
            survivors = String[]
            for m in MUTANTS
                HV2 = load_validator(mutate(m))
                isempty(run_cases(HV2)) && push!(survivors, m.first * "  ==>  " * m.second)
            end
            @test survivors == String[]
        end
        load_validator(SOURCE)
    end
end

end # module

abspath(PROGRAM_FILE) == @__FILE__() && ValidatorTest.run_tests(; mutants=!("--no-mutants" in ARGS))

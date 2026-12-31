# The type checker (typecheck.jl of the core): that it notices a wrong claim, whatever statement it is about, and that it finds by itself the programs for which inference was wrong.
#
#     julia test/borrowck/core/typecheck.jl [--verbose] [--every]
#
# It is for a process of its own: the last part switches off the other tests that keep inference from being believed, and they stay off.
using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")
load_core()
const BCT = BorrowCoreTest.CORE[]
const CC = Base.Compiler
const TABLE1 = core_table()
const EVERY = "--every" in ARGS     # some minutes
const SAYS = "--verbose" in ARGS
exact(f, ts...) = CC.specialize_method(CC._findsup(Tuple{Core.Typeof(f),ts...}, nothing, Base.get_world_counter())[1])
new_check() = BCT.TypeCheck(Base.get_world_counter(), BCT.KernelInterpreter(Base.get_world_counter()))

# Forms that the small programs do not have
module Forms
mutable struct Mut; x::Int; const y::Any; end
struct Two{T}; a::T; b::Any; end
struct Fn{T}; t::T; end
(f::Fn)(x) = f.t + x
pick(x::Union{Int,Float64,Nothing}) = x === nothing ? 0 : x isa Int ? x + 1 : 2
negated(x::Union{Int,Nothing}) = !(x isa Nothing) ? x : 1
other(x::Union{Int,Nothing}) = x !== nothing ? x : 1
may() = (Base.inferencebarrier(false)::Bool && throw(Base.inferencebarrier(1)); nothing)     # each `try` has a statement of which the compiler knows that it can throw
loop(n::Int) = (s = 0; i = 0; while i < n; s += i; i += 1; end; s)
handler(n::Int) = (y = n; try; may(); y = n; may(); loop(n); may(); catch e; return e isa ErrorException ? y : 7; end; y + 1)
nested(n::Int) = (y = n; try; may(); try; may(); loop(n); catch; z = n + 1; may(); loop(z); end; catch; y += 2; end; y)
finals(n::Int) = (y = n; try; may(); loop(n); finally; y += 1; end; y)
unset(n::Int) = (local y; n > 1 && (y = 1.5 * n); try; may(); loop(n); catch; return @isdefined(y) ? y : 0.5; end; 2.5)
# a variable that is read in a handler, and has another value there if somebody else has another idea of what can throw
varies(n::Int) = (y = n; try; may(); y = n + 1; may(); y = n; catch; return y; end; 0)
varies_unseen(n::Int) = (y = n; try; y = n + 1; loop(n); y = n; may(); catch; return y; end; 0)
varies_undefined(n::Int) = (local y; try; may(); y = n; may(); y = n + 1; catch; return y; end; 0)
varies_next(n::Int) = (y = n; try; try; y = n + 1; may(); y = n; catch; return 5; end; may(); catch; return y; end; 0)
varies_handler(n::Int) = (y = n; try; try; may(); catch; y = n + 1; may(); y = n; end; may(); catch; return y; end; 0)
varies_type(x::Union{Int,Nothing}) = (y = x; try; may(); if x isa Int; y = x; may(); end; may(); catch; return y; end; 0)
varies_not(n::Int) = (y = n; try; try; z = n + 1; may(); z = n; catch; return 5; end; may(); catch; return y; end; 0)
asks(n::Int) = (n > 1 && (y = 1.5); @isdefined(y) ? y : 2.5)
asserts(x::Any) = (y = x::Int; y + 1)
splat(t::Tuple{Int,Int}) = +(t...)
choose(b::Bool, x::Int) = ifelse(b, x, nothing)
makes(x::Int) = (m = Mut(x, 1.5); m.x = 3; m.x)
gives(x::Int) = Two{Int}(x, "a").a
param(x::Two{T}) where T = T
known(x::Two{T}) where T = @isdefined(T)
types(x::Int) = (typeof(x), Two{typeof(x)}, fieldtype(Two{Int}, 1), nfields((x, x)))
fact(n::Int) = n <= 1 ? 1 : n * fact(n - 1)
even(n::Int) = n == 0 ? true : odd(n - 1)
odd(n::Int) = n == 0 ? false : even(n - 1)
calls(x::Int) = Fn(2)(x)
many(x::Int, r::Int...) = length(r) + x
varargs(x::Int) = many(x, 1, x)
checked(x::Int) = Core.Intrinsics.checked_sadd_int(x, 3)
converts(x::Float64) = Core.Intrinsics.fptosi(Int32, x)
memory(n::Int) = (m = Memory{Int}(undef, n); m[1] = 5; m[1])
keyword(; a::Int=1) = a
keywords(x::Int) = keyword() + x
fails(x::Int) = x > 0 ? x : throw(ArgumentError("no"))
end
const FORMS = Any[(Forms.pick, Union{Int,Nothing}), (Forms.pick, Int), (Forms.negated, Union{Int,Nothing}), (Forms.other, Union{Int,Nothing}), (Forms.loop, Int), (Forms.handler, Int), (Forms.nested, Int),
    (Forms.finals, Int), (Forms.unset, Int), (Forms.asks, Int), (Forms.asserts, Any), (Forms.splat, Tuple{Int,Int}), (Forms.choose, Bool, Int), (Forms.makes, Int), (Forms.gives, Int), (Forms.param, Forms.Two{Int}),
    (Forms.known, Forms.Two{Int}), (Forms.types, Int), (Forms.fact, Int), (Forms.even, Int), (Forms.calls, Int), (Forms.varargs, Int), (Forms.checked, Int), (Forms.converts, Float64), (Forms.memory, Int),
    (Forms.keywords, Int), (Forms.fails, Int)]

const CHECK, START = Ref{Any}(nothing), Ref(0)
# What is wrong with a node: a claim that did not stay, or another reason to refuse. `strict` is what native code needs
bad(nd, strict) = !isempty(BCT.typecheck_faults(nd, strict))
# Checks `nd` again, but with other code. All other code is what it was. In the small forms, which call themselves, all of it is checked again. Else this is about one node: the others keep what is confirmed
function again(tc, nd, ir, reads=nd.reads)
    if !WHOLE[]
        # The calls with planted types add code to this check. With too much of it, everything would be refused, and so each error noticed
        tc === CHECK[] || (CHECK[] = tc; START[] = length(tc.order))
        tc.max = START[] + 100
        if length(tc.order) > START[] + 50
            for y in tc.order[START[]+1:end]
                get(tc.nodes, y.key, nothing) === y && delete!(tc.nodes, y.key)
            end
            resize!(tc.order, START[])
        end
        x = BCT.typecheck_new_node!(tc, nd.key, ir, reads, nd.args)
        BCT.typecheck_solve!(tc)
        deleteat!(tc.order, findfirst(y -> y === x, tc.order))
        return x
    end
    t = BCT.TypeCheck(tc.world, tc.interp)
    for x in tc.order
        x.ir === nothing || (t.given[x.key] = (x.ir, x.reads))
    end
    t.given[nd.key] = (ir, reads)
    x = BCT.typecheck_node!(t, nd.key)
    BCT.typecheck_solve!(t)
    return x
end
has_value(@nospecialize(s)) = !(s === nothing || s isa Union{Core.GotoNode,Core.GotoIfNot,Core.ReturnNode,Core.EnterNode} || Meta.isexpr(s, (:leave, :meta, :pop_exception, :throw_undef_if_not)))
form(@nospecialize(s)) = s isa Expr ? s.head : nameof(typeof(s))
# Independent subtype/const check so `wrong_types` does not rely on `BCT.typecheck_le` (the function under test)
function ref_const(@nospecialize(t))
    t isa Core.Const && return t
    (t === Core.TypeofBottom || t === Type{Union{}}) && return Core.Const(Union{})
    t isa Core.TypeEgal && return Core.Const(Base.type_parameter(t))
    t isa DataType && Base.issingletontype(t) && Base.isdefined(t, :instance) && return Core.Const(t.instance)
    return nothing
end
function ref_le(@nospecialize(a), @nospecialize(b))
    (a === b || a === Union{} || b === Any) && return true
    b isa Type && return (a isa Core.Const ? a.val isa b : BCT.typecheck_widen(a) <: b)
    b isa Core.Const && (ca = ref_const(a); return ca !== nothing && ca.val === b.val)
    return false
end
# Types that a statement does not have: those that do not follow from what is confirmed of it
function wrong_types(@nospecialize(t))
    out = Any[]
    for w in Any[Union{}, Core.Const(:planted), Nothing, Int, String, Core.TypeEgal{Int}, Core.Const(77)]
        ref_le(t, w) || push!(out, w)
    end
    c = ref_const(t)
    # nearly right: another value of the same type, and a type that is only a part
    c === nothing || c.val isa Bool && push!(out, Core.Const(!c.val))
    for u in Base.uniontypes(BCT.typecheck_widen(t))
        ref_le(t, u) || push!(out, u)
    end
    BCT.typecheck_widen(t) === Bool && c === nothing && push!(out, Core.Const(true), Core.Const(false))
    return out
end

# A planted type can be true: if nobody uses a result, inference says only `Any`. This asks inference about the call alone, and not the type checker
function true_after_all(nd, @nospecialize(stmt), @nospecialize(w))
    value(x) = BCT.typecheck_operand(CHECK[], nd, x)
    stmt isa Core.UpsilonNode && isdefined(stmt, :val) && BCT.typecheck_const(value(stmt.val)) !== nothing && return BCT.typecheck_le(value(stmt.val), w)
    Meta.isexpr(stmt, :call) || return false
    f = BCT.typecheck_const(value(stmt.args[1]))
    f !== nothing && f.val isa Core.Builtin && return false
    w isa Core.Const && return false
    # (a closure is no constant)
    found = Base.code_typed_by_type(Tuple{Any[BCT.typecheck_widen(value(x)) for x in stmt.args]...})
    return length(found) == 1 && found[1][2] <: BCT.typecheck_widen(w)
end

const FOUND = IdDict{Symbol,Vector{Int}}()  # for each form: how many claims were planted, and how many were noticed
const MISSED = Any[]
const RIGHT = Ref(0)
function plant!(tc, nd, strict)
    ir = nd.ir
    for i in 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        has_value(stmt) && nd.types[i] !== Union{} || continue
        # native code may have a wrong type for an exception that is only tested. (`FORMS` has no other one)
        strict && Meta.isexpr(stmt, :the_exception) && continue
        for w in wrong_types(nd.types[i])
            new = copy(ir)
            new.stmts.type[i] = w
            x = again(tc, nd, new)
            noticed = bad(x, strict) || !strict && x.types[i] !== w
            if !noticed && true_after_all(nd, stmt, w)
                RIGHT[] += 1
                continue
            end
            n = get!(() -> [0, 0], FOUND, form(stmt))
            n[1] += 1
            # noticed: it is refused, or something else than the claim is believed
            noticed ? (n[2] += 1) : push!(MISSED, (nd.key.mi, i, stmt, nd.types[i], w))
        end
    end
end
# What inference took for the types of the variables of the source, and for whom it inferred the methods that are called
function plant_reads!(tc, nd)
    for p in eachindex(nd.reads)
        nd.reads[p] === nothing && continue
        for (k, (v, t)) in enumerate(nd.reads[p]), w in wrong_types(t)
            new = copy(nd.reads)
            new[p] = copy(new[p])
            new[p][k] = (v, w)
            n = get!(() -> [0, 0], FOUND, :variable)
            n[1] += 1
            # (statements that are never reached say nothing)
            bad(again(tc, nd, copy(nd.ir), new), true) ? (n[2] += 1) : push!(MISSED, (nd.key.mi, p, v, t, w))
        end
    end
end
# Code that is not that of the source
const CHANGED = IdDict{Symbol,Vector{Int}}()
const KEPT = Any[]
function change!(tc, nd)
    ir = nd.ir
    function try_it(what, i, f)
        new = copy(ir)
        new.stmts.stmt[i] = f(copy_statement(new.stmts.stmt[i]))
        x = again(tc, nd, new)
        n = get!(() -> [0, 0], CHANGED, what)
        n[1] += 1
        bad(x, false) ? (n[2] += 1) : push!(KEPT, (nd.key.mi, what, i, ir.stmts.stmt[i], new.stmts.stmt[i]))
    end
    for i in 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        if Meta.isexpr(stmt, (:call, :new, :foreigncall, :leave, :pop_exception))
            try_it(:deleted, i, s -> nothing)
        end
        if Meta.isexpr(stmt, (:call, :new))
            for k in 1:length(stmt.args)
                try_it(:operand, i, s -> (s.args[k] = :planted; s))
                # the value of the statement before instead of the right one
                i > 1 && stmt.args[k] !== Core.SSAValue(i - 1) && nd.types[i-1] !== nothing && !same_value(nd, stmt.args[k], Core.SSAValue(i - 1)) && try_it(:other_operand, i, s -> (s.args[k] = Core.SSAValue(i - 1); s))
            end
        elseif stmt isa Core.GotoIfNot
            try_it(:condition, i, s -> Core.GotoIfNot(true, s.dest))
            try_it(:no_jump, i, s -> nothing)
        elseif stmt isa Core.ReturnNode && isdefined(stmt, :val)
            try_it(:return, i, s -> Core.ReturnNode(:planted))
            try_it(:unreachable, i, s -> Core.ReturnNode())
        elseif stmt isa Core.PhiNode
            for k in 1:length(stmt.edges)
                try_it(:phi, i, s -> (isassigned(s.values, k) ? (s.values[k] = :planted) : (s.edges[k] = 0); s))
            end
        elseif stmt isa Core.EnterNode
            try_it(:handler, i, s -> Core.EnterNode(0))
        end
    end
end
copy_statement(@nospecialize(s)) = s isa Expr ? copy(s) : s isa Core.PhiNode ? Core.PhiNode(copy(s.edges), copy(s.values)) : s
# Is this the same value after all? Two constants, or a `pi` node
function same_value(nd, @nospecialize(a), @nospecialize(b))
    tc = CHECK[]
    c, d = BCT.typecheck_const(BCT.typecheck_operand(tc, nd, a)), BCT.typecheck_const(BCT.typecheck_operand(tc, nd, b))
    c !== nothing && d !== nothing && c.val === d.val && return true
    return BCT.typecheck_root(nd.ir, a) === BCT.typecheck_root(nd.ir, b)
end
const WHOLE = Ref(true)

const DONE = IdSet{Any}()
function plant_all!(tc, nd, strict)
    nd.key in DONE && return nothing
    push!(DONE, nd.key)
    @test isempty(BCT.typecheck_faults(nd, strict))
    WHOLE[] && (CHECK[] = tc)
    @test (nd.key, bad(again(tc, nd, copy(nd.ir)), strict)) == (nd.key, false)
    plant!(tc, nd, strict)
    strict ? plant_reads!(tc, nd) : change!(tc, nd)
    return nothing
end

# Programs for which inference is wrong, or whose source has what only the compiler makes. Other tests refuse them (`infer_ir`, the gate, A12). Here these are switched off, so that inference is
# believed: then the programs have to be accepted without A13, which shows that this is a test of it, and refused with it. The full measurement, with some hundred programs, is in interface.md
const BADF = "@noinline @borrowck BAD() = 666\n@borrowck fine() = 1\n@borrowck deep(n::Int) = n <= 0 ? 0 : 1 + deep(n - 1)\n@own v=:move take(v::Vector{Int}) = (v[1] = 99; nothing)\nmacro obj(x) Core.eval(__module__, x) end\n"
const BX = "struct Bx; x::(Tuple{Any, Union{Int8, Pair{Int,T}},Any} where T); end\n"
const V4 = "struct V{T}; n::Int; end\n@borrowck @noinline g(x::T) where T = T === DataType ? BAD() : 5\n"
const CONSTANT = "@borrowck Base.@constprop :aggressive @noinline h(m::Int, n::Int) = (v = [5]; try; m == 1 ? Vector{Int8}(undef, 70368744177664) : throw(1); return v; catch; return 4096; end)\n"
const EARLIER = Any[ # name, what has to be switched off (1: `infer_ir`, 2: gate and A12 too), call, source, is it right?
    ("typeintersect", 1, "f, (Bx,)", BX * "const B1 = Tuple{S,Any,Vector{S}} where S\n@borrowck f(b::Bx) = (x = b.x; if x isa B1; if x isa Union{Tuple{Vector{Int},Pair,Vector{Vector{Int}}},Type{Int}}; return x[2].second[1]; end; end; 0)", false),
    ("typeintersect: right", 1, "f, (Bx,)", BX * "@borrowck f(b::Bx) = (x = b.x; if x isa Tuple{Vector{Int},Pair{Int,Int},Vector{Vector{Int}}}; return 1; end; 0)", true),
    ("a parameter without a value", 1, "f, ()", BADF * "@borrowck @noinline h(x::Tuple{Type{T},Any}) where T = @isdefined(T) ? 7 : BAD()\n@borrowck f() = h((Int, 1))", false),
    ("a parameter without a value, in a try", 1, "f, ()", BADF * "@borrowck @noinline h(x::Tuple{Type{T},Any}) where T = (Core.donotdelete(); try; return T; catch; BAD(); end; Int)\n@borrowck f() = (h((Int, 1)); 1)", false),
    ("a parameter without a value: right", 1, "f, ()", BADF * "@borrowck @noinline h(x::Tuple{T,Any}) where T = @isdefined(T) ? 7 : BAD()\n@borrowck f() = h((Int, 1))", true),
    ("the exception", 1, "f, (Int,)", BADF * "@borrowck f(n::Int) = try; deep(n); catch e; e isa StackOverflowError ? BAD() : 2; end", false),
    ("the exception, after a move", 1, "f, (Int,)", BADF * "@borrowck f(n::Int) = (v = [1]; take(v); try; deep(n); catch e; e isa BorrowCheckError ? 1 : v[1]; end)", false),
    ("an unassigned variable in a handler", 1, "f, (Int,)", "@borrowck f(x::Int) = (local y; try; x > 1 && (y = [5]); catch; end; y[1])", false),    # it is right, but inference is not
    ("a number", 1, "f, (Int,)", "@borrowck f(n::Int) = (y = 1; try; y = n; m = Vector{Int8}(undef, 70368744177664); y = 1; n == m[1] && throw(1); catch; return length(Vector{Int}(undef, y)); end; 0)", false),
    ("a number, in the next handler", 1, "f, (Int,)", "struct E <: Exception; end\n@borrowck function f(n::Int)\n a = () -> Vector{Int8}(undef, 70368744177664)\n u = (m, n) -> (r = Ref(m); r[] == 1 ? length(a()) : throw(E()))\n y = 1000; k = 0\n try\n try\n y = n; k = u(1, n); y = 1000\n catch\n return 0\n end\n n == -7 && throw(E())\n catch\n return length(Vector{Int}(undef, y))\n end\n k\nend", false),
    ("a number: right", 1, "f, (Int,)", "@borrowck f(n::Int) = (y = 1; try; y = n; m = Vector{Int8}(undef, 70368744177664); y = 1; n == m[1] && throw(1); catch; return length(Vector{Int}(undef, n)); end; 0)", true),
    ("the type of an operand", 1, "f, (S, Int)", "struct S; x::Union{Int,Vector{Int}}; end\n@borrowck f(s::S, n::Int) = (x = s.x; try; x isa Int ? Vector{Int8}(undef, 70368744177664) : [1][n]; catch; return x[1]; end; 0)", false),
    ("the code for a constant", 1, "f, (Int,)", CONSTANT * "@borrowck c(m::Int, n::Int) = (x = h(m, n); x isa Int ? x : x[1])\n@borrowck f(n::Int) = c(1, n)", false),
    ("the code for a constant: right", 1, "f, (Int,)", CONSTANT * "@borrowck c(m::Int, n::Int) = (x = h(m, n); x isa Int ? x : x[1])\n@borrowck f(n::Int) = c(n, n)", true),
    ("a test of the exception as a value", 1, "f, (Int,)", "@borrowck f(n::Int) = try; n > 1 && throw(1); Vector{Int8}(undef, 70368744177664); 1; catch e; b = e isa Int; return b ? 1 : 2; end", false),
    ("a handler that is left out", 1, "f, (Int,)", "@borrowck f(n::Int) = try; Vector{Int8}(undef, 70368744177664); 1; catch; 2; end", false),
    ("Argument", 1, "f, (Int,)", BADF * "@borrowck f(x::Int) = (z = @obj(Core.Argument(4)); w = 1; z)", false),
    ("GotoNode", 1, "f, (Int,)", BADF * "@borrowck function f(x::Int)\n v = [1]\n if x > 1\n take(v); z = @obj(Core.GotoNode(4))\n end\n v[1]\nend", false),
    ("ReturnNode", 1, "f, (Int,)", BADF * "@borrowck function f(x::Int)\n v = [1]\n if x > 1\n take(v); z = @obj(Core.ReturnNode())\n end\n v[1]\nend", false),
    ("UpsilonNode", 1, "f, (Int,)", BADF * "@borrowck f(x::Int) = (y = @obj(Core.UpsilonNode(5)); x)", false),
    ("wide native code", 2, "f, ()", BADF * "@borrowck @noinline h(@nospecialize(x::Type{<:Integer})) = typeof((x, 1)) === Tuple{DataType,Int} ? 7 : BAD()\n@borrowck f() = h(Int)", false),
    ("fieldtype", 2, "f, ()", "@borrowck @noinline h(x::Type{<:Type{<:Integer}}) = fieldtype(x, 1) === Int ? 7 : 8\n@borrowck f() = h(Core.TypeEgal{Int})", false),
    ("wide native code: right", 2, "f, ()", BADF * "@borrowck @noinline h(@nospecialize(x::Integer)) = x isa Int ? 7 : BAD()\n@borrowck f() = h(1)", true)]
earlier(call, source) = invokelatest(run_check, load_case(Case("earlier", :may, 1, call, Symbol[], "", source)), TABLE1)

@testset "typecheck" begin

@testset "planted claims" begin
    @testset "forms that are rare" begin
        for (f, ts...) in FORMS, native in (false, true)
            tc = new_check()
            nd = BCT.typecheck_node!(tc, BCT.TypeKey(exact(f, ts...), (), native))
            BCT.typecheck_solve!(tc)
            bad(nd, native) && println("refused: ", f, " ", native, " ", nd.fault, " ", first(BCT.typecheck_faults(nd, native), 3))
            plant_all!(tc, nd, native)
        end
    end
    @testset "a variable in a handler" begin
        for (f, fine) in ((Forms.varies, false), (Forms.varies_unseen, false), (Forms.varies_undefined, false), (Forms.varies_next, false), (Forms.varies_handler, false), (Forms.varies_type, false), (Forms.varies_not, true)), native in (false, true)
            tc = new_check()
            nd = BCT.typecheck_node!(tc, BCT.TypeKey(exact(f, f === Forms.varies_type ? Union{Int,Nothing} : Int), (), native))
            BCT.typecheck_solve!(tc)
            @test (f, native, bad(nd, native)) == (f, native, !fine)
        end
    end
    n = 0
    WHOLE[] = false
    @testset "all statements of the small programs" begin
        for c in vcat(PROGS, example_cases(joinpath(@__DIR__, "..")))
            c.stage == 1 && c.expect === :accepted && !haskey(known_refusals(), c.id) || continue
            r = run_check(load_case(c), TABLE1)
            @test (c.id, r.status) == (c.id, :accepted)
            r.status === :accepted || continue
            n += 1
            w = BCT.AccountWalk(Base.get_world_counter(), r.ledger)
            BCT.account_types!(w)
            for fn in r.ledger.order
                plant_all!(w.types, w.types.nodes[BCT.account_type_key(fn.key)], false)
            end
            # also the native code of all of it
            for nd in (EVERY ? copy(w.types.order) : [])
                nd.key.native && plant_all!(w.types, nd, true)
            end
        end
    end
    println(n, " programs, ", length(DONE), " bodies")
    println(RIGHT[], " planted types were true after all")
    println("wrong types, planted and noticed: ", sort!([k => (v...,) for (k, v) in FOUND]; by=first))
    println("wrong statements, planted and noticed: ", sort!([k => (v...,) for (k, v) in CHANGED]; by=first))
    for x in first(MISSED, SAYS ? 1000 : 20)
        println("not noticed: ", x)
    end
    for x in first(KEPT, SAYS ? 1000 : 20)
        println("not noticed: ", x)
    end
    @test n >= 40
    @test isempty(MISSED)
    @test isempty(KEPT)
    @test FOUND[:variable][1] > 100
    for k in (:call, :new, :PhiNode, :PhiCNode, :UpsilonNode, :PiNode, :GlobalRef, :static_parameter)
        @test get(FOUND, k, [0, 0])[1] > 0
    end
end

@testset "constants of floats" begin
    # A comparison or a conversion of constants is only believed if each rounding mode, and flushing small numbers to zero, gives the same
    I = Core.Intrinsics
    C(x) = Core.Const(x)
    known(f, xs...) = BCT.typecheck_intrinsic(f, Any[C(f), xs...]) isa Core.Const
    value(f, xs...) = BCT.typecheck_intrinsic(f, Any[C(f), xs...]).val
    @test value(I.lt_float, C(1.0), C(2.0)) === true && value(I.eq_float, C(0.0), C(-0.0)) === true && value(I.le_float, C(3f0), C(2f0)) === false
    for x in (NaN, Inf, -Inf, 5e-324, -1e-310, NaN32, Inf32, 1f-45)
        @test !known(I.lt_float, C(x), C(one(x))) && !known(I.eq_float, C(one(x)), C(x)) && !known(I.fptosi, C(Int), C(x))
    end
    @test !known(I.lt_float, C(1.0), Float64) && !known(I.add_float, C(1.0), Float64)
    # Arithmetic only if nothing is rounded, in comparison with numbers of any size. The sign of a zero can depend on the mode
    arithmetic = ((I.add_float, +), (I.sub_float, -), (I.mul_float, *), (I.div_float, /))
    for F in (Float64, Float32)
        special = F[0, -0.0, 1, -1, 2, 3, 0.1, 10, 1/3, floatmax(F), -floatmax(F), floatmin(F), prevfloat(floatmin(F)), nextfloat(F(1)), prevfloat(F(1)), 1 / eps(F), 2 / eps(F), eps(F), Inf, NaN]
        bits = F === Float64 ? UInt64 : UInt32
        pick() = (k = rand(1:4); k == 1 ? rand(special) : k == 2 ? F(rand(-100:100)) : k == 3 ? F(rand(-1000:1000)) * F(2)^rand(-60:60) : reinterpret(F, rand(bits)))
        found = 0
        for _ in 1:5000, (f, op) in arithmetic
            x, y = pick(), pick()
            normal(z) = isfinite(z) && !issubnormal(z)
            r = op(x, y)
            exact = normal(x) && normal(y) && normal(r) && r != 0 && !(op === (/) && y == 0) && op(big(x), big(y)) == r
            if op in (+, -) && exact
                exact = setprecision(() -> op(big(x), big(y)) == r, 5000)
            end
            @test known(f, C(x), C(y)) == exact
            exact && (found += 1; @test value(f, C(x), C(y)) === r)
        end
        @test found > 1000
    end
    @test value(I.neg_float, C(1.0)) === -1.0 && value(I.abs_float, C(-2f0)) === 2f0 && value(I.neg_float, C(0.0)) === -0.0 && value(I.fpext, C(Float64), C(0.1f0)) === Float64(0.1f0)
    @test !known(I.neg_float, C(NaN)) && !known(I.fpext, C(Float64), C(1f-45)) && !known(I.fptrunc, C(Float32), C(0.1)) && !known(I.sqrt_llvm, C(4.0)) && !known(I.muladd_float, C(1.0), C(1.0), C(1.0))
    for (F, n) in ((Float64, 53), (Float32, 24))
        @test value(I.sitofp, C(F), C(3)) === F(3) && value(I.uitofp, C(F), C(0x03)) === F(3)
        @test known(I.sitofp, C(F), C(1 << n)) && known(I.sitofp, C(F), C(-(1 << n))) && !known(I.sitofp, C(F), C(1 << n + 1)) && !known(I.sitofp, C(F), C(typemin(Int)))
        @test known(I.uitofp, C(F), C(UInt(1) << n)) && !known(I.uitofp, C(F), C(typemax(UInt)))
    end
    @test !known(I.sitofp, C(Float16), C(1))
    @test value(I.fptosi, C(Int), C(-3.5)) === -3 && value(I.fptosi, C(Int8), C(127.9)) === Int8(127)
    @test !known(I.fptosi, C(Int8), C(128.0)) && !known(I.fptosi, C(Int), C(2.0^63)) && !known(I.fptosi, C(Int), C(1e300))
    # one operand is enough
    @test value(I.and_int, C(false), Bool) === false && value(I.or_int, Bool, C(true)) === true && !known(I.and_int, C(true), Bool) && !known(I.or_int, C(false), Bool) && !known(I.and_int, C(0), Int)
end

@testset "values that only one object can have" begin
    C, I = CC.Const, Core.Intrinsics
    @test BCT.typecheck_const(Type{Union{}}) == C(Union{}) && BCT.typecheck_const(Core.TypeofBottom) == C(Union{}) && BCT.typecheck_const(Type{Int}) === nothing && BCT.typecheck_const(Core.TypeEgal{Int}) == C(Int)
    # `isdefined`, compared with objects
    for (x, T) in Any[(1:2, UnitRange{Int}), (Ref(1), Base.RefValue{Int}), (Ref{String}(), Base.RefValue{String}), (Ref("a"), Base.RefValue{String}), ((1, "a"), Tuple{Int,String}), ((a=1,), @NamedTuple{a::Int}), (1, Int), (Int, DataType), (Base, Module), (Union{}, Core.TypeofBottom), ("a", String)],
        name in Any[:start, :x, :a, :zzz, 0, 1, 2, 3, -1]
        r = BCT.typecheck_isdefined(T, name)
        @test (T, name, r === Bool || r.val === isdefined(x, name)) == (T, name, true)
    end
    @test BCT.typecheck_isdefined(UnitRange{Int}, :stop) == C(true) && BCT.typecheck_isdefined(Base.RefValue{String}, :x) === Bool && BCT.typecheck_isdefined(UnitRange{Int}, :x) == C(false)
    @test BCT.typecheck_isdefined(Integer, :x) === Bool && BCT.typecheck_isdefined(Tuple{Int}, Symbol) === Bool && BCT.typecheck_isdefined(Union{Int,Base.RefValue{Int}}, :x) === Bool
    # the names of keywords
    names = (:a, :b, :c)
    tuples = Any[(), ((x,) for x in names)..., ((x, y) for x in names for y in names)...]
    @test all(BCT.typecheck_diff(a, b) === Base.diff_names(a, b) for a in tuples for b in tuples)
end

@testset "variables that nobody uses" begin
    s, v = Core.SlotNumber, Core.SSAValue
    idle(code...) = sort!(collect(BCT.typecheck_idle(Any[code...])))
    set(i, x) = Expr(:(=), s(i), x)
    ret = Core.ReturnNode(1)
    @test idle(set(2, 1), s(2), ret) == [2] && idle(set(2, 1), Core.ReturnNode(s(2))) == [] && idle(set(2, 1), Core.GotoIfNot(s(2), 3), ret) == []
    # through other variables and statements
    @test idle(set(2, 1), s(2), set(3, v(2)), set(2, s(3)), ret) == [2, 3] && idle(set(2, 1), s(2), set(3, v(2)), Core.ReturnNode(s(3))) == [] && idle(set(2, 1), s(2), Core.ReturnNode(v(2))) == []
    @test idle(set(2, 1), set(3, s(2)), Expr(:call, sin, s(3)), ret) == [] && idle(set(2, 1), set(3, s(2)), Expr(:isdefined, s(2)), ret) == [3] && idle(set(2, 1), set(3, Expr(:call, sin, s(2))), ret) == [3]
    @test idle(set(2, 1), set(3, Expr(:new, Base.RefValue{Any}, s(2))), ret) == [3] && idle(set(2, 1), Core.EnterNode(3, s(2)), ret) == [] && idle(set(2, 1), Expr(:throw_undef_if_not, :x, s(2)), ret) == []
end

@testset "one method for an argument that can be many types" begin
    # The constant `:layout` counts, although `T` is only known as a `DataType`
    tc = new_check()
    nd = BCT.typecheck_node!(tc, BCT.TypeKey(exact(Forms.fact, Int), (), false))
    call(claim, xs...) = BCT.typecheck_method(tc, nd, Any[Core.Const(getproperty), xs...], claim)
    @test call(Any, DataType, Core.Const(:layout)) === Any
    for (name, T) in (:layout => Ptr{Cvoid}, :name => Core.TypeName, :hash => Int32)
        call(T, DataType, Core.Const(name))
        BCT.typecheck_solve!(tc)
        @test call(T, DataType, Core.Const(name)) == T
        @test !(call(String, DataType, Core.Const(name)) <: String)
    end
    # if the name is not known, or may be another method, nothing is
    @test call(Ptr{Cvoid}, DataType, Symbol) === Any
    @test call(Ptr{Cvoid}, Type, Core.Const(:layout)) in (Any, nothing)
end

@testset "fields of a mutable object" begin
    # only a `const` field keeps what is known about it
    t = BCT.typecheck_pack(Base.Compiler.PartialStruct(Base.Compiler.fallback_lattice, Forms.Mut, Any[Core.Const(1), Core.Const(1.5)]))
    @test t isa BCT.KnownFields && t.fields[1] === Int && t.fields[2] === Core.Const(1.5)
end

@testset "Memory{T} is not a singleton" begin
    @test BCT.typecheck_const(Memory{Int}) === nothing
    @test !BCT.typecheck_le(Memory{Int}, Core.Const(Memory{Int}()))
    tc = new_check()
    f_mem(r::Base.RefValue{Memory{Int}}) = r[]
    nd = BCT.typecheck_node!(tc, BCT.TypeKey(exact(f_mem, Base.RefValue{Memory{Int}}), (), true))
    BCT.typecheck_solve!(tc)
    @test BCT.typecheck_builtin(tc, getfield, Any[Core.Const(getfield), Memory{Int}, Core.Const(:length)]) === Int
    @test BCT.typecheck_builtin(tc, ===, Any[Core.Const(===), Memory{Int}, Memory{Int}]) === Bool
    for i in 1:length(nd.ir.stmts.type)
        if nd.ir.stmts.type[i] === Memory{Int}
            nd.ir.stmts.type[i] = Core.Const(Memory{Int}())
            break
        end
    end
    @test !isempty(BCT.typecheck_faults(nd, true))
end

@testset "without the other tests" begin
    Core.eval(BCT, quote
        meets(@nospecialize(a), @nospecialize(b), @nospecialize(r)) = true
        parameters_known(mi::MethodInstance) = true
        lowered(src::CodeInfo) = true
        wrong_shape(interp::KernelInterpreter, tries::Bool, ir::IRCode) = nothing
        account_shape(w::AccountWalk, src::CodeInfo, ir::IRCode) = ""
    end)
    found = IdDict{Any,Any}()
    second() = Core.eval(BCT, quote
        widened(K::Kernel, mi::MethodInstance) = nothing
        growing_recursion(K::Kernel) = nothing
        is_vague_type(@nospecialize(t), any::Bool=false) = false
        account_unsure(@nospecialize(t), wide::Bool=false) = false
        account_native(w::AccountWalk, mi::MethodInstance) = ""
        account_recursion!(w::AccountWalk) = nothing
    end)
    for level in 1:2
        level == 2 && second()
        for e in EARLIER
            e[2] == level && (found[e] = earlier(e[3], e[4]))
        end
    end
    Core.eval(BCT, quote
        typecheck_faults(nd::TypeNode, strict::Bool=false) = Tuple{Int,String}[]
        typecheck_confirmed(nd::TypeNode) = copy(nd.ir)
        function account_types!(w::AccountWalk)
            for fn in w.ledger.order
                fn.ir isa IRCode && (w.types.given[account_type_key(fn.key)] = (fn.ir, nothing))
            end
            for fn in w.ledger.order
                typecheck_node!(w.types, account_type_key(fn.key)).fault = ""
            end
        end
    end)
    for e in EARLIER
        with, without = found[e], earlier(e[3], e[4])
        println(rpad(e[1], 40), with.status, ", without A13: ", without.status)
        if CC.is_asserts() && e[1] == "GotoNode"
            @test (e[1], with.status, without.status) == (e[1], :refused, :refused)
            continue
        end
        @test (e[1], without.status) == (e[1], :accepted)
        if e[5] === true
            @test (e[1], with.status) == (e[1], :accepted)
        else
            @test (e[1], with.status, any(x -> occursin(": A13 ", string(x[end])), with.refusals)) == (e[1], :accounting, true)
        end
    end
end

end

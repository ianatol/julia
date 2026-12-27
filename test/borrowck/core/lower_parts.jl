# The functions of lower.jl, with bodies that are made here statement by statement: which operations each of them becomes, also for tickets that the gate
# never makes, and what a signature says.
#
#     julia test/borrowck/core/lower_parts.jl [print]
#
# With `print`, it shows what each body becomes, for a new entry of LOWERED.
using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    load_core()
end

module LowerParts
using Test
using ..BorrowCoreTest
const BC = BorrowCoreTest.CORE[]
const C = BorrowCoreTest.C
const S, A = Core.SSAValue, Core.Argument
const E = Expr
G(m, name) = GlobalRef(m, name)
B(name) = GlobalRef(Base, name)

const VI = Vector{Int}
mutable struct Box; x::Any; end
struct Two; a::VI; n::Int; b::VI; end
struct Deep; t::Two; c::VI; end
struct One; a::VI; n::Int; end
struct Plain; n::Int; end
struct Loop{T}; a::T; b::T; end
const T2 = Tuple{VI,VI}
const OBJ = Ref(1)          # an object that everybody can reach
const NUM = 5

# Methods whose signatures are used. The bodies are never looked at
f1(a) = 1
f2(a, b) = 1
fva(a, b...) = 1
callee(t, n, v) = 1
row2(a, b) = 1
row3(a, b, c) = 1
own(args...) = Expr(:meta, :own, args...)
@eval begin
    t_mut(v, w) = ($(own(:trusted, :why, :v, :mut, :w, Symbol("into v"), :ret, :v)); 1)
    t_static(v, w) = ($(own(:trusted, :why, :ret, :static)); 1)
    t_plain(v, w) = ($(own(:trusted, :why, :ret, :w)); 1)
    t_wrong(v, w) = ($(own(:trusted, :why, :x, :mut)); 1)
    t_not(v, w) = ($(own(:v, :mut)); 1)
    t_rest(v, w...) = ($(own(:trusted, :why, :w, :move)); 1)
    o_none(v, w) = ($(own(:v, :mut)); 1)
    o_new(v, w) = ($(own(:v, :move, :ret, :fresh)); 1)
    o_v(v, w) = ($(own(:ret, :v)); 1)
    o_static(v, w) = ($(own(:ret, :static)); 1)
    o_wrong(v, w) = ($(own(:v, :what)); 1)
end
key(@nospecialize(f), types...) = BC.FnKey(C.specialize_method(C._findsup(Tuple{Core.Typeof(f),types...}, nothing, Base.get_world_counter())[1]))

row(id, f, types, lowering, modes, ret) = BC.mkrow(id, which(f, types), Tuple{typeof(f),types.parameters...}, lowering, modes, ret; globals=BC.RowGlobal[])
rows() = BC.Row[
    row(1, row2, Tuple{Any,Any}, BC.L_READ, (:borrow, :borrow), :static),
    row(2, row2, Tuple{Any,Any}, BC.L_RELEASE, (:move, :borrow), :none),
    row(3, row2, Tuple{Any,Any}, BC.L_CALL, (:mut, :into1), 1),
    row(4, row2, Tuple{Any,Any}, BC.L_CALL, (:borrow, :move), :none),
    row(5, row2, Tuple{Any,Any}, BC.L_CALL, (:borrow, :borrow), :static),
    row(6, row2, Tuple{Any,Any}, BC.L_MOVE, (:move, :value), :new),
    row(7, row2, Tuple{Any,Any}, 0x63, (:borrow, :borrow), :new),
    row(8, row2, Tuple{Any,Any}, BC.L_READ, (:borrow, :borrow), :new),
    row(9, row3, Tuple{Any,Any,Any}, BC.L_CALL, (:borrow, :into1, :mut), 2 - 1),
    row(10, row3, Tuple{Any,Any,Any}, BC.L_CALL, (:borrow, :mut, :into2), 2),
]

##########################
# Bodies, by hand        #
##########################

# A body: `blocks[i]` are pairs of a statement and its type, or triples with tickets. Jumps have the numbers of blocks. The types of the arguments start with the function
struct Body
    key::Any
    argtypes::Vector{Any}
    blocks::Vector{Vector{Any}}
end
body(blocks...; args=Any[VI, VI], key_=key(f2, VI, VI), self=Core.Const(f2)) = Body(key_, Any[self; args], Vector{Any}[Any[b...] for b in blocks])

function own_ticket(idx, @nospecialize(stmt))
    if stmt isa Expr && stmt.head === :call
        f = stmt.args[1]
        f isa GlobalRef && (f = getglobal(f.mod, f.name))
        return BC.Ticket(idx, f isa Core.IntrinsicFunction ? BC.T_INTRINSIC : f in (Base.:(!==), >:, Base.getproperty) ? BC.T_FORM : BC.T_BUILTIN)
    end
    return BC.Ticket(idx, stmt isa Expr && stmt.head in (:new, :splatnew) ? BC.T_MAKER : BC.T_FORM)
end
row_(id, n=1; f=row2, types=(VI, VI)) = i -> BC.Ticket(i, n, BC.T_ROW, id, key(f, types...))
body_(f, types...; n=1) = i -> BC.Ticket(i, n, BC.T_BODY, 0, key(f, types...))
trusted_(f, types...; n=1) = i -> BC.Ticket(i, n, BC.T_TRUSTED, 0, key(f, types...))
form_(kind) = i -> BC.Ticket(i, kind)

function make_ir(b::Body)
    stmts = Any[x for block in b.blocks for x in block]
    n = length(stmts)
    s = C.InstructionStream(n)
    for (i, x) in enumerate(stmts)
        s.stmt[i], s.type[i], s.info[i] = x[1], x[2], C.NoCallInfo()
    end
    blocks, at = C.BasicBlock[], 1
    for block in b.blocks
        push!(blocks, C.BasicBlock(C.StmtRange(at, at + length(block) - 1)))
        at += length(block)
    end
    for (i, block) in enumerate(b.blocks)
        x = isempty(block) ? nothing : block[end][1]
        to = x isa Core.GotoNode ? [x.label] : x isa Core.GotoIfNot ? unique([i + 1, x.dest]) : x isa Core.ReturnNode ? Int[] : x isa Core.EnterNode ? [i + 1, x.catch_dest] : [i + 1]
        for j in to
            1 <= j <= length(blocks) && (push!(blocks[i].succs, j); push!(blocks[j].preds, i))
        end
    end
    cfg = C.CFG(blocks, Int[first(x.stmts) for x in blocks[2:end]])
    return C.IRCode(s, cfg, C.DebugInfoStream(s.line), copy(b.argtypes), Expr[], C.VarState[C.VarState(DataType, 0, false)])
end

function make_ledger(bodies::Vector{Body})
    L = BC.Ledger(Base.get_world_counter(), bodies[1].key, BC.RowTable())
    append!(L.table.rows, rows())       # `RowTable(rows)` would not allow several for one method
    for (i, b) in enumerate(bodies)
        fn = BC.KFn(b.key, i, make_ir(b))
        idx = 0
        for block in b.blocks, x in block
            idx += 1
            ts = length(x) < 3 ? own_ticket(idx, x[1]) : x[3] === nothing ? Any[] : x[3] isa Tuple ? Any[t(idx) for t in x[3]] : x[3](idx)
            ts isa BC.Ticket ? push!(fn.tickets, ts) : append!(fn.tickets, ts)
        end
        push!(L.order, fn)
        L.fns[b.key] = fn
    end
    return L
end

const OPNAMES = Dict(getglobal(BC, n) => lowercase(string(n)[4:end]) for n in (:OP_ALLOC, :OP_COPY, :OP_LOAD, :OP_STORE, :OP_READ, :OP_WRITE, :OP_CALL, :OP_RELEASE))
v_(x) = x == 0 ? "_" : string(x)
mode_(m) = m === BC.MODE_B ? "" : m === BC.MODE_M ? "!" : m === BC.MODE_V ? "~" : "?"
function text(c, order)
    io = IOBuffer()
    print(io, "f", c.number, "(", join((v_(c.params[i]) * mode_(c.mode[i]) * (c.origin[i] == i ? "" : ":$(c.origin[i])") * (c.group[i] == (c.params[i] == 0 ? 0 : i) ? "" : "=$(c.group[i])") for i in eachindex(c.params)), ", "), ")")
    c.ret == BC.RET_NONE || print(io, " -> ", c.ret == BC.RET_NEW ? "new" : c.ret)
    c.annotated && print(io, " own")
    c.status === :checked || print(io, " ", c.status)
    c.row == 0 || print(io, " row ", c.row)
    println(io)
    ssa = [v.ssa for v in c.vars]
    c.status === :trusted || println(io, "  of: ", join(ssa, " "))
    for (i, b) in enumerate(c.blocks)
        print(io, "  ", i, b.handler == 0 ? "" : " catch $(b.handler)", ":")
        for op in b.ops
            print(io, " ", OPNAMES[op.kind], op.kind === BC.OP_CALL ? "$(op.fn)" : "", "(", join(v_.([(op.dst == 0 ? [] : [op.dst]); op.args]), " "), ")@", op.idx, op.n == 0 ? "" : ".$(op.n)")
        end
        println(io, b.term === BC.TERM_GOTO ? "" : string(b.term === BC.TERM_RET ? " return" : " throw", b.retv == 0 ? "" : " $(b.retv)", " @", b.retidx), isempty(b.succs) ? "" : " -> $(join(b.succs, ' '))")
    end
    foreach(v -> println(io, "  ", v.rule, "@", v.idx, ": ", v.text), c.violations)
    return String(take!(io))
end
function lowered(bodies::Body...)
    L = make_ledger(Body[bodies...])
    invokelatest(BC.lower_all!, L)
    return join(text(c, L.order) for c in L.cfns)
end

const ret0 = (Core.ReturnNode(1), Any)
r(x) = (Core.ReturnNode(x), Any)
call(f, args...) = E(:call, f, args...)
const PHI = Core.PhiNode
const GO, IFN = Core.GotoNode, Core.GotoIfNot
phi(edges, values) = PHI(Int32[edges...], Any[values...])
function phi_hole(edges, values, hole)
    v = Vector{Any}(undef, length(edges))
    foreach(i -> i == hole || (v[i] = values[i]), eachindex(edges))
    return PHI(Int32[edges...], v)
end

phic_hole(x) = (v = Vector{Any}(undef, 2); v[2] = x; Core.PhiCNode(v))

const LOWERED = Any[
    # what is no call
    "values" => body([(A(2), VI), (S(1), VI), (Core.PiNode(A(2), VI), VI), (Core.PiNode(1, Int), Any), (E(:static_parameter, 1), Any), (E(:boundscheck, true), Bool), (nothing, Nothing), r(S(2))]),
    "a constant that can change" => body([(G(@__MODULE__, :OBJ), Base.RefValue{Int}), (QuoteNode(OBJ), Any), r(G(@__MODULE__, :OBJ))]),
    "nothing" => body([(nothing, Any), (nothing, VI), ret0]),
    "a method of Base" => body([(Core.PiNode(A(2), VI), VI), ret0]; key_=key(copy, VI), args=Any[VI]),
    "no return" => body([(A(2), VI)]),
    "unreachable" => body([(Core.ReturnNode(), Any)]),
    "an empty block" => body([(GO(2), Any)], [], [r(A(2))]),
    "forms" => body([(E(:the_exception), Any), (E(:isdefined, E(:static_parameter, 1)), Any), (E(:isdefined, 1), Any), (E(:isdefined, E(:static_parameter, 1), 1), Any), (E(:throw_undef_if_not, :x, true), Any), (E(:meta, :x), Any),
        (E(:code_coverage_effect), Any), (E(:loopinfo), Any), (E(:leave), Any), (E(:pop_exception), Any), (E(:foreigncall), Any), (E(:foreigncall, E(:static_parameter, 1)), Any), ret0]),
    "tickets" => body([(A(2), VI, nothing), (A(2), VI, (form_(BC.T_FORM), form_(BC.T_FORM))), (A(2), VI, form_(BC.T_BUILTIN)), (A(2), VI, form_(BC.T_MAKER)), (E(:new, One, A(2), 1), One, form_(BC.T_FORM)), (E(:new, One, A(2), 1), One, form_(BC.T_BUILTIN)), (E(:splatnew, One, 1), One, form_(BC.T_BUILTIN)), ret0]),
    # parts
    "parts" => body([(call(B(:tuple), A(2), A(3)), T2), (S(1), T2), (call(B(:getfield), S(2), 2), VI), (call(B(:getfield), S(2), 1, true), VI), (call(B(:getfield), S(2), 3), VI), (call(B(:getfield), S(2), A(4)), VI), (S(3), T2), (call(B(:tuple), A(2)), T2), r(S(2))]; args=Any[VI, VI, Int]),
    "named fields" => body([(E(:new, Two, A(2), 1, A(3)), Two), (call(B(:getfield), S(1), QuoteNode(:b)), VI), (call(B(:getfield), S(1), QuoteNode(:n)), Int), (call(B(:getfield), S(1), QuoteNode(:c)), VI), (call(B(:getfield), S(1), 0), VI), (call(B(:getfield), S(1), "b"), VI),
        (E(:new, Deep, S(1), A(2)), Deep), (call(B(:getfield), S(7), 1), Two), (call(B(:getfield), S(7), 1), T2), r(S(7))]),
    "one part" => body([(E(:new, One, A(2), 1), One), (call(B(:getfield), S(1), 1), VI), (call(B(:getfield), S(1), 2), Int), (call(B(:getfield), A(2), 1), T2), r(S(1))]),
    "no parts" => body([(call(B(:tuple), A(2), A(3)), Tuple), (call(B(:tuple), 1, 2), Any), (call(B(:tuple), 1, 2), Tuple{Int,Int}), (call(B(:tuple), A(2), 2), Tuple{Int,Int}), (call(B(:tuple)), Tuple{}), ret0]),
    "fields of nothing" => body([(call(B(:getfield), 1, 1), VI), (S(1), VI), (call(B(:getfield), 1, 1), VI), (call(B(:getfield), Plain(1), 1), Int), ret0]),
    # new objects
    "new" => body([(E(:new, Box, A(2)), Box), (E(:new, Box), Box), (E(:new, Box, A(2)), Nothing), (E(:new, Two, A(2), 1), Two), (E(:new, One, A(2), 1), T2), (E(:new, Two, A(2), 1, A(3)), T2), (E(:new, A(2), A(2)), Any), (E(:new, Vector, A(2)), Any), (E(:new, AbstractVector{Int}, A(2)), Any), (E(:new, Two, A(2), 1, A(3)), Nothing), (E(:new, Loop{VI}, A(2), A(3)), Any), ret0]),
    "splatnew" => body([(call(B(:tuple), A(2), A(3)), T2), (E(:splatnew, Loop{VI}, S(1)), Loop{VI}), (E(:splatnew, Loop{VI}, A(4)), Loop{VI}), (E(:splatnew, Loop{VI}, A(4)), Nothing), (E(:splatnew, Box, S(1)), Box), (E(:splatnew, Box, A(4)), Box), (E(:splatnew, Loop{VI}, S(1), S(1)), Loop{VI}), (E(:splatnew, Loop{VI}, S(1)), Nothing), ret0]; args=Any[VI, VI, Any]),
    # builtins
    "comparisons" => body([(call(B(:(===)), A(2), A(3)), Bool), (call(B(:(!==)), A(2), 1), Bool), (call(Core.:(<:), A(2), A(3)), Bool), (call(B(:(>:)), A(2), A(3)), Bool), (call(B(:isa), A(2), Int), Bool), (call(B(:typeof), A(2)), DataType), (call(B(:nfields), A(2)), Int),
        (call(G(Core, :isdefined), A(2), 1), Bool), (call(G(Core, :donotdelete), A(2), A(3)), Nothing), (call(B(:isa), A(2), Int), Any), (call(B(:throw), A(2)), Union{}), ret0]),
    "setfield!" => body([(E(:new, Box, 1), Box), (call(B(:setfield!), S(1), 1, A(2)), VI), (call(B(:setfield!), S(1), 1, 1), Any), (call(B(:setfield!), S(1), 1, 1), Int), (call(B(:setfield!), 1, 1, A(2)), VI), (call(B(:setfield!), S(1), 1, A(2), QuoteNode(:not_atomic)), VI),
        (call(B(:tuple), A(2), A(3)), T2), (call(B(:setfield!), S(1), 1, S(7)), T2), ret0]),
    "one of several" => body([(call(B(:typeassert), A(2), VI), VI), (call(G(Core, :ifelse), true, A(2), A(3)), VI), (call(G(Core, :compilerbarrier), QuoteNode(:type), A(2)), Any), (call(B(:typeassert), A(2), VI), Nothing), (call(G(Core, :ifelse), true, A(2), 1), Int), (call(G(Core, :ifelse), true, 1, 2), Any),
        (call(B(:typeassert), A(2)), VI), (call(G(Core, :ifelse), true, A(2)), VI), (call(G(Core, :compilerbarrier), QuoteNode(:type)), Any), (call(B(:getfield), A(2)), Any), ret0]),
    "types" => body([(call(G(Core, :apply_type), Vector, Int), Any), (call(B(:fieldtype), Box, 1), Any), (call(B(:sizeof), 1), Int), (call(G(Core, :sizeof), 1), Any), (call(B(:getglobal), Base, QuoteNode(:sin)), Any), (call(B(:getglobal), Base, QuoteNode(:sin)), Any), (S(6), Any), (call(B(:getglobal), @__MODULE__, QuoteNode(:OBJ)), Core.Const(OBJ)),
        (call(B(:getglobal), @__MODULE__, QuoteNode(:NUM)), Core.Const(5)), (call(B(:swapfield!), A(2), 1, 1), Any), (S(1), Any), (S(9), Int), ret0]),
    "intrinsics" => body([(call(G(Core.Intrinsics, :add_int), 1, 2), Int), (call(G(Core.Intrinsics, :add_int), 1, 2), Any), (call(G(Core.Intrinsics, :add_int), 1, A(2)), Int), (call(G(Core.Intrinsics, :add_int), 1, 2), Int, form_(BC.T_BUILTIN)), (call(B(:typeof), 1), Any, form_(BC.T_INTRINSIC)),
        (call(B(:typeof), A(2)), Any, form_(BC.T_FORM)), (call(B(:typeof), A(2)), Any, form_(BC.T_MAKER)), (call(B(:(!==)), A(2), 1), Bool, form_(BC.T_BUILTIN)), (call(A(2), 1), Any, form_(BC.T_BUILTIN)), (call(B(:typeof), 1), Any, (form_(BC.T_BUILTIN), form_(BC.T_BUILTIN))), (call(B(:sin), 1), Any, form_(BC.T_BUILTIN)), ret0]),
    "getproperty" => body([(call(B(:getproperty), @__MODULE__, QuoteNode(:OBJ)), Base.RefValue{Int}), (call(B(:getproperty), @__MODULE__, QuoteNode(:NUM)), Any), (call(B(:getproperty), A(2), QuoteNode(:x)), Any), (call(B(:getproperty), @__MODULE__, 1), Any), (call(B(:getproperty), @__MODULE__), Any),
        (call(B(:getproperty), @__MODULE__, QuoteNode(:OBJ)), Any, form_(BC.T_BUILTIN)), (call(B(:getproperty), Core.Const(1), QuoteNode(:x)), Any), (call(B(:getproperty), @__MODULE__, A(4)), Any), ret0]; args=Any[VI, VI, Symbol]),
    "elements of tuples" => body([(call(B(:tuple), A(2), A(3)), T2), (call(G(Core, :_apply_iterate), B(:iterate), B(:tuple), S(1)), T2, form_(BC.T_BUILTIN)), (call(G(Core, :_apply_iterate), B(:iterate), B(:tuple), A(4), S(1)), Any, form_(BC.T_BUILTIN)),
        (call(G(Core, :_apply_iterate), B(:iterate), B(:tuple), A(5)), Any, form_(BC.T_BUILTIN)), (call(G(Core, :_apply_iterate), B(:iterate), B(:tuple), A(6)), Any, form_(BC.T_BUILTIN)), (call(G(Core, :_apply_iterate), B(:iterate), A(2), A(4)), Any, form_(BC.T_BUILTIN)), ret0];
        args=Any[VI, VI, Tuple{VI,Int}, Tuple{Int,Int}, VI]),
    "an element that a tuple cannot have" => body([(call(G(Core, :_apply_iterate), B(:iterate), B(:tuple), A(3)), Any, form_(BC.T_BUILTIN)), ret0]; args=Any[VI, C.PartialStruct(C.fallback_lattice, Tuple{Int}, Any[VI])]),
    # blocks
    "phi" => body([(IFN(true, 3), Any)], [(GO(4), Any)], [(nothing, Nothing), (GO(4), Any)], [(phi((2, 3), (A(2), A(3))), VI), (phi((2, 3), (1, A(3))), Any), (phi((2, 3), (1, 2)), Int), (phi_hole((2, 3), (1, A(2)), 1), VI), (nothing, Nothing), r(S(5))]),
    "phi, two ways from one block" => body([(IFN(true, 3), Any)], [(nothing, Nothing)], [(phi((1, 2), (A(2), A(3))), VI), r(S(3))]),
    "a condition to the next block" => body([(IFN(true, 2), Any)], [(phi((1,), (A(2),)), VI), r(S(2))]),
    "a condition that is no Bool" => body([(IFN(A(2), 2), Any)], [ret0]),
    "phis at once" => body([(nothing, Nothing)], [(phi((1, 2), (A(2), S(3))), VI), (phi((1, 2), (A(3), S(2))), VI), (nothing, Nothing), (phi((1, 2), (1, S(3))), Any), (IFN(true, 2), Any)], [r(S(2))]),
    "phis one after the other" => body([(nothing, Nothing)], [(phi((1, 2), (A(2), A(3))), VI), (phi((1, 2), (A(3), A(3))), VI), (IFN(true, 2), Any)], [ret0]),
    "a phi of parts" => body([(call(B(:tuple), A(2), A(3)), T2)], [(phi((1, 2), (S(1), S(2))), T2), (phi((1, 2), (S(1), S(2))), T2), (phi((1, 2), (1, S(4))), Any), (phi((1, 2), (1, S(6))), Two), (GO(2), Any)]),
    "a phi after a statement" => body([(A(2), VI), (phi((1,), (A(2),)), VI), (GO(2), Any)], [(A(2), VI), (phi((1,), (A(2),)), VI), ret0]),
    "to a phi after a statement" => body([(IFN(true, 3), Any)], [ret0], [(A(2), VI), (phi((1,), (A(2),)), VI), ret0]),
    "to the first block" => body([(phi((2,), (A(3),)), VI), (IFN(true, 3), Any)], [(GO(1), Any)], [ret0]),
    "a condition to the first block" => body([(IFN(true, 1), Any)], [ret0]),
    "try" => body([(A(2), VI), (Core.EnterNode(4), Any)], [(A(2), VI), (Core.UpsilonNode(A(2)), Any), (Core.UpsilonNode(1), Any), (Core.UpsilonNode(), Any), (E(:leave, S(2)), Any), (A(3), VI)], [ret0], [(Core.PhiCNode(Any[S(4), S(5), S(6)]), Any), (Core.PhiCNode(Any[S(5)]), Int), (E(:pop_exception, S(2)), Any), r(S(10))]),
    "a value that is not set" => body([(Core.EnterNode(3), Any)], [(Core.UpsilonNode(A(2)), Any), (E(:leave, S(1)), Any), ret0], [(phic_hole(S(2)), VI), (Core.PhiCNode(Any[1, S(2)]), VI), ret0]),
    "two for one" => body([(Core.EnterNode(3), Any)], [(Core.UpsilonNode(A(2)), Any), (E(:leave, S(1)), Any), ret0], [(Core.PhiCNode(Any[S(2)]), VI), (Core.PhiCNode(Any[S(2)]), T2), r(S(6))]; args=Any[T2, VI]),
    "a handler with a phi" => body([(phi((), ()), VI), (Core.EnterNode(3), Any)], [(E(:leave, S(2)), Any), ret0], [(phi((1,), (A(2),)), VI), (nothing, Nothing), ret0]),
    "an empty last block" => body([(Core.EnterNode(3), Any)], [(E(:leave, S(1)), Any), (GO(4), Any)], [(E(:pop_exception, S(1)), Any)], []),
    "in a handler" => body([(Core.EnterNode(4), Any)], [(IFN(true, 3), Any)], [(phi((2,), (A(2),)), VI), (E(:leave, S(1)), Any), ret0], [(E(:pop_exception, S(1)), Any), ret0]),
    "no handler" => body([(Core.EnterNode(0), Any), (A(2), VI), (E(:leave, S(1)), Any), ret0]),
    # calls of rows
    "read" => body([(call(row2, A(2), A(3)), Any, row_(1)), (call(row2, A(2), 1), Int, row_(1)), (call(row2, A(2), 1), Any, row_(1)), (S(3), Any), (S(2), Int), ret0]),
    "release" => body([(call(row2, A(2), A(3)), Nothing, row_(2)), (call(row2, 1, A(3)), Any, row_(2)), (call(row2, A(2), A(3)), Any, row_(2)), (S(3), Any), ret0]),
    "rows" => body([(call(row2, A(2), A(3)), VI, row_(3)), (call(row2, A(2), A(3)), Any, row_(4; types=(VI, Any))), (call(row2, A(2), A(3)), Any, row_(4; types=(VI, Any))), (S(3), Any), (call(row2, A(2), A(3)), Any, row_(5; types=(Any, VI))), (call(row2, A(2), A(3)), Any, row_(5; types=(Any, VI))), (S(6), Any),
        (call(row2, A(2), 1), VI, row_(6; types=(VI, Int))), (call(row2, A(2), 1), Int, row_(6; types=(VI, Int))), (call(row2, A(2), A(3)), T2, row_(3)), (S(10), T2), (call(row2, A(2), A(3)), VI, row_(6; types=(Any, Any))), (call(row2, A(2), A(3)), VI, row_(6; types=(VI, Int))), ret0]),
    "rows that are wrong" => body([(call(row2, A(2), A(3)), Any, row_(7)), (call(row2, A(2), A(3)), Any, row_(8)), (call(row2, A(2), A(3)), Any, row_(99)), (call(row2, A(2)), VI, row_(3)), (call(row2, A(2), A(3), A(3)), VI, row_(3)), (call(row2, A(2), A(3)), Int, i -> BC.Ticket(i, 1, BC.T_ROW, 3, nothing)), ret0]),
    "groups" => body([(call(row3, A(2), A(3), A(2)), VI, row_(9; f=row3, types=(VI, VI, VI))), (call(row3, A(2), A(3), A(2)), VI, row_(10; f=row3, types=(VI, VI, VI))), (call(row3, 1, A(3), A(2)), VI, row_(9; f=row3, types=(Int, VI, VI))), (call(row3, 1, 1, A(2)), Any, row_(9; f=row3, types=(Int, Int, VI))), ret0]),
    "cases" => body([(call(row2, A(2), A(3)), VI, (row_(3, 1), row_(1, 2), row_(3, 3; types=(VI, Any)))), ret0]),
    "one method for two rows" => body([(call(row2, A(2), A(3)), VI, row_(3)), (call(row2, A(2), A(3)), VI, row_(6)), (call(row2, A(2), A(3)), VI, row_(3)), ret0]),
    "an unknown call" => body([(call(G(Core, :_apply_iterate), B(:iterate), row2, A(2)), VI, row_(3)), ret0]),
    "an element" => body([(call(G(Core, :_apply_iterate), B(:iterate), row2, A(4)), VI, row_(3)), ret0]; args=Any[VI, VI, Tuple{VI,VI,Int}]),
    # trusted methods
    "trusted" => body([(call(t_mut, A(2), A(3)), VI, trusted_(t_mut, VI, VI)), (call(t_static, A(2), A(3)), Any, trusted_(t_static, VI, VI)), (call(t_static, A(2), A(3)), Any, trusted_(t_static, VI, VI)), (S(3), Any), (call(t_plain, A(2), 1), VI, trusted_(t_plain, VI, Int)), (call(t_plain, A(2), 1), VI, trusted_(t_plain, VI, Int)), (S(6), VI),
        (call(t_wrong, A(2), A(3)), Any, trusted_(t_wrong, VI, VI)), (call(t_not, A(2), A(3)), Any, trusted_(t_not, VI, VI)), (call(row2, A(2), A(3)), Any, trusted_(row2, VI, VI)), (call(t_rest, A(2), A(3), 1, A(2)), Any, trusted_(t_rest, VI, VI, Int, VI)), (call(t_rest, A(2)), Int, trusted_(t_rest, VI)), ret0]),
    # calls of bodies
    "a body" => [body([(call(callee, A(2), 1, A(3)), VI, body_(callee, VI, Int, VI)), (call(callee, A(2), 1, A(3)), T2, body_(callee, VI, Int, VI)), (call(callee, A(2), 1), VI, body_(callee, VI, Int, VI)), (call(callee, 1, 1, A(3)), Any, body_(callee, VI, Int, VI)), (call(callee, 1), VI, body_(callee, Int, Int, VI)), ret0]),
        body([r(A(4))]; args=Any[VI, Int, VI], key_=key(callee, VI, Int, VI))],
    "a body without a result" => [body([(call(callee, A(2), 1, A(3)), Any, body_(callee, VI, Int, VI)), (call(callee, A(2), 1, A(3)), Any, body_(callee, VI, Int, VI)), (S(2), Any), ret0]), body([(A(2), VI), r(A(3))]; args=Any[VI, Int, VI], key_=key(callee, VI, Int, VI))],
    "a body for parts" => [body([(E(:new, Two, A(2), 1, A(3)), Two), (call(f2, S(1), A(3)), T2, body_(f2, Two, VI)), (call(f2, A(2), A(3)), Any, body_(f2, Two, VI)), (call(f2, S(2), A(3)), Any, body_(f2, Two, VI)), (E(:new, Deep, S(1), A(2)), Deep), (call(f2, 1, S(5)), Any, body_(f2, Int, Deep)), (call(f2, 1, S(1)), Any, body_(f2, Int, Deep)), (call(f2, 1, 1), Any, body_(f2, Int, Deep)), ret0]),
        body([r(A(2))]; args=Any[Two, VI], key_=key(f2, Two, VI)), body([r(1)]; args=Any[Int, Deep], key_=key(f2, Int, Deep))],
    "varargs" => [body([(call(fva, A(2), A(3), 1, A(2)), VI, body_(fva, VI, VI, Int, VI)), (call(fva, A(2)), VI, body_(fva, VI)), (call(fva, A(2), 1), VI, body_(fva, VI, Int)), (call(fva), VI, body_(fva, VI)), (call(fva, A(2), 1), VI, body_(fva, VI, VI, Int, VI)), ret0]),
        body([r(A(3))]; args=Any[VI, Tuple{VI,Int,VI}], key_=key(fva, VI, VI, Int, VI)), body([r(A(2))]; args=Any[VI, Tuple{}], key_=key(fva, VI)), body([r(A(2))]; args=Any[VI, Tuple{Int}], key_=key(fva, VI, Int))],
    "varargs after parts" => body([ret0]; args=Any[T2, Tuple{VI,VI}], key_=key(fva, T2, VI, VI)),
    # bodies with a signature
    "own" => [body([r(A(2))]; key_=key(o_none, VI, VI)), body([ret0]; key_=key(o_none, VI, VI)), body([r(A(2))]; key_=key(o_new, VI, VI)), body([ret0]; key_=key(o_new, VI, VI)), body([r(A(2))]; key_=key(o_v, VI, VI)), body([ret0]; key_=key(o_v, VI, VI)), body([r(A(3))]; key_=key(o_v, Int, VI), args=Any[Int, VI]),
        body([ret0]; key_=key(o_v, Int, VI), args=Any[Int, VI]), body([r(A(2))]; key_=key(o_static, VI, VI)), body([ret0]; key_=key(o_static, VI, VI)), body([r(A(2))]; key_=key(o_wrong, VI, VI)), body([ret0]; key_=key(o_none, VI, VI), args=Any[VI]), body([ret0]; key_=key(o_none, Two, VI), args=Any[Two, VI])],
    "the end of a block" => [body([(IFN(true, 3), Any)], [r(A(2))], [ret0]), body([(IFN(true, 3), Any)], [ret0], [(Core.ReturnNode(), Any)]), body([(A(2), VI), r(1)]; self=Core.Const(sin), args=Any[Core.Const(1), VI])],
    "the function has fields" => body([(call(B(:getfield), A(1), 1), VI), r(A(1))]; self=Two),
]

print_all(io) = foreach(((name, b),) -> println(io, "== ", name, "\n", b isa Body ? lowered(b) : lowered(b...)), LOWERED)

if !isempty(ARGS) && ARGS[1] == "print"
    print_all(stdout)
else

@testset "the parts of the lowering" begin

@testset "bodies" begin
    want = Dict(split(x, '\n'; limit=2) for x in split(read(joinpath(@__DIR__, "corpus", "lowered.txt"), String), r"^== "m)[2:end])
    @test length(want) == length(LOWERED)
    @testset "$name" for (name, b) in LOWERED
        @test strip(b isa Body ? lowered(b) : lowered(b...)) == strip(want[name])
    end
end

@testset "a ledger" begin
    b = body([(A(2), VI), r(S(1))])
    L = make_ledger([b])
    push!(L.order[1].tickets, BC.Ticket(3, BC.T_FORM))
    invokelatest(BC.lower_all!, L)
    @test [(v.rule, v.text) for v in L.cfns[1].violations] == [(:unsupported, "tickets that do not belong to a statement")] && L.order[1].cfn === L.cfns[1]
    @test_throws "has operations already" invokelatest(BC.lower_all!, L)
    L = make_ledger([b])
    push!(L.order[1].refusals, BC.refusal(1, :no_rule, "x"))
    @test_throws "was refused" invokelatest(BC.lower_all!, L)
end

@testset "parts of a type" begin
    n(t) = BC.count_parts(t)
    @test n(VI) == n(Int) == n(Tuple) == n(Union{T2,Two}) == n(Loop) == n(Plain) == n(Tuple{}) == n(One) == n(Box) == 1
    @test n(T2) == n(Two) == 2 && n(Deep) == 3 && n(NTuple{16,VI}) == 16 && n(NTuple{17,VI}) == n(NTuple{40,VI}) == 17 && n(NTuple{3,NTuple{6,VI}}) == 18
    nested(k) = foldl((t, _) -> Tuple{t,VI}, 1:k; init=VI)
    @test [n(nested(k)) for k in 1:4] == 2:5 && n(nested(5)) == 6 && n(nested(6)) > BC.MAX_PARTS
    @test [BC.has_parts(t) for t in (VI, One, T2, NTuple{16,VI}, NTuple{17,VI}, nested(6))] == [false, false, true, true, false, false]
end

@testset "signatures" begin
    slots = [:f, :v, :w, :n, :v2, :x, :x]
    B_, M, V, Z = BC.MODE_B, BC.MODE_M, BC.MODE_V, BC.MODE_VALUE
    T, F = true, false
    # `tracked` for `f`, `v`, `w`, `n`, `v2`, `x`, `x`
    sig(tracked, pairs...; slots=slots) = (s = BC.own_signature(BC.OwnMeta(Symbol[p.first for p in pairs], Symbol[Symbol(p.second) for p in pairs], nothing, slots), tracked); (s.group, s.mode, s.ret, s.retname, s.errors))
    usual = [F, T, T, F, T, F, F]
    g, m = [0, 2, 3, 0, 5, 0, 0], [Z, B_, B_, Z, B_, Z, Z]
    @test sig(usual) == (g, m, BC.RET_NEW, 0, String[]) == sig(usual, :ret => :fresh) == sig(usual, :v => :borrow, :w => :borrow) == sig(usual, :n => :move)
    @test sig(usual, :v => :mut, :w => :move) == (g, [Z, M, V, Z, B_, Z, Z], BC.RET_NEW, 0, String[])
    @test sig(usual, :ret => :static)[3:5] == (BC.RET_STATIC, 0, String[]) && sig(usual, :ret => :w)[3:5] == (3, 0, String[]) && sig(usual, :ret => :n)[3:5] == (BC.RET_NEW, 4, String[])
    @test sig(usual, :ret => :x) == (g, m, BC.RET_NEW, 0, ["`ret=:x`: this is not the name of one argument"]) && sig(usual, :ret => :y)[5] == ["`ret=:y`: this is not the name of one argument"]
    @test sig(usual, :x => :mut) == (g, m, BC.RET_NEW, 0, ["the signature has a mode for `x`, which is not the name of one argument"]) && sig(usual, :v => :what) == (g, m, BC.RET_NEW, 0, ["`what` is not a mode for `v`"])
    # the first one counts, and only this name is there twice
    @test sig(usual, :v => :mut, :w => :mut, :v => :move) == (g, [Z, M, M, Z, B_, Z, Z], BC.RET_NEW, 0, ["the signature says two things about `v`"]) && sig(usual, :ret => :v, :ret => :w)[3:5] == (2, 0, ["the signature says two things about `ret`"])
    # `into`: the stronger mode of both, at least `:mut`
    into(x) = Symbol("into ", x)
    @test sig(usual, :w => into(:v)) == sig(usual, :v => into(:w)) == ([0, 2, 2, 0, 5, 0, 0], [Z, M, M, Z, B_, Z, Z], BC.RET_NEW, 0, String[])
    @test sig(usual, :w => into(:v), :v => :move) == sig(usual, :w => :move, :v => into(:w)) == ([0, 2, 2, 0, 5, 0, 0], [Z, V, V, Z, B_, Z, Z], BC.RET_NEW, 0, String[])
    @test sig(usual, :w => into(:v), :v2 => into(:w), :ret => :v2) == sig(usual, :v => into(:w), :w => into(:v2), :ret => :v2) == ([0, 2, 2, 0, 2, 0, 0], [Z, M, M, Z, M, Z, Z], 2, 0, String[])
    @test sig(usual, :v2 => into(:v), :v => :move) == ([0, 2, 3, 0, 2, 0, 0], [Z, V, B_, Z, V, Z, Z], BC.RET_NEW, 0, String[])
    @test sig(usual, :n => into(:v)) == (g, m, BC.RET_NEW, 0, String[]) == sig(usual, :n => into(:f)) && sig(usual, :v => into(:n)) == (g, m, BC.RET_NEW, 0, ["`v=into(n)`: `n` cannot refer to anything"])
    @test sig(usual, :v => into(:y))[5] == ["`into y` is not a mode for `v`"] && sig(usual, :v => into(:x))[5] == ["`into x` is not a mode for `v`"] && sig(usual, :v => :borrowed)[5] == ["`borrowed` is not a mode for `v`"] && sig(usual, :v => :only_w)[5] == ["`only_w` is not a mode for `v`"]
    # more arguments than slots: they are in the group of the last slot
    va = [:f, :v, :w]
    @test sig([F, T, F, T, F, T], :w => :mut, :ret => :w; slots=va) == ([0, 2, 0, 4, 0, 4], [Z, B_, Z, M, Z, M], 4, 0, String[]) && sig([F, T, F, F], :ret => :w; slots=va)[3:4] == (BC.RET_NEW, 3)
    @test sig([F, T, F, T], :w => into(:v); slots=va) == ([0, 2, 0, 2], [Z, M, Z, M], BC.RET_NEW, 0, String[]) && sig([F, T], :w => :mut, :ret => :w; slots=va) == ([0, 2], [Z, B_], BC.RET_NEW, 3, String[])
end

end # testset
end
end # module

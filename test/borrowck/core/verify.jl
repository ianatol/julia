# The second look at the solution (verify.jl), alone:
#
#     julia test/borrowck/core/verify.jl [--mutants=N] [--runs=N] [--seed=N] [--lines]
#
# 1. The right and wrong solutions of corpus/solutions.jl, in solutions.jl
# 2. Signatures, trusted methods, and arguments that are given by their parts, with bodies
# 3. Random changes of accepted solutions. If `verify` accepts one, then verify_run.jl must not find an execution that goes wrong. And for each
#    rule R it has to find one among the solutions that only this rule refuses, otherwise the test could not see that the rule is missing
# 4. Random changes of whole ledgers. Each of them has to be refused, except for those of a short list that change nothing
# 5. With `--lines`: each place of verify.jl that refuses something is switched off, one at a time. 1 and 2 have to notice it

using Test, Random
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    include("corpus/rows1.jl")
    load_core()
end
@isdefined(C) || (using .BorrowCoreTest: C)
include("verify_run.jl")
verify_option(key, default) = (i = findlast(startswith(key), ARGS); i === nothing ? default : parse(Int, ARGS[i][length(key)+1:end]))
const MUTANTS = verify_option("--mutants=", 60000)
const RUNS = verify_option("--runs=", 40)
Random.seed!(verify_option("--seed=", 1))
include("solutions.jl")

rule_codes(rs) = sort!(codes(rs))

##############################
# Signatures and whole bodies
##############################

module VerifyPrograms
using Base: @borrowck, @own
mutable struct Box; v::Vector{Int}; w::Any; end
@own a=:mut b=into(a) c=into(b) ret=c chain(a::Box, b::Box, c::Box, d::Box) = c
@own a=:move b=into(a) ret=:fresh strongest(a::Box, b::Box) = a
@own a=:borrow b=into(a) atleast(a::Box, b::Box) = nothing
@own x=into(a) ret=a plainvalue(a::Box, x::Int) = a
@own a=into(x) plaintarget(a::Box, x::Int) = nothing
@own ret=x plainresult(a::Box, x::Int) = nothing
@own a=:move ret=x plainresult2(a::Box, x::Int) = a
@own ret=:static static(a::Box) = 1
@own ret=:static static2(a::Box) = a
@own ret=a noreference(a::Box) = 1
@own trusted=:t xs=:mut a=:move ret=xs t_varargs(a::Box, xs...) = xs[1]
@own trusted=:t xs=into(a) t_into(a::Box, xs...) = nothing
@own trusted=:t ret=:static t_static(a::Box) = a
@own trusted=:t ret=x t_lost(x::Int) = Box(Int[], x)
@own trusted=:t a=:mut ret=a t_mut(a::Box) = a
@own trusted=:t a=into(x) t_target(a::Box, x::Int) = nothing
@own a=:mut entry(a::Box) = (t_mut(a); nothing)
@own a=:mut entry2(a::Box) = (t_lost(1); nothing)
@own entry3(a::Box) = (t_target(a, 1); nothing)
unused(f, x) = x
closed(b::Box, v::Vector{Int}) = unused(x -> (b.v = v; x), 1)
own2(m, names, modes) = m
end
const VP = VerifyPrograms

instance_of(@nospecialize(tt)) = C.specialize_method(C._findsup(exact_call(tt), nothing, Base.get_world_counter())[1])

# (types, is it trusted, group, mode, result) or a part of the reason of the refusal
const SIGNATURES = Any[
    (Tuple{typeof(VP.chain),VP.Box,VP.Box,VP.Box,VP.Box}, [0, 2, 2, 2, 5], "_mmmb", 2),
    (Tuple{typeof(VP.strongest),VP.Box,VP.Box}, [0, 2, 2], "_vv", :RET_NEW),
    (Tuple{typeof(VP.atleast),VP.Box,VP.Box}, [0, 2, 2], "_mm", :RET_NEW),
    (Tuple{typeof(VP.plainvalue),VP.Box,Int}, [0, 2, 0], "_b_", 2),
    (Tuple{typeof(VP.plaintarget),VP.Box,Int}, "without a reference"),
    (Tuple{typeof(VP.plainresult),VP.Box,Int}, [0, 2, 0], "_b_", :RET_NEW),
    (Tuple{typeof(VP.static),VP.Box}, [0, 2], "_b", :RET_NONE),
    (Tuple{typeof(VP.t_varargs),VP.Box}, [0, 2], "_v", :RET_NEW),
    (Tuple{typeof(VP.t_varargs),VP.Box,Int,VP.Box,VP.Box}, [0, 2, 0, 4, 4], "_v_mm", 4),
    (Tuple{typeof(VP.t_varargs),VP.Box,Int}, [0, 2, 0], "_v_", :RET_NEW),
    (Tuple{typeof(VP.t_into),VP.Box,VP.Box,VP.Box}, [0, 2, 2, 2], "_mmm", :RET_NEW),
    (Tuple{typeof(VP.t_into),VP.Box}, [0, 2], "_b", :RET_NEW),
    (Tuple{typeof(VP.t_target),VP.Box,Int}, "without a reference"),
    (Tuple{typeof(VP.t_mut),VP.Box}, [0, 2], "_m", 2)]
# names and modes for `f(a::Box, b::Box)`, and a part of the reason
const WRONG_SIGNATURES = Any[
    ([:c], [:mut], [:self, :a, :b], "exactly one argument"), ([:a], [:mut], [:self, :a, :a], "exactly one argument"), ([:a, :a], [:mut, :mut], [:self, :a, :b], "twice"),
    ([:ret, :ret], [:a, :a], [:self, :a, :b], "twice"), ([:a], [:shared], [:self, :a, :b], "unknown mode"), ([:a], [Symbol("into c")], [:self, :a, :b], "unknown mode"),
    ([:ret], [:c], [:self, :a, :b], "unknown origin"), ([:ret], [:mut], [:self, :a, :b], "unknown origin"), ([:a], [Symbol("onto b")], [:self, :a, :b], "unknown mode"), ([:a], Symbol[], [:self, :a, :b], "cannot be read"),
    (Symbol[], Symbol[], [:self, :a], "number of arguments")]

# A ledger for one body, in which the calls of methods get the tickets that `kinds` says, in order: the id of a row, or `:trusted`. The solution is text
function verify_ledger(@nospecialize(tt), kinds::Vector{Any}, text::String)
    e = TicketExample("", [TicketBody(tt, (), Any[])], "")
    return invokelatest(_verify_ledger, BorrowCoreTest.CORE[], stage1_table(), tt, kinds, parse_solution(replace(text, r"^ +"m => "")))
end
function _verify_ledger(BC, table, @nospecialize(tt), kinds, S)
    key = BC.FnKey(instance_of(tt))
    L = BC.Ledger(Base.get_world_counter(), key, table)
    fn = BC.add_fn!(L, key, BC.infer_ir(BC.KernelInterpreter(L.world), key))
    left = copy(kinds)
    for idx in 1:length(fn.ir.stmts)
        s = fn.ir.stmts[idx][:stmt]
        ts = Meta.isexpr(s, :call) ? Any[BC.dispatch_type(o.type) for o in BC.call_operands(fn.ir, s)] : Any[Core.Builtin]
        if ts[1] <: Core.Builtin
            push!(fn.tickets, BC.Ticket(idx, BC.T_FORM))
        else
            k = popfirst!(left)
            push!(fn.tickets, BC.Ticket(idx, 1, k isa Int ? BC.T_ROW : BC.T_TRUSTED, k isa Int ? k : 0, BC.FnKey(instance_of(Tuple{ts...}))))
        end
    end
    isempty(left) || error("too many tickets")
    return _solved_ledger(BC, L, S)
end
# `if !_borrowck_guard(); _borrowck_unchecked(); end` around the text of block 3, for one argument in region 1
around(mode, ret, vars, body, i, last) = """
    fn main checked
    region 1 $mode
    var 1 1
    $(vars)params _ 1
    ret $ret
    block 1
    in 1
    call _ guard _ @2.1
    goto 2 4
    block 2
    in 1
    goto 3
    block 3
    in 1
    $(body)
    block 4
    in 1
    call _ unchecked _ @$i.1
    throw @$last
    end
    """
const TRUSTED_GUARD = "fn guard trusted row\nparams _\nret none\nend\n"
const TRUSTED_UNCHECKED = "fn unchecked trusted row\nparams _\nret none\nend\n"
const TRUSTED_ENTRY = around("mut", "none", "var 2 1\n", "call 2 t _ 1 @6.1\n ret @8", 10, 11) * TRUSTED_GUARD *
    "fn t trusted because\nregion 1 mut\nvar 1 1\nparams _ 1\nret 1\nend\n" * TRUSTED_UNCHECKED
const LOST_ENTRY = around("mut", "none", "var 2 2\n", "call 2 t _ _ @6.1\n ret @8", 10, 11) * TRUSTED_GUARD *
    "fn t trusted because\nparams _ _\nret new\nend\n" * TRUSTED_UNCHECKED

@testset "signatures" begin
    BC = BorrowCoreTest.CORE[]
    modes = modes_of = Dict('_' => BC.MODE_VALUE, 'b' => BC.MODE_B, 'm' => BC.MODE_M, 'v' => BC.MODE_V)
    sig_of(meta, m, tracked) = invokelatest(BC.verify_own_signature, meta, m, tracked, meta.trusted !== nothing)
    @testset "$(s[1])" for s in SIGNATURES
        m = instance_of(s[1]).def
        r = sig_of(BC.own_meta(m), m, Bool[BC.kind(t) === BC.K_TRACKED for t in s[1].parameters])
        if s[2] isa String
            @test r isa String && occursin(s[2], r)
        else
            @test (r.group, r.mode, r.ret) == (s[2], [modes[x] for x in s[3]], s[4] isa Symbol ? getglobal(BC, s[4]) : s[4])
        end
    end
    m = instance_of(Tuple{typeof(VP.own2),Int,Int,Int}).def
    @testset "$names $ms" for (names, ms, slots, why) in WRONG_SIGNATURES
        r = sig_of(BC.OwnMeta(names, ms, nothing, slots), m, [false, true, true])
        @test r isa String && occursin(why, r)
    end
    own(names, modes, slots, m, tracked, trusted) = invokelatest(BC.verify_own_signature, BC.OwnMeta(names, modes, nothing, slots), m, tracked, trusted)
    @test own(Symbol[], Symbol[], Symbol[], m, Bool[], false) == "the signature cannot be read"
    # a mode for an argument that never has a reference, going by its declared type
    vm = only(methods(Core.eval(Module(), :((f(ret::Int, v::Vector{Int}, x::T, k::Int, r::Int...) where T = 1; f)))))
    for (names, yes) in Any[(Symbol[], true), ([:v], true), ([:x], true), ([:ret], true), ([:v, :x, :ret], true), ([:k], false), ([:r], false), ([:v, :k], false)]
        @test (names, invokelatest(BC.verify_modes, BC.OwnMeta(names, [:mut for _ in names], nothing, [:self, :ret, :v, :x, :k, :r]), vm)) == (names, yes)
    end
    # only the last slot of a trusted method with varargs can stand for several operands
    va = instance_of(Tuple{typeof(VP.t_varargs),VP.Box}).def
    for (method, trusted, ok) in ((va, true, true), (va, false, false), (m, true, false), (m, false, false))
        r = own(Symbol[], Symbol[], [:self, :a, :b], method, [false, true, true, true], trusted)
        @test ok ? r.group == [0, 2, 3, 3] : r == "the number of arguments does not fit"
    end
    # `into` says nothing between two arguments without a region
    r = own([:a], [Symbol("into b")], [:self, :a, :b], m, [false, false, false], false)
    @test r isa BC.VerifySignature && r.group == [0, 0, 0]
    # rows
    row(modes, ret, tracked) = invokelatest(BC.verify_row_signature, invokelatest(BC.mkrow, 1, m, m.sig, BC.L_CALL, modes, ret), tracked)
    @testset "$modes $ret $tracked" for (modes, ret, tracked, want) in Any[
            ((:mut, :borrow), 1, [false, true, true], ([0, 2, 3], "_mb", 2)),
            ((:mut, :borrow), 2, [false, true, true], ([0, 2, 3], "_mb", 3)),
            ((:borrow, :into1), 1, [false, true, true], ([0, 2, 2], "_bb", 2)),
            ((:mut, :into1), :new, [false, false, true], ([0, 0, 3], "__m", :RET_NEW)),
            ((:mut, :move), :new, [false, true, true], ([0, 2, 3], "_mv", :RET_NEW)),
            ((:mut, :move), :static, [false, true, false], ([0, 2, 0], "_m_", :RET_NONE)),
            ((:mut, :value), 1, [false, true, true], nothing),
            ((:value, :mut), 2, [true, false, true], nothing)]
        r = row(modes, ret, tracked)
        want === nothing ? (@test r == "the row does not allow a reference here") :
            @test (r.group, r.mode, r.ret) == (want[1], [modes_of[x] for x in want[2]], want[3] isa Symbol ? getglobal(BC, want[3]) : want[3])
    end
end

# (name, ledger, the rules that are broken)
function set_mode!(BC, L, i, mode)
    c = L.cfns[i]
    map!(m -> m === BC.MODE_VALUE ? m : mode, c.mode, c.mode)
    return true
end
const BODY_CASES = Any[
    ("a trusted method", () -> verify_ledger(Tuple{typeof(VP.entry),VP.Box}, Any[20, :trusted, 21], TRUSTED_ENTRY), ""),
    ("a result from an argument without a region", () -> verify_ledger(Tuple{typeof(VP.entry2),VP.Box}, Any[20, :trusted, 21], LOST_ENTRY), "C2"),
    ("the result of a body is in no region", () -> verify_ledger(Tuple{typeof(VP.plainresult2),VP.Box,Int}, Any[20, 21],
        replace(around("move", "new", "", "ret 1 @5", 7, 8), "params _ 1" => "params _ 1 _") * TRUSTED_GUARD * TRUSTED_UNCHECKED), "C5"),
    ("`into` an argument without a region", () -> verify_ledger(Tuple{typeof(VP.plaintarget),VP.Box,Int}, Any[20, 21],
        replace(around("borrow", "none", "", "ret @6", 8, 9), "params _ 1" => "params _ 1 _") * TRUSTED_GUARD * TRUSTED_UNCHECKED), "C5"),
    ("a trusted method with `into` an argument without a region", () -> verify_ledger(Tuple{typeof(VP.entry3),VP.Box}, Any[20, :trusted, 21],
        around("borrow", "none", "", "call _ t _ 1 _ @6.1\nret @8", 10, 11) * TRUSTED_GUARD * "fn t trusted because\nregion 1 borrow\nvar 1 1\nparams _ 1 _\nret new\nend\n" * TRUSTED_UNCHECKED), "C2"),
    ("a static result with a reference", () -> verify_ledger(Tuple{typeof(VP.static2),VP.Box}, Any[20, 21], around("borrow", "none", "", "ret @5", 7, 8) * TRUSTED_GUARD * TRUSTED_UNCHECKED), "C5 C6"),
    ("an origin, but no reference", () -> verify_ledger(Tuple{typeof(VP.noreference),VP.Box}, Any[20, 21], around("borrow", "none", "", "ret @5", 7, 8) * TRUSTED_GUARD * TRUSTED_UNCHECKED), ""),
    ("a result from an argument without a region that nobody uses", () -> verify_ledger(Tuple{typeof(VP.entry2),VP.Box}, Any[20, :trusted, 21],
        replace(LOST_ENTRY, "call 2 t" => "call _ t")), ""),
    ("a closure that is given by its parts", () -> parts_ledger(), "")]

# `closed`: the closure has no variable, and `unused` gets what it captures as two parameters
function parts_ledger()
    BC = BorrowCoreTest.CORE[]
    key = invokelatest(BC.FnKey, instance_of(Tuple{typeof(VP.closed),VP.Box,Vector{Int}}))
    ir = invokelatest(BC.infer_ir, invokelatest(BC.KernelInterpreter, Base.get_world_counter()), key)
    closure = C.widenconst(ir.stmts[6][:type])
    e = TicketExample("closed", [TicketBody(Tuple{typeof(VP.closed),VP.Box,Vector{Int}}, (), Any[F, F, ROW => 14, ROW => 14, B, F, BODY => 2, F]),
                                 TicketBody(Tuple{typeof(VP.unused),closure,Int}, (), Any[F])], """
        fn closed checked
        region 1 borrow
        region 2 borrow
        var 1 1
        var 2 2
        params _ 1 2
        ret none
        block 1
        in 1 2
        read 1 @3
        read 2 @4
        call _ unused _ _ _ 1 2 @7.1
        ret @8
        end
        fn unused checked
        region 1 borrow
        region 2 borrow
        var 1 1
        var 2 2
        params _ _ _ 1 2
        ret none
        block 1
        in 1 2
        ret @1
        end
        """)
    S = expected_solution(e)
    copyto!(S.cfns[2].origin, [1, 2, 3, 2, 2])
    return invokelatest(_solved_ledger, BC, ticket_ledger(e), S)
end

# Changes of a right ledger, and the rules that it breaks. `false` if there is nothing to change
function change_op!(BC, L, i, kind; args=nothing, kw...)
    for b in L.cfns[i].blocks, (j, op) in enumerate(b.ops)
        op.kind === kind && op.args != Int[0] || continue
        new = (; idx=op.idx, n=op.n, fn=op.fn, kw...)
        b.ops[j] = BC.Op(op.kind, new.idx, op.dst, args === nothing ? op.args : args; n=new.n, fn=new.fn)
        return true
    end
    return false
end
ledger_named(name) = solved_ledger(only(e for e in TICKET_LEDGERS if e.name == name))
case_named(name) = only(x for x in BODY_CASES if x[1] == name)[2]()
function retype!(BC, L, i, ts::Pair...)     # other types for a trusted function, also in its key
    T = Any[L.cfns[i].argtypes...]
    foreach(p -> T[p.first] = p.second, ts)
    return replace_cfn!(BC, L, i; argtypes=T)
end
move_ticket!(BC, t; idx=Int(t.idx), n=Int(t.n), kind=t.kind, id=Int(t.id), callee=t.callee) = BC.Ticket(idx, n, kind, id, callee)
const PARTS, TRUSTED = "a closure that is given by its parts", "a trusted method"
const BODY_CHANGES = Any[
    ("another entry point", () -> ledger_named("keep"), "C1", (BC, L) -> (reverse!(L.order); true)),
    ("a function without a body", () -> ledger_named("keep"), "C1", (BC, L) -> (pop!(L.order); true)),
    ("more bodies than functions", () -> ledger_named("same"), "C1", (BC, L) -> (append!(L.order, L.order[[1, 1, 1]]); true)),
    ("a body has a wrong number", () -> ledger_named("keep"), "C1", (BC, L) -> (f = L.order[2]; L.order[2] = BC.KFn(f.key, 3, f.ir, f.tickets, f.refusals, 0, f.cfn); true)),
    ("a body without code", () -> ledger_named("keep"), "C1", (BC, L) -> (L.order[2].ir = nothing; true)),
    ("a body counts as a row", () -> ledger_named("keep"), "C1", (BC, L) -> replace_cfn!(BC, L, 2; row=3)),
    ("a trusted function with other types", () -> ledger_named("elem"), "C2", (BC, L) -> retype!(BC, L, 3, 3 => Char)),
    ("a trusted function with a parameter less", () -> ledger_named("elem"), "C2 C6 R5", (BC, L) -> (c = L.cfns[3]; foreach(pop!, (c.params, c.group, c.mode, c.origin)); true)),
    ("a trusted function hides an argument", () -> ledger_named("elem"), "C2 R5", (BC, L) -> (c = L.cfns[3]; c.params[2] = 0; c.group[2] = 0; c.mode[2] = BC.MODE_VALUE; c.ret = BC.RET_NONE; true)),
    ("a trusted method with another mode", () -> case_named(TRUSTED), "C2", (BC, L) -> set_mode!(BC, L, 3, BC.MODE_B)),
    ("a trusted method with a new result", () -> case_named(TRUSTED), "C2", (BC, L) -> (L.cfns[3].ret = BC.RET_NEW; true)),
    ("a row for a trusted method", () -> case_named(TRUSTED), "C2 C3", (BC, L) -> replace_cfn!(BC, L, 3; row=20)),
    ("two tickets for one call", () -> ledger_named("keep"), "C3", (BC, L) -> (ts = L.order[1].tickets; insert!(ts, 5, ts[5]); true)),
    ("a ticket of a row that does not exist", () -> ledger_named("elem"), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[5] = move_ticket!(BC, ts[5]; id=1000); true)),
    ("a body counts as trusted", () -> ledger_named("keep"), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[5] = move_ticket!(BC, ts[5]; kind=BC.T_TRUSTED); true)),
    ("a trusted method counts as read", () -> case_named(TRUSTED), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[6] = move_ticket!(BC, ts[6]; kind=BC.T_BODY); true)),
    ("a trusted method counts as a row", () -> case_named(TRUSTED), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[6] = move_ticket!(BC, ts[6]; kind=BC.T_ROW); true)),
    ("a ticket of an unknown kind", () -> ledger_named("keep"), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[5] = move_ticket!(BC, ts[5]; kind=0x08); true)),
    ("an unknown kind, at a statement without a call", () -> ledger_named("keep"), "C3", (BC, L) -> (ts = L.order[1].tickets; ts[1] = move_ticket!(BC, ts[1]; kind=0x08); true)),
    ("another case", () -> ledger_named("pick"), "C3", (BC, L) -> change_op!(BC, L, 1, BC.OP_CALL; n=2)),
    ("the origin of a parameter", () -> ledger_named("keep"), "C4", (BC, L) -> (L.cfns[1].origin[2] = 3; true)),
    ("a part of no argument", () -> case_named(PARTS), "C4", (BC, L) -> (L.cfns[2].origin[5] = 6; true)),
    ("a part of a plain argument", () -> case_named(PARTS), "C4", (BC, L) -> (L.cfns[2].origin[5] = 3; true)),
    ("no part has a variable", () -> case_named(PARTS), "C4 C6", function (BC, L)
        c = L.cfns[2]
        c.params[4:5] .= 0; c.group[4:5] .= 0; c.mode[4:5] .= BC.MODE_VALUE
        empty!(c.blocks[1].usable)
        change_op!(BC, L, 1, BC.OP_CALL; args=[0, 0, 0, 0, 0])
    end),
    ("an inferred result that is not there", () -> ledger_named("made"), "C4", (BC, L) -> (L.cfns[3].ret = BC.RET_NEW; true)),
    ("a signature with parts", () -> ledger_named("elem"), "C4", function (BC, L)  # a `Vector` has no parts
        c = L.cfns[1]
        push!(c.params, 1); push!(c.origin, 2); push!(c.group, 4); push!(c.mode, c.mode[2])
        c.params[2] = c.group[2] = 0; c.mode[2] = BC.MODE_VALUE
        true
    end),
    ("an inferred signature counts as written", () -> ledger_named("keep"), "C5", (BC, L) -> replace_cfn!(BC, L, 2; annotated=true)),
    ("a call does not say what it is given", () -> ledger_named("keep"), "C6", (BC, L) -> change_op!(BC, L, 1, BC.OP_CALL; args=[0, 0, 0, 2])),
    ("a row does not say what it is given", () -> ledger_named("elem"), "C6", (BC, L) -> change_op!(BC, L, 1, BC.OP_CALL; args=[0, 0, 0])),
    ("a call says nothing about the parts", () -> case_named(PARTS), "C6", (BC, L) -> change_op!(BC, L, 1, BC.OP_CALL; args=[0, 0, 0, 0, 0])),
    ("a call does not mention one of the parts", () -> case_named(PARTS), "C6", (BC, L) -> change_op!(BC, L, 1, BC.OP_CALL; args=[0, 0, 0, 1, 0])),
    ("a result is not mentioned", () -> ledger_named("same"), "C6", (BC, L) -> (L.cfns[1].blocks[3].retv = 0; true)),
    ("a return counts as an exception", () -> ledger_named("same"), "C6", (BC, L) -> (b = L.cfns[1].blocks[3]; b.retv = 0; b.term = BC.TERM_THROW; true)),
    ("a return that is another statement", () -> ledger_named("made"), "C6", (BC, L) -> (L.cfns[1].blocks[3].retidx = 9; true)),
    ("both the call and its ticket at another statement", () -> ledger_named("elem"), "C6", (BC, L) -> move_call!(BC, L, 6, 1)),
    ("both the call and its ticket at no statement", () -> ledger_named("elem"), "C6", (BC, L) -> move_call!(BC, L, 100, 1)),
    ("both the call and its ticket for no case", () -> ledger_named("elem"), "C6", (BC, L) -> move_call!(BC, L, 5, 2)),
    ("both the call and its ticket at a call of something else", () -> ledger_named("elem"), "C6", (BC, L) -> move_call!(BC, L, 2, 2))]
# the call of statement 5 in `elem`
function move_call!(BC, L, idx, n)
    ts = L.order[1].tickets
    ts[5] = move_ticket!(BC, ts[5]; idx, n)
    ops = L.cfns[1].blocks[3].ops
    ops[1] = BC.Op(BC.OP_CALL, idx, 0, ops[1].args; n, fn=ops[1].fn)
    return true
end

@testset "bodies" begin
    BC = BorrowCoreTest.CORE[]
    @testset "$name" for (name, make, code) in BODY_CASES
        rs = invokelatest(BC.verify, make())
        @test rule_codes(rs) == split(code)
    end
    @testset "$name" for (name, make, code, change) in BODY_CHANGES
        L = make()
        @test invokelatest(BC.verify, L) == []
        @test invokelatest(change, BC, L)
        @test rule_codes(invokelatest(BC.verify, L)) == split(code)
    end
end

# Programs that went through the kernel up to the solver, for what the ledgers above do not have
module KernelPrograms
using Base: @borrowck, @own
@own trusted="t" a=:mut b=into(a) t_into(a::Vector{Vector{Int}}, b::Vector{Int}) = nothing
@own trusted="t" a=:mut t_mut(a::Vector{Int}) = nothing
@own a=:mut not_trusted(a::Vector{Int}) = nothing
@own trusted="t" xs=:borrow t_varargs(xs...) = nothing
@own x=:mut v=into(x) group(x::Vector{Vector{Int}}, v::Vector{Int}) = (t_into(x, v); 1)
@own x=:mut mutates(x::Vector{Int}) = (t_mut(x); 1)
@borrowck several(x::Vector{Int}) = (t_varargs(x, x); 1)
@borrowck gives(x::Vector{Int}) = (y = move([1]); y[1])
@borrowck element(x::Vector{Int}) = x[1]
@borrowck narrow(x::Int, b::Bool) = (y = b ? x : "a"; y isa Int ? y : 0)
@own ret=:static static(x::Vector{Int}) = 1
@noinline one_arg(x) = x[1]
@noinline two_args(x, i) = x[i]
@noinline rest(x, xs...) = x[1] + length(xs)
@borrowck calls(x::Vector{Int}) = one_arg(x) + two_args(x, 1)
@borrowck varargs(x::Vector{Int}) = rest(x, x, x) + rest(x)
@borrowck throws(x::Int) = throw(1)
@borrowck asks(x::Vector{Int}) = length(x)
@borrowck counts(n::Int) = (s = 0; for i in 1:n; s += i; end; s)
struct Pair2; a::Int; b::Vector{Int}; end
@borrowck makes(x::Int) = Pair2(x, [x]).a
@noinline apply(f, x) = f(x)
@borrowck captures(x::Vector{Int}, z::Vector{Int}, n::Int) = apply(y -> (y + n) + (x[1] + z[1]), 1)
@noinline maybe(x) = 1
@borrowck nullable(x::Vector{Int}) = maybe(x)
end
const KP = KernelPrograms
function kernel_ledger(@nospecialize(f), @nospecialize(types))
    r = run_check(f, Tuple{types...}, stage1_table(); upto=:solve)
    # that a method has no signature is a matter of the policy, not of the solution
    r.status === :solved || r.status === :violations && all(v -> v[2].rule === :no_signature, r.violations) || error("$f: $(r.status) $(BorrowCoreTest.phrases(r)) $(r.text)")
    return r.ledger
end
cfn_named(L, name) = only(c for c in L.cfns if contains(c.name, name))
# Another function in the place of a trusted one, also in the tickets
function rekey!(BC, L, i, mi; row=L.cfns[i].row, argtypes=L.cfns[i].argtypes)
    old, key = L.cfns[i].key, BC.FnKey(mi)
    for fn in L.order, (j, t) in enumerate(fn.tickets)
        t.callee === old && (fn.tickets[j] = move_ticket!(BC, t; callee=key))
    end
    return replace_cfn!(BC, L, i; key, row, argtypes)
end
const KERNEL_CASES = Any[(KP.group, (Vector{Vector{Int}}, Vector{Int})), (KP.mutates, (Vector{Int},)), (KP.several, (Vector{Int},)), (KP.gives, (Vector{Int},)),
    (KP.element, (Vector{Int},)), (KP.narrow, (Int, Bool)), (KP.static, (Vector{Int},)), (KP.calls, (Vector{Int},)), (KP.varargs, (Vector{Int},)), (KP.makes, (Int,)), (KP.counts, (Int,)), (KP.throws, (Int,)), (KP.asks, (Vector{Int},)),
    (KP.captures, (Vector{Int}, Vector{Int}, Int)), (KP.nullable, (Vector{Int},))]
const KERNEL_CHANGES = Any[
    ("another entry point, and nothing else", KP.calls, "C1", (BC, L) -> BC.Ledger(L.world, L.order[2].key, L.table, L.fns, L.order, L.evidence, L.refusals, L.cfns)),
    ("one region of a trusted method counts as two", KP.group, "C2 R7", (BC, L) -> (c = cfn_named(L, "t_into"); v = c.params[3]; c.vars[v].parent = v; c.group[3] = 3; L)),
    ("a row for a more general method", KP.element, "C2", function (BC, L)
        c = cfn_named(L, "getindex")
        general = which(getindex, (AbstractArray, Vararg{Int}))
        rekey!(BC, L, c.number, C.specialize_method(general, c.key.mi.specTypes, Core.svec()))
        L
    end),
    ("a row for types that it does not have", KP.element, "C2", function (BC, L)
        c = cfn_named(L, "getindex")
        T = Any[c.argtypes[1], Array{Int,3}, Int]
        rekey!(BC, L, c.number, instance_of(Tuple{T...}); argtypes=T)
        L
    end),
    ("a method with a signature counts as trusted", KP.mutates, "C2", function (BC, L)
        c = cfn_named(L, "t_mut")
        T = Any[typeof(KP.not_trusted), Vector{Int}]
        rekey!(BC, L, c.number, instance_of(Tuple{T...}); argtypes=T)
        L
    end),
    ("a ticket for another row", KP.element, "C3", (BC, L) -> (ts = L.order[1].tickets; i = findfirst(t -> t.id == 3, ts); ts[i] = move_ticket!(BC, ts[i]; id=4); L)),
    ("an operand less of a trusted method", KP.several, "C6", function (BC, L)
        c = cfn_named(L, "t_varargs")
        T = Any[c.argtypes[1:2]...]
        rekey!(BC, L, c.number, instance_of(Tuple{T...}); argtypes=T)
        c = L.cfns[c.number]
        foreach(pop!, (c.params, c.origin, c.group, c.mode))
        for b in L.cfns[1].blocks, op in b.ops
            op.kind === BC.OP_CALL && op.fn == c.number && pop!(op.args)
        end
        L
    end),
    ("a call of a method with an argument more", KP.calls, "C6", function (BC, L)
        one, two = cfn_named(L, "one_arg"), cfn_named(L, "two_args")
        ts = L.order[1].tickets
        i = findfirst(t -> t.callee === one.key, ts)
        ts[i] = move_ticket!(BC, ts[i]; callee=two.key)
        for b in L.cfns[1].blocks, (j, op) in enumerate(b.ops)
            op.kind === BC.OP_CALL && op.fn == one.number && (b.ops[j] = BC.Op(op.kind, op.idx, op.dst, [op.args; 0]; n=op.n, fn=two.number))
        end
        L
    end),
    ("a ticket for a row that reads and does not exist", KP.asks, "C3", (BC, L) -> (ts = L.order[1].tickets; i = findfirst(t -> t.id == 2, ts); ts[i] = move_ticket!(BC, ts[i]; id=1000); L)),
    ("an exception counts as a return", KP.throws, "C6", function (BC, L)
        for b in L.cfns[1].blocks
            b.term === BC.TERM_THROW && (b.term = BC.TERM_RET)
        end
        L
    end),
    ("a part without a reference", KP.captures, "", function (BC, L)
        c = cfn_named(L, "apply")
        push!(c.params, 0); push!(c.origin, 2); push!(c.group, 0); push!(c.mode, BC.MODE_VALUE)
        for b in L.cfns[1].blocks, op in b.ops
            op.kind === BC.OP_CALL && op.fn == c.number && push!(op.args, 0)
        end
        L
    end),
    ("a body counts as trusted, and has nothing", KP.nullable, "C1", (BC, L) -> (c = cfn_named(L, "maybe"); empty!(c.blocks); replace_cfn!(BC, L, c.number; status=:trusted); L)),
    ("a part of something with an abstract type", KP.nullable, "C4", function (BC, L)
        c = cfn_named(L, "maybe")
        c.argtypes[2] = L.order[c.number].ir.argtypes[2] = Union{Nothing,Vector{Int}}
        push!(c.params, c.params[2]); push!(c.origin, 2); push!(c.group, 3); push!(c.mode, c.mode[2])
        c.params[2] = c.group[2] = 0; c.mode[2] = BC.MODE_VALUE
        for b in L.cfns[1].blocks, op in b.ops
            op.kind === BC.OP_CALL && op.fn == c.number && (push!(op.args, op.args[2]); op.args[2] = 0)
        end
        L
    end)]
@testset "ledgers of the kernel" begin
    BC = BorrowCoreTest.CORE[]
    types = IdDict{Any,Any}(KERNEL_CASES)
    @testset "$f" for (f, ts) in KERNEL_CASES
        @test rule_codes(invokelatest(BC.verify, kernel_ledger(f, ts))) == []
    end
    @testset "$name" for (name, f, code, change) in KERNEL_CHANGES
        L = invokelatest(change, BC, kernel_ledger(f, types[f]))
        @test rule_codes(invokelatest(BC.verify, L)) == split(code)
    end
end

#############################
# Random changes            #
#############################

function copy_ledger(BC, L)
    M = BC.Ledger(L.world, L.entry, L.table)
    for c in L.cfns
        d = BC.CFn(c.number, c.name, c.status, c.reason, c.key, c.row, c.annotated, copy(c.argtypes), [BC.Var(v.parent, v.ssa, v.type) for v in c.vars],
                   copy(c.params), copy(c.origin), copy(c.group), copy(c.mode), c.ret,
                   [BC.Block(copy(b.ops), copy(b.succs), b.handler, b.term, b.retv, b.retidx, copy(b.usable)) for b in c.blocks], copy(c.violations), copy(c.lints))
        push!(M.cfns, d)
    end
    for fn in L.order
        g = BC.KFn(fn.key, fn.number, fn.ir, copy(fn.tickets), copy(fn.refusals), fn.maker, fn.cfn === nothing ? nothing : M.cfns[fn.number])
        push!(M.order, g)
        M.fns[fn.key] = g
    end
    return M
end

# Make groups and modes agree with the regions, so that a change of a region is not only refused for its form
function regroup!(BC, c)
    root(v) = (n = 0; while c.vars[v].parent != v && n < 100; v = c.vars[v].parent; n += 1; end; v)
    for i in eachindex(c.params)
        c.params[i] == 0 && continue
        g = findfirst(j -> c.params[j] != 0 && root(c.params[j]) == root(c.params[i]), eachindex(c.params))
        c.group[i] = g
        c.mode[i] = c.mode[g]
    end
    c.ret > 0 && c.ret <= length(c.group) && c.group[c.ret] != 0 && (c.ret = c.group[c.ret])
end

function random_op(BC, L, c)
    v() = rand(eachindex(c.vars))
    k = rand([BC.OP_ALLOC, BC.OP_COPY, BC.OP_LOAD, BC.OP_STORE, BC.OP_READ, BC.OP_WRITE, BC.OP_CALL, BC.OP_CALL, BC.OP_CALL, BC.OP_RELEASE])
    k === BC.OP_ALLOC && return BC.Op(k, 0, v(), [v() for _ in 1:rand(0:2)])
    k === BC.OP_COPY && return BC.Op(k, 0, v(), [v() for _ in 1:rand(1:2)])
    k === BC.OP_LOAD && return BC.Op(k, 0, v(), [v()])
    k === BC.OP_STORE && return BC.Op(k, 0, 0, [v(), v()])
    k === BC.OP_CALL || return BC.Op(k, 0, 0, [v()])
    f = rand(eachindex(L.cfns))
    n = max(0, length(L.cfns[f].params) + (rand() < 0.05 ? rand(-1:1) : 0))
    args = Int[i <= length(L.cfns[f].params) && L.cfns[f].params[i] == 0 && rand() < 0.95 ? 0 : rand() < 0.1 ? 0 : v() for i in 1:n]
    return BC.Op(k, 0, rand(Bool) ? v() : 0, args; fn=f)
end

# One change of the operations, the blocks or the claims. The form is mostly right afterwards
function change_solution!(BC, L)
    bodies = [c for c in L.cfns if !isempty(c.blocks)]
    c = rand() < 0.1 ? rand(L.cfns) : rand(bodies)
    what = rand(1:20)
    modes = [BC.MODE_B, BC.MODE_M, BC.MODE_V]
    if what <= 2 && !isempty(c.vars)        # regions
        v = rand(eachindex(c.vars))
        c.vars[v].parent = rand(eachindex(c.vars))
        regroup!(BC, c)
    elseif what == 3
        push!(c.vars, BC.Var(length(c.vars) + 1, 0, Any))
    elseif what <= 5                        # modes
        gs = filter(!=(0), c.group)
        isempty(gs) && return
        g, m = rand(gs), rand(modes)
        foreach(i -> c.group[i] == g && (c.mode[i] = m), eachindex(c.group))
    elseif what == 6                        # the result
        c.ret = rand([BC.RET_NONE, BC.RET_NEW, c.group...])
    elseif what == 7 && length(L.cfns) < 5  # another function to call
        d = BC.CFn(length(L.cfns) + 1, "extra$(length(L.cfns))", :trusted, L.entry)
        for i in 1:rand(0:3)
            push!(d.vars, BC.Var(rand([i, 1]), 0, Any)); push!(d.params, i); push!(d.origin, i); push!(d.argtypes, Any); push!(d.group, i); push!(d.mode, rand(modes))
        end
        regroup!(BC, d)
        d.ret = rand([BC.RET_NONE, BC.RET_NEW, d.group...])
        push!(L.cfns, d)
    elseif !isempty(c.blocks) && !isempty(c.vars)
        i = rand(eachindex(c.blocks))
        b, v, nb = c.blocks[i], rand(eachindex(c.vars)), length(c.blocks)
        if what <= 9                        # usable variables
            i == 1 || (v in b.usable ? delete!(b.usable, v) : push!(b.usable, v))
        elseif what == 10
            b.handler = rand(Bool) ? 0 : rand(2:max(2, nb))
        elseif what == 11 && b.term === BC.TERM_GOTO
            rand(Bool) && length(b.succs) > 1 ? deleteat!(b.succs, rand(eachindex(b.succs))) : push!(b.succs, rand(2:max(2, nb)))
        elseif what == 12 && b.term === BC.TERM_RET
            b.retv = rand(Bool) ? 0 : v
        elseif what == 13 && nb < 6         # split the block: a new one gets its second half
            k = rand(0:length(b.ops))
            d = BC.Block(b.ops[k+1:end], b.succs, b.handler, b.term, b.retv, 0, copy(b.usable))
            c.blocks[i] = BC.Block(b.ops[1:k], [nb + 1], b.handler, BC.TERM_GOTO, 0, 0, b.usable)
            push!(c.blocks, d)
        elseif what <= 15 && !isempty(b.ops)
            j = rand(eachindex(b.ops))
            op = b.ops[j]
            if what == 14
                deleteat!(b.ops, j)
            elseif !isempty(op.args) && rand(Bool)
                args = copy(op.args)
                args[rand(eachindex(args))] = v
                b.ops[j] = BC.Op(op.kind, op.idx, op.dst, args; n=op.n, fn=op.fn)
            else
                b.ops[j] = BC.Op(op.kind, op.idx, op.dst == 0 && op.kind !== BC.OP_CALL ? 0 : v, op.args; n=op.n, fn=op.fn)
            end
        elseif length(b.ops) < 10
            insert!(b.ops, rand(1:length(b.ops)+1), random_op(BC, L, c))
        end
    end
    return
end

const RULES_R = ["R$i" for i in 1:10]
fuzz_solutions(BC, seeds, n) = invokelatest(_fuzz_solutions, BC, seeds, n)
function _fuzz_solutions(BC, seeds, n)
    pool = [copy_ledger(BC, L) for L in seeds]
    accepted, wrong = 0, Any[]
    only_ = Dict(r => 0 for r in RULES_R)       # solutions that only this rule refuses
    seen = Dict(r => 0 for r in RULES_R)        # those of them that go wrong
    whats = Dict{String,Set{Symbol}}(r => Set{Symbol}() for r in RULES_R)
    refused_form = 0
    for _ in 1:n
        L = copy_ledger(BC, rand(Bool) ? rand(seeds) : rand(pool))
        foreach(_ -> change_solution!(BC, L), 1:rand(1:4))
        cs = codes(BC.verify_rules(L))
        if isempty(cs)
            accepted += 1
            e = VerifyRun.find_error(BC, L, RUNS)
            e === nothing || push!(wrong, (e, L))
            length(pool) < 3000 ? push!(pool, L) : (pool[rand(1:3000)] = L)
        elseif cs[1][1] == 'S'
            refused_form += 1
        elseif length(cs) == 1
            only_[cs[1]] += 1
            if seen[cs[1]] < 200    # that is enough
                e = VerifyRun.find_error(BC, L, RUNS)
                e === nothing || (seen[cs[1]] += 1; push!(whats[cs[1]], e))
            end
        end
    end
    return (; accepted, wrong, only=only_, seen, whats, refused_form)
end

@testset "random changes of solutions" begin
    BC = BorrowCoreTest.CORE[]
    seeds = Any[solution(e) for e in SOLUTIONS if isempty(e.rule)]
    append!(seeds, Any[expected_solution(e) for e in TICKET_LEDGERS])
    append!(seeds, Any[expected_solution(e) for e in OP_LEDGERS if e.expect isa Symbol])
    # the runs of the right ones do not go wrong
    @test all(L -> invokelatest(VerifyRun.find_error, BC, L, 1000) === nothing, seeds)
    r = fuzz_solutions(BC, seeds, MUTANTS)
    println("changed solutions: ", MUTANTS, ", accepted: ", r.accepted, ", wrong form: ", r.refused_form)
    for k in RULES_R
        println("  refused only by ", rpad(k, 4), lpad(r.only[k], 6), ", went wrong: ", lpad(r.seen[k], 4), "  ", join(sort!(collect(r.whats[k])), ' '))
    end
    for (e, L) in first(r.wrong, 3)
        println("ACCEPTED, but goes wrong: ", e, "
", solution_text(L))
    end
    @test isempty(r.wrong)
    @test r.accepted > MUTANTS / 20
    # without this rule, `verify` would accept something that goes wrong, and this test would see it
    @testset "$k" for k in RULES_R
        @test r.seen[k] > 0
    end
end

# Changes of ledgers with bodies, all of which matter. Returns `false` if it changed nothing
function change_ledger!(BC, L)
    i = rand(eachindex(L.cfns))
    c = L.cfns[i]
    fn = rand(L.order)
    body = i <= length(L.order)
    calls = findall(t -> t.kind === BC.T_BODY || t.kind === BC.T_TRUSTED || t.kind === BC.T_ROW && any(r -> r.id == t.id && r.lowering in (BC.L_CALL, BC.L_MOVE), L.table.rows), fn.tickets)
    ops = [(b, j) for b in L.cfns[fn.number].blocks for j in eachindex(b.ops) if b.ops[j].kind === BC.OP_CALL]
    written = !body || c.annotated
    other(x, xs) = (ys = filter(!=(x), xs); isempty(ys) ? nothing : rand(ys))
    what = rand(1:20)
    if what <= 6
        isempty(calls) && return false
        j = rand(calls)
        t = fn.tickets[j]
        if what == 1
            deleteat!(fn.tickets, j)
        elseif what == 2
            insert!(fn.tickets, rand(1:length(fn.tickets)+1), t)
        else
            new = what == 3 ? (; idx=other(Int(t.idx), 1:length(fn.tickets))) : what == 4 ? (; n=other(Int(t.n), 0:4)) :
                what == 5 ? (; kind=other(t.kind, 0x01:0x09)) : (; callee=other(t.callee, [d.key for d in L.cfns]))
            nothing in values(new) && return false
            fn.tickets[j] = move_ticket!(BC, t; new...)
        end
        return true
    elseif what <= 10
        isempty(ops) && return false
        b, j = rand(ops)
        op = b.ops[j]
        if what == 7
            deleteat!(b.ops, j)
        elseif what == 8
            insert!(b.ops, j, op)
        elseif what == 9
            f = other(op.fn, eachindex(L.cfns))
            b.ops[j] = BC.Op(op.kind, op.idx, op.dst, op.args; n=op.n, fn=f)
        elseif rand(Bool)
            b.ops[j] = BC.Op(op.kind, rand(Bool) ? op.idx : op.idx + 1, op.dst, op.args; n=op.n + 1, fn=op.fn)
        else
            ks = findall(!=(0), op.args)
            isempty(ks) && return false
            args = copy(op.args); args[rand(ks)] = 0
            b.ops[j] = BC.Op(op.kind, op.idx, op.dst, args; n=op.n, fn=op.fn)
        end
        return true
    elseif what == 11
        key = other(c.key, [[d.key for d in L.cfns]; BorrowCoreTest.dummy_key(BC)])
        return replace_cfn!(BC, L, i; key)
    elseif what == 12
        return replace_cfn!(BC, L, i; row=other(c.row, 0:25))
    elseif what == 13
        return replace_cfn!(BC, L, i; status=c.status === :trusted ? :checked : :trusted)
    elseif what == 14
        # nothing asks for this field in a trusted function, where the row or the method says it
        body || return false
        return replace_cfn!(BC, L, i; annotated=!c.annotated)
    elseif what == 15
        T = copy(c.argtypes)
        j = rand(eachindex(T))
        T[j] = other(T[j], Any[Int, Vector{Int}, Any, Char, String])
        return replace_cfn!(BC, L, i; argtypes=T)
    elseif what == 16
        c.origin[rand(eachindex(c.origin))] += rand((-1, 1))
        return true
    elseif what == 17
        r = other(c.ret, [BC.RET_NONE, BC.RET_NEW, 1:length(c.params)...])
        # a new result may also be a claim of a body that nobody annotated. Then only the rules R decide
        written || return false
        c.ret = r
        return true
    elseif what == 18
        ks = findall(!=(0), c.params)
        (isempty(ks) || !written) && return false
        g = c.group[rand(ks)]
        m = other(c.mode[g], [BC.MODE_B, BC.MODE_M, BC.MODE_V])
        foreach(k -> c.group[k] == g && (c.mode[k] = m), eachindex(c.group))
        return true
    elseif what == 19
        ks = findall(!=(0), c.params)
        isempty(ks) && return false
        k = rand(ks)
        body && delete!(c.blocks[1].usable, c.params[k])
        c.params[k] = 0
        regroup!(BC, c)
        c.group[k] = 0; c.mode[k] = BC.MODE_VALUE
        return true
    else
        bs = filter(b -> b.term === BC.TERM_RET, L.cfns[fn.number].blocks)
        b = rand(bs)
        rand(Bool) ? (b.retidx += rand((-1, 1))) : (b.retv = b.retv == 0 ? rand([1; eachindex(L.cfns[fn.number].vars)]) : 0)
        return true
    end
end

@testset "random changes of ledgers" begin
    BC = BorrowCoreTest.CORE[]
    ledgers = Any[solved_ledger(e) for e in TICKET_LEDGERS]
    append!(ledgers, Any[make() for (_, make, code) in BODY_CASES if isempty(code)])
    n, bad, found = 0, 0, Dict{String,Int}()
    for _ in 1:div(MUTANTS, 5)
        L = invokelatest(copy_ledger, BC, rand(ledgers))
        invokelatest(change_ledger!, BC, L) || continue
        n += 1
        cs = codes(invokelatest(BC.verify, L))
        foreach(k -> found[k] = get(found, k, 0) + 1, cs)
        if isempty(cs)
            bad += 1
            bad <= 3 && println("ACCEPTED after a change:\n", solution_text(L))
        end
    end
    println("changed ledgers: ", n, ", accepted: ", bad, "; refused by ", join(sort!(["$k $v" for (k, v) in found]), ", "))
    @test bad == 0
    @test issubset(["C$i" for i in 1:6], keys(found))
    # an exception is not an answer
    @test !haskey(found, "C0")
end

# Whatever is in the ledger, there is an answer
@testset "nonsense" begin
    BC = BorrowCoreTest.CORE[]
    num() = rand([-1, 0, 1, 2, 3, 5, typemax(Int), typemin(Int)])
    seeds = Any[solved_ledger(e) for e in TICKET_LEDGERS]
    n = 0
    for _ in 1:div(MUTANTS, 5)
        L = invokelatest(copy_ledger, BC, rand(seeds))
        for _ in 1:rand(1:3)
            c = rand(L.cfns)
            k = rand(1:9)
            k == 1 && !isempty(c.vars) && (rand(c.vars).parent = num())
            k == 2 && (xs = rand([c.params, c.origin, c.group]); isempty(xs) ? push!(xs, num()) : (xs[rand(eachindex(xs))] = num()))
            k == 3 && (c.ret = num())
            k == 4 && !isempty(c.mode) && (c.mode[rand(eachindex(c.mode))] = rand(UInt8))
            k == 5 && push!(rand([c.params, c.origin, c.group]), num())
            isempty(c.blocks) && continue
            b = rand(c.blocks)
            k == 6 && push!(b.ops, invokelatest(BC.Op, rand(0x00:0x0a), num(), num(), num(), [num() for _ in 1:rand(0:3)], num()))
            k == 7 && (b.handler = num(); b.retv = num(); b.retidx = num(); b.term = rand(0x00:0x04))
            k == 8 && push!(b.succs, num())
            k == 9 && push!(b.usable, rand([-1, 0, 7]))
        end
        rs = invokelatest(BC.verify, L)
        "C0" in codes(rs) && (n += 1; n == 1 && println(rs))
    end
    @test n == 0
end

##########################################
# Is each line of verify.jl needed?      #
##########################################

# The answers to all cases that are not random
function all_answers(BC)
    r = Any[]
    add(f) = push!(r, try; rule_codes(f()); catch e; [string(typeof(e))]; end)
    for e in SOLUTIONS
        add(() -> invokelatest(BC.verify_rules, solution(e)))
    end
    for e in TICKET_LEDGERS, (what, code, change) in LINK_CHANGES
        add(() -> (L = solved_ledger(e); invokelatest(change, BC, L); invokelatest(BC.verify, L)))
    end
    for (name, make, code) in BODY_CASES
        add(() -> invokelatest(BC.verify, make()))
    end
    for (name, make, code, change) in BODY_CHANGES
        add(() -> (L = make(); invokelatest(change, BC, L); invokelatest(BC.verify, L)))
    end
    for (name, f, code, change) in KERNEL_CHANGES
        add(() -> invokelatest(BC.verify, invokelatest(change, BC, kernel_ledger(f, only(ts for (g, ts) in KERNEL_CASES if g === f)))))
    end
    return r
end
# Places that no test can notice, because another one refuses the same
const LINES_KNOWN = [
    "\"unknown operation\"" => "S7 is tested before, by `verify_shape`",
    "\"there is no method\"" => "`own_meta` raises an error for a module, which is refused with C0",
    "\"an argument is given by its parts\"" => "the signature has one group for each argument, so `verify_expects` refuses each other number",
    "operands === nothing" => "the loop over the operands raises an error, which is refused with C0"]
if "--lines" in ARGS
    file = joinpath(BorrowCoreTest.COREDIR, "verify.jl")
    text = read(file, String)
    right = all_answers(BorrowCoreTest.CORE[])
    survivors = String[]
    places = findall("verify_bad!(rs, ", text)
    # each of them gives no refusal once. The definition is not one of them, as it has types
    for p in places
        changed = string(text[1:first(p)-1], "verify_none!(rs, ", text[last(p)+1:end], "
verify_none!(rs::Vector{Refusal}, args...) = rs
")
        tmp = tempname()
        write(tmp, changed)
        BC = load_core("verify.jl" => tmp)
        rm(tmp)
        empty!(STAGE1_TABLES)
        line = count('
', text[1:first(p)]) + 1
        invokelatest(all_answers, BC) == right && push!(survivors, string(line, ": ", strip(split(text, '
')[line])))
    end
    load_core()
    println("places that refuse something: ", length(places), ", not noticed without them: ", length(survivors))
    why(s) = (i = findfirst(k -> contains(s, k.first), LINES_KNOWN); i === nothing ? "NO REASON" : LINES_KNOWN[i].second)
    foreach(s -> println("  ", s, "\n      ", why(s)), survivors)
    any(s -> why(s) == "NO REASON", survivors) && exit(1)
end

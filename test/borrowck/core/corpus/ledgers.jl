# Hand-written ledgers, for work on one part of the core without the others.
#
# TICKET_LEDGERS: small programs with what `check` has to find, and what `lower_all!` and `solve!` have to make of it.
#     `ticket_ledger(e)` is the input of `lower_all!`, and `solved_ledger(e)` is the input of `verify` and `account`.
# OP_LEDGERS: what `lower_all!` may leave behind, and what `solve!` has to make of it.
#     `op_ledger(e)` is the input of `solve!`.
#
# Results are compared with `compare_solutions`, so the numbers of variables and the names of functions do not matter.
# `@7.1` at the end of a line of a solution is the statement and the case that the operation is for.

module LedgerPrograms
using Base: @borrowck, @own, drop!
mutable struct Box; v::Vector{Int}; n::Int; end
@own v=:borrow ret=:v same(v::Vector{Int}) = v
@borrowck elem(v::Vector{Int}, i::Int) = v[i]
@own b=:mut v=into(b) keep(b::Box, v::Vector{Int}) = (b.v = v; nothing)
@borrowck made(n::Int) = (b = Box([n], n); b.n = 2; b.v)
@borrowck pick(x::Union{Int,Vector{Int}}) = one_(x)
@borrowck one_(x::Int) = x
@borrowck one_(x::Vector{Int}) = x[1]
@borrowck dropped(n::Int) = (v = [n]; drop!(v); n)
end

"""
One body of a ledger: the signature that is called, the constants of its key, and one entry for each statement of its code, in order.
An entry is `F`, `B`, `I` (a ticket T_FORM, T_BUILTIN, T_INTRINSIC), `ROW => id`, `BODY => k` (the k-th body of this ledger),
or a tuple of the last two, for the cases of a call after union splitting. The signature of a row is taken from the statement.
"""
struct TicketBody
    sig::Any
    consts::Tuple
    tickets::Vector{Any}
end
struct TicketExample
    name::String
    bodies::Vector{TicketBody}
    solution::String
end
const F, B, I, ROW, BODY = :form, :builtin, :intrinsic, :row, :body

# The code around the body of each method with `@own` or `@borrowck`: `if !_borrowck_guard(); _borrowck_unchecked(); end`
guarded(tickets...) = Any[F, ROW => 20, F, F, tickets..., F, ROW => 21, F]

const GETPROPERTY = Any[F, B, F]
const SETPROPERTY = Any[F, F, B, B, F, B, F, F, B, F]
const LP = LedgerPrograms

const TICKET_LEDGERS = [
    # returns its argument
    TicketExample("same", [TicketBody(Tuple{typeof(LP.same),Vector{Int}}, (), guarded(F))], """
        fn same checked
        region 1 borrow
        var 1 1
        params _ 1
        ret 1
        block 1
        in 1
        call _ guard _ @2.1
        goto 2 4
        block 2
        in 1
        goto 3
        block 3
        in 1
        ret 1 @5
        block 4
        in 1
        call _ unchecked _ @7.1
        throw @8
        end
        fn guard trusted row
        params _
        ret none
        end
        fn unchecked trusted row
        params _
        ret none
        end
        """),
    # a row. Its result has no region here, as it is an `Int`
    TicketExample("elem", [TicketBody(Tuple{typeof(LP.elem),Vector{Int},Int}, (), guarded(ROW => 3, F))], """
        fn elem checked
        region 1 borrow
        var 1 1
        params _ 1 _
        ret none
        block 1
        in 1
        call _ guard _ @2.1
        goto 2 4
        block 2
        in 1
        goto 3
        block 3
        in 1
        call _ getindex _ 1 _ @5.1
        ret @6
        block 4
        in 1
        call _ unchecked _ @8.1
        throw @9
        end
        fn guard trusted row
        params _
        ret none
        end
        fn getindex trusted row
        region 1 borrow
        var 1 1
        params _ 1 _
        ret 1
        end
        fn unchecked trusted row
        params _
        ret none
        end
        """),
    # bodies that are read, with a constant in the key, and `setfield!` of a reference. The mode of `setproperty!` is found by the solver
    TicketExample("keep", [TicketBody(Tuple{typeof(LP.keep),LP.Box,Vector{Int}}, (), guarded(BODY => 2, F, F)),
                           TicketBody(Tuple{typeof(setproperty!),LP.Box,Symbol,Vector{Int}}, ((3, :v),), SETPROPERTY)], """
        fn keep checked
        region 1 mut
        var 1 1
        var 2 1
        var 3 1
        params _ 1 2
        ret none
        block 1
        in 1 2
        call _ guard _ @2.1
        goto 2 4
        block 2
        in 1 2
        goto 3
        block 3
        in 1 2
        call 3 setproperty! _ 1 _ 2 @5.1
        ret @7
        block 4
        in 1 2
        call _ unchecked _ @9.1
        throw @10
        end
        fn setproperty! library
        region 1 mut
        var 1 1
        var 2 1
        var 3 1
        params _ 1 _ 2
        ret 1
        block 1
        in 1 2
        read 1 @3
        read 2 @6
        goto 3
        block 2
        in 1 2
        goto 3
        block 3
        in 1 2
        store 1 2 @9
        copy 3 2 @9
        ret 3 @10
        end
        fn guard trusted row
        params _
        ret none
        end
        fn unchecked trusted row
        params _
        ret none
        end
        """),
    # a new array, a constructor of the user, a write of plain data, and a result that is new
    TicketExample("made", [TicketBody(Tuple{typeof(LP.made),Int}, (), guarded(F, ROW => 11, BODY => 2, BODY => 3, BODY => 4, F)),
                           TicketBody(Tuple{Type{LP.Box},Vector{Int},Int}, (), Any[F, F]),
                           TicketBody(Tuple{typeof(setproperty!),LP.Box,Symbol,Int}, ((3, :n),), SETPROPERTY),
                           TicketBody(Tuple{typeof(getproperty),LP.Box,Symbol}, ((3, :v),), GETPROPERTY)], """
        fn made checked
        var 1 1
        var 2 1
        var 3 1
        params _ _
        ret new
        block 1
        in
        call _ guard _ @2.1
        goto 2 4
        block 2
        in
        goto 3
        block 3
        in
        call 1 vect _ _ @6.1
        call 2 Box _ 1 _ @7.1
        call _ setproperty! _ 2 _ _ @8.1
        call 3 getproperty _ 2 _ @9.1
        ret 3 @10
        block 4
        in
        call _ unchecked _ @12.1
        throw @13
        end
        fn Box checked
        region 1 borrow
        var 1 1
        var 2 1
        params _ 1 _
        ret 1
        block 1
        in 1
        alloc 2 1 @1
        ret 2 @2
        end
        fn setproperty! library
        region 1 mut
        var 1 1
        params _ 1 _ _
        ret none
        block 1
        in 1
        read 1 @3
        goto 3
        block 2
        in 1
        goto 3
        block 3
        in 1
        write 1 @9
        ret @10
        end
        fn getproperty library
        region 1 borrow
        var 1 1
        var 2 1
        params _ 1 _
        ret 1
        block 1
        in 1
        load 2 1 @2
        ret 2 @3
        end
        fn guard trusted row
        params _
        ret none
        end
        fn vect trusted row
        params _ _
        ret new
        end
        fn unchecked trusted row
        params _
        ret none
        end
        """),
    # a call with two cases. The argument of the first case is an `Int`
    TicketExample("pick", [TicketBody(Tuple{typeof(LP.pick),Union{Int,Vector{Int}}}, (), guarded(F, (BODY => 2, BODY => 3), F)),
                           TicketBody(Tuple{typeof(LP.one_),Int}, (), guarded(F)),
                           TicketBody(Tuple{typeof(LP.one_),Vector{Int}}, (), guarded(ROW => 3, F))], """
        fn pick checked
        region 1 borrow
        var 1 1
        params _ 1
        ret none
        block 1
        in 1
        call _ guard _ @2.1
        goto 2 4
        block 2
        in 1
        goto 3
        block 3
        in 1
        call _ one1 _ _ @6.1
        call _ one2 _ 1 @6.2
        ret @7
        block 4
        in 1
        call _ unchecked _ @9.1
        throw @10
        end
        fn one1 checked
        params _ _
        ret none
        block 1
        in
        call _ guard _ @2.1
        goto 2 4
        block 2
        in
        goto 3
        block 3
        in
        ret @5
        block 4
        in
        call _ unchecked _ @7.1
        throw @8
        end
        fn one2 checked
        region 1 borrow
        var 1 1
        params _ 1
        ret none
        block 1
        in 1
        call _ guard _ @2.1
        goto 2 4
        block 2
        in 1
        goto 3
        block 3
        in 1
        call _ getindex _ 1 _ @5.1
        ret @6
        block 4
        in 1
        call _ unchecked _ @8.1
        throw @9
        end
        fn guard trusted row
        params _
        ret none
        end
        fn unchecked trusted row
        params _
        ret none
        end
        fn getindex trusted row
        region 1 borrow
        var 1 1
        params _ 1 _
        ret 1
        end
        """),
    # `drop!` is `release`, and has no function of its own
    TicketExample("dropped", [TicketBody(Tuple{typeof(LP.dropped),Int}, (), guarded(ROW => 11, F, ROW => 17, F))], """
        fn dropped checked
        var 1 1
        params _ _
        ret none
        block 1
        in
        call _ guard _ @2.1
        goto 2 4
        block 2
        in
        goto 3
        block 3
        in
        call 1 vect _ _ @5.1
        release 0 1 @7.1
        ret @8
        block 4
        in
        call _ unchecked _ @10.1
        throw @11
        end
        fn guard trusted row
        params _
        ret none
        end
        fn vect trusted row
        params _ _
        ret new
        end
        fn unchecked trusted row
        params _
        ret none
        end
        """)]

ticket_ledger(e::TicketExample) = invokelatest(_ticket_ledger, BorrowCoreTest.CORE[], stage1_table(), e)
function _ticket_ledger(BC::Module, table, e::TicketExample)
    world = Base.get_world_counter()
    instance(sig) = C.specialize_method(C._findsup(sig, nothing, world)[1])
    keys = Any[BC.FnKey(instance(b.sig), b.consts) for b in e.bodies]
    L = BC.Ledger(world, keys[1], table)
    interp = BC.KernelInterpreter(world)
    for (b, key) in zip(e.bodies, keys)
        ir = BC.infer_ir(interp, key)
        length(ir.stmts) == length(b.tickets) || error("ledger $(e.name): the code of $(b.sig) has $(length(ir.stmts)) statements, not $(length(b.tickets)). It was written for another version of Julia:\n$ir")
        fn = BC.add_fn!(L, key, ir)
        for (idx, t) in enumerate(b.tickets)
            if t isa Symbol
                push!(fn.tickets, BC.Ticket(idx, t === F ? BC.T_FORM : t === B ? BC.T_BUILTIN : BC.T_INTRINSIC))
                continue
            end
            cases = t isa Tuple ? t : (t,)
            for (n, (what, id)) in enumerate(cases)
                if what === BODY
                    push!(fn.tickets, BC.Ticket(idx, n, BC.T_BODY, 0, keys[id]))
                else
                    s = ir.stmts[idx][:stmt]
                    sig = Tuple{Any[(x = C.argextype(a, ir); x isa Core.Const && x.val isa Type ? Type{x.val} : C.widenconst(x)) for a in s.args]...}
                    r = only(r for r in table.rows if r.id == id)
                    mi = instance(sig)
                    mi.def === r.method && mi.specTypes <: r.types || error("ledger $(e.name): row $id does not fit $sig")
                    push!(fn.tickets, BC.Ticket(idx, n, BC.T_ROW, id, BC.FnKey(mi)))
                end
            end
        end
    end
    return L
end

"""
The input of `solve!`: functions with variables, blocks and operations, without regions. `expect` is the solution that has to come out,
or the rules of the violations.
"""
struct OpExample
    name::String
    build::Function     # (BC, L) -> nothing
    expect::Any         # a `Symbol` with the name of a file of test/borrowck/certificates, or a `Vector{Symbol}` of rules
end

op_ledger(e::OpExample) = invokelatest(_op_ledger, BorrowCoreTest.CORE[], e)
function _op_ledger(BC::Module, e::OpExample)
    mi = C.specialize_method(C._findsup(Tuple{typeof(BorrowCoreTest._dummy)}, nothing, Base.get_world_counter())[1])
    L = BC.Ledger(Base.get_world_counter(), BC.FnKey(mi), BC.RowTable())
    e.build(BC, L)
    return L
end

# A function with `nvars` variables, each in a region of its own. `params` are pairs of a variable and its mode, or `0`
function add_cfn!(BC::Module, L, name::String, nvars::Int, params...; ret::Int=BC.RET_NONE, annotated::Bool=true)
    c = BC.CFn(length(L.cfns) + 1, name, :checked, L.entry; annotated)
    for v in 1:nvars
        push!(c.vars, BC.Var(v, 0, Any))
    end
    for (i, p) in enumerate(params)
        push!(c.params, p === 0 ? 0 : p[1])
        push!(c.origin, i)
        push!(c.argtypes, p === 0 ? Int : Any)
        push!(c.group, p === 0 ? 0 : i)
        push!(c.mode, p === 0 ? BC.MODE_VALUE : p[2])
    end
    c.ret = ret
    push!(L.cfns, c)
    return c
end
function add_block!(BC::Module, c, succs::Vector{Int}, term::UInt8, retv::Int, ops...; handler::Int=0)
    b = BC.Block(handler)
    append!(b.succs, succs)
    append!(b.ops, ops)
    b.term, b.retv = term, retv
    push!(c.blocks, b)
    return b
end

const OP_LEDGERS = [
    OpExample("a new buffer in each iteration", function (BC, L)
        c = add_cfn!(BC, L, "main", 1)
        add_block!(BC, c, [2], BC.TERM_GOTO, 0)
        add_block!(BC, c, [2, 3], BC.TERM_GOTO, 0, BC.Op(BC.OP_ALLOC, 1, 1, Int[]), BC.Op(BC.OP_WRITE, 2, 0, [1]), BC.Op(BC.OP_RELEASE, 3, 0, [1]))
        add_block!(BC, c, Int[], BC.TERM_RET, 0)
    end, :accept_loop_release),
    OpExample("mutual recursion", function (BC, L)
        c = add_cfn!(BC, L, "main", 1)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_ALLOC, 1, 1, Int[]), BC.Op(BC.OP_CALL, 2, 0, [1]; fn=2), BC.Op(BC.OP_READ, 3, 0, [1]))
        for (name, other) in (("even", 3), ("odd", 2))
            c = add_cfn!(BC, L, name, 1, 1 => BC.MODE_M)
            add_block!(BC, c, [2, 3], BC.TERM_GOTO, 0, BC.Op(BC.OP_WRITE, 1, 0, [1]))
            add_block!(BC, c, [3], BC.TERM_GOTO, 0, BC.Op(BC.OP_CALL, 3, 0, [1]; fn=other))
            add_block!(BC, c, Int[], BC.TERM_RET, 0)
        end
    end, :accept_recursion),
    # the regions of 1 and 2 become one, so that the release of 1 removes 2
    OpExample("used through another name after the release", function (BC, L)
        c = add_cfn!(BC, L, "main", 2)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_ALLOC, 1, 1, Int[]), BC.Op(BC.OP_COPY, 2, 2, [1]), BC.Op(BC.OP_RELEASE, 3, 0, [1]), BC.Op(BC.OP_READ, 4, 0, [2]))
    end, [:use_after_move]),
    OpExample("a write to a borrowed argument", function (BC, L)
        c = add_cfn!(BC, L, "main", 1, 1 => BC.MODE_B)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_WRITE, 1, 0, [1]))
    end, [:read_only]),
    OpExample("the release of a borrowed argument", function (BC, L)
        c = add_cfn!(BC, L, "main", 1, 1 => BC.MODE_B)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_RELEASE, 1, 0, [1]))
    end, [:not_owned]),
    OpExample("one object for two arguments", function (BC, L)
        c = add_cfn!(BC, L, "main", 1)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_ALLOC, 1, 1, Int[]), BC.Op(BC.OP_CALL, 2, 0, [1, 1]; fn=2))
        c = add_cfn!(BC, L, "copy!", 2, 1 => BC.MODE_M, 2 => BC.MODE_B)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_READ, 1, 0, [2]), BC.Op(BC.OP_WRITE, 2, 0, [1]))
    end, [:aliased_arguments]),
    OpExample("two arguments become one region", function (BC, L)
        c = add_cfn!(BC, L, "main", 2, 1 => BC.MODE_M, 2 => BC.MODE_B)
        add_block!(BC, c, Int[], BC.TERM_RET, 0, BC.Op(BC.OP_STORE, 1, 0, [1, 2]))
    end, [:signature]),
    # an exception between the release and the end of the block reaches the handler, which reads the object
    OpExample("a handler sees a released object", function (BC, L)
        c = add_cfn!(BC, L, "main", 1)
        add_block!(BC, c, [2], BC.TERM_GOTO, 0, BC.Op(BC.OP_ALLOC, 1, 1, Int[]))
        add_block!(BC, c, [4], BC.TERM_GOTO, 0, BC.Op(BC.OP_RELEASE, 2, 0, [1]); handler=3)
        add_block!(BC, c, [4], BC.TERM_GOTO, 0, BC.Op(BC.OP_READ, 3, 0, [1]))
        add_block!(BC, c, Int[], BC.TERM_RET, 0)
    end, [:use_after_move])]

"The solution that has to come out, as a ledger without bodies"
expected_solution(e::TicketExample) = parse_solution(replace(e.solution, r"^ +"m => ""))::Any
expected_solution(e::OpExample) = parse_solution(read(joinpath(@__DIR__, "..", "..", "certificates", "$(e.expect).bck"), String))::Any

"The ledger of `e` with the solution that was written by hand"
solved_ledger(e::TicketExample) = invokelatest(_solved_ledger, BorrowCoreTest.CORE[], ticket_ledger(e), expected_solution(e))
function _solved_ledger(BC::Module, L, S)
    # the callee of each call is what the ticket says
    keys, rows = Any[fn.key for fn in L.order], Int[0 for _ in L.order]
    resize!(keys, length(S.cfns)); append!(rows, zeros(Int, length(S.cfns) - length(rows)))
    for fn in L.order, b in S.cfns[fn.number].blocks, op in b.ops
        op.kind === BC.OP_CALL || continue
        t = only(t for t in fn.tickets if t.idx == op.idx && t.n == op.n)
        keys[op.fn] = t.callee
        rows[op.fn] = t.id
    end
    for (i, s) in enumerate(S.cfns)
        body = i <= length(L.order)
        argtypes = body ? Any[C.widenconst(t) for t in L.order[i].ir.argtypes] : collect(Any, keys[i].mi.specTypes.parameters)
        c = BC.CFn(i, s.name, s.status, keys[i]; row=rows[i], annotated=body && BC.own_meta(keys[i].mi.def) !== nothing, argtypes)
        append!(c.vars, s.vars); append!(c.params, s.params); append!(c.origin, s.origin); append!(c.group, s.group); append!(c.mode, s.mode)
        append!(c.blocks, s.blocks)
        c.ret = s.ret
        push!(L.cfns, c)
        body && (L.order[i].cfn = c)
    end
    return L
end

# Solutions of the solver, right ones and wrong ones, for verify.jl. Written from the rules in interface.md.

"""
`rule` is the code of the only rule that is broken, or `""`. `change(BC, L)` is applied to the ledger of `text`, for what the text cannot say.
"""
struct SolutionCase
    name::String
    rule::String
    text::String
    change::Function
end
SolutionCase(name::String, rule::String, text::String) = SolutionCase(name, rule, text, (BC, L) -> nothing)

const RULE_CODES = ["S1", "S2", "S3", "S4", "S5", "S6", "S7", "R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10"]

function solution(e::SolutionCase)
    L = parse_solution(replace(e.text, r"^ +"m => ""))
    L === nothing && error("the text of `$(e.name)` cannot be expressed")
    invokelatest(e.change, BorrowCoreTest.CORE[], L)
    return L
end

# Two arguments in two regions. The base for wrong forms
const TWO = """
    fn main checked
    region 1 mut
    region 2 borrow
    var 1 1
    var 2 2
    params 1 _ 2
    ret 1
    block 1
    in 1 2
    read 2
    write 1
    ret 1
    end
    """
# A loop with a handler. The base for wrong edges
const LOOP = """
    fn main checked
    var 1 1
    var 2 2
    params
    ret none
    block 1
    in
    alloc 1
    goto 2
    block 2 handler 4
    in 1
    write 1
    alloc 2
    read 2
    goto 2 3
    block 3
    in 1
    release 0 1
    ret
    block 4
    in 1
    read 1
    ret
    end
    """
# A body that calls `callee` with the signature that is given here
call_of(callee::String, body::String, vars::String="") = """
    fn main checked
    region 1 borrow
    region 2 mut
    region 3 move
    var 1 1
    var 2 2
    var 3 3
    $(vars)params 1 2 3 _
    ret none
    block 1
    in 1 2 3
    $(body)ret
    end
    fn callee trusted because
    $(callee)end
    """
one(mode, ret="none") = "region 1 $mode\n    var 1 1\n    params 1\n    ret $ret\n    "
two(a, b) = "region 1 $a\n    region 2 $b\n    var 1 1\n    var 2 2\n    params 1 2\n    ret none\n    "
const PAIR = "region 1 mut\n    var 1 1\n    var 2 1\n    params 1 2\n    ret 1\n    "

# `text` with replacements, each of which has to occur exactly once
function edit(text::String, changes::Pair{String,String}...)
    for (a, b) in changes
        count(a, text) == 1 || error("corpus/solutions.jl: `$a` occurs $(count(a, text)) times in:\n$text")
        text = replace(text, a => b)
    end
    return text
end

# another result for the only operation of a body, or another kind
function change_dst!(BC, L, dst, kind=nothing)
    ops = L.cfns[1].blocks[1].ops
    op = only(ops)
    ops[1] = BC.Op(kind === nothing ? op.kind : kind, op.idx, dst, op.args; n=op.n, fn=op.fn)
end

const SOLUTIONS = SolutionCase[
    SolutionCase("two arguments", "", TWO),
    SolutionCase("a loop with a handler", "", LOOP),

    # forms
    SolutionCase("no function", "S1", TWO, (BC, L) -> empty!(L.cfns)),
    SolutionCase("a wrong number", "S1", TWO, (BC, L) -> push!(L.cfns, L.cfns[1])),
    SolutionCase("the entry point is trusted", "S1", "fn main trusted because\n    params\n    ret none\n    end\n"),
    SolutionCase("an unknown status", "S1", edit(TWO, "checked" => "fine")),
    SolutionCase("a parent that is no variable", "S2", TWO, (BC, L) -> L.cfns[1].vars[1].parent = 3),
    SolutionCase("parents in a circle", "S2", LOOP, (BC, L) -> (vs = L.cfns[1].vars; vs[1].parent = 2; vs[2].parent = 1)),
    SolutionCase("a parameter that is no variable", "S3", TWO, (BC, L) -> L.cfns[1].params[2] = 3),
    SolutionCase("one variable for two parameters", "S3", TWO, (BC, L) -> (c = L.cfns[1]; c.params[2] = 1; c.group[2] = 1; c.mode[2] = BC.MODE_M)),
    SolutionCase("groups of different length", "S3", TWO, (BC, L) -> push!(L.cfns[1].group, 0)),
    SolutionCase("origins of different length", "S3", TWO, (BC, L) -> pop!(L.cfns[1].origin)),
    SolutionCase("one region, but two groups", "S3", TWO, (BC, L) -> L.cfns[1].vars[2].parent = 1),
    SolutionCase("one group, but two regions", "S3", TWO, (BC, L) -> (c = L.cfns[1]; c.group[3] = 1; c.mode[3] = BC.MODE_M)),
    SolutionCase("a group that is not the first parameter", "S3", TWO, (BC, L) -> L.cfns[1].group[1] = 3),
    SolutionCase("two modes for one region", "S3", edit(TWO, "region 2 borrow\n" => "", "var 2 2" => "var 2 1"), (BC, L) -> L.cfns[1].mode[3] = BC.MODE_B),
    SolutionCase("an unknown mode", "S3", TWO, (BC, L) -> L.cfns[1].mode[1] = 0x04),
    SolutionCase("a region without a mode", "S3", TWO, (BC, L) -> L.cfns[1].mode[1] = BC.MODE_VALUE),
    SolutionCase("a mode without a region", "S3", TWO, (BC, L) -> L.cfns[1].mode[2] = BC.MODE_B),
    SolutionCase("the result is in no group", "S4", TWO, (BC, L) -> L.cfns[1].ret = 2),
    SolutionCase("the result is no parameter", "S4", TWO, (BC, L) -> L.cfns[1].ret = 4),
    SolutionCase("a result that only a row can have", "S4", TWO, (BC, L) -> L.cfns[1].ret = 0),
    SolutionCase("no block", "S5", TWO, (BC, L) -> empty!(L.cfns[1].blocks)),
    SolutionCase("a trusted function with a block", "S5", call_of(one("borrow"), ""), (BC, L) -> push!(L.cfns[2].blocks, L.cfns[1].blocks[1])),
    SolutionCase("an edge to the first block", "S5", edit(LOOP, "goto 2 3" => "goto 1 3")),
    SolutionCase("an edge to no block", "S5", edit(LOOP, "goto 2 3" => "goto 2 5")),
    SolutionCase("a handler that is no block", "S5", edit(LOOP, "handler 4" => "handler 5")),
    SolutionCase("the first block is a handler", "S5", edit(LOOP, "handler 4" => "handler 1")),
    SolutionCase("a block without an end", "S5", edit(LOOP, "goto 2 3" => "goto")),
    SolutionCase("an unknown end", "S5", TWO, (BC, L) -> L.cfns[1].blocks[1].term = 0x03),
    SolutionCase("a return with an edge", "S5", LOOP, (BC, L) -> push!(L.cfns[1].blocks[3].succs, 2)),
    SolutionCase("a throw with a result", "S5", TWO, (BC, L) -> L.cfns[1].blocks[1].term = BC.TERM_THROW),
    SolutionCase("a result that is no variable", "S5", TWO, (BC, L) -> L.cfns[1].blocks[1].retv = 3),
    SolutionCase("a usable variable that does not exist", "S6", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].usable, 3)),
    SolutionCase("a variable is usable at the start", "S6", edit(LOOP, "in\nalloc" => "in 2\nalloc")),
    SolutionCase("a parameter is not usable at the start", "S6", edit(TWO, "in 1 2" => "in 1", "read 2\n" => "read 1\n")),
    SolutionCase("an unknown operation", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(0x09, 0, 0, [1]))),
    SolutionCase("a read with a result", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_READ, 0, 1, [1]))),
    SolutionCase("a read of nothing", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_READ, 0, 0, Int[]))),
    SolutionCase("a write of a plain value", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_WRITE, 0, 0, [0]))),
    SolutionCase("a store with one operand", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_STORE, 0, 0, [1]))),
    SolutionCase("a copy of nothing", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_COPY, 0, 1, Int[]))),
    SolutionCase("an alloc without a result", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_ALLOC, 0, 0, Int[]))),
    SolutionCase("a load of two variables", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_LOAD, 0, 1, [1, 1]))),
    SolutionCase("a release of nothing", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_RELEASE, 0, 0, Int[]))),
    SolutionCase("an operand that is no variable", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_READ, 0, 0, [3]))),
    SolutionCase("a negative operand", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_READ, 0, 0, [-1]))),
    SolutionCase("a call of no function", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_CALL, 0, 0, Int[]; fn=2))),
    SolutionCase("a read with a callee", "S7", TWO, (BC, L) -> push!(L.cfns[1].blocks[1].ops, BC.Op(BC.OP_READ, 0, 0, [1]; fn=1))),

    # use
    SolutionCase("used before it is defined", "R1", edit(LOOP, "alloc 2\nread 2" => "read 2\nalloc 2")),
    SolutionCase("used after the release", "R1", edit(LOOP, "release 0 1\n" => "release 0 1\nread 1\n")),
    SolutionCase("another name after the release", "R1", edit(LOOP, "var 2 2" => "var 2 1", "alloc 2\nread 2" => "write 1", "release 0 1\n" => "copy 2 1\nrelease 0 1\nread 2\n")),
    SolutionCase("released twice", "R1", edit(LOOP, "release 0 1\n" => "release 0 1\nrelease 0 1\n")),
    SolutionCase("defined again after the release", "", edit(LOOP, "release 0 1\n" => "release 0 1\nalloc 1\nread 1\n")),
    SolutionCase("returned after the release", "R1", edit(TWO, "region 1 mut" => "region 1 move", "write 1\n" => "release 0 1\n")),
    SolutionCase("used in a call after it was moved", "R1", call_of(one("move"), "call _ callee 3\n    call _ callee 3\n    ")),
    SolutionCase("moved in a loop", "R9", edit(LOOP, "handler 4" => "", "write 1\n" => "release 0 1\n", "release 0 1\nret" => "ret")),

    # regions
    SolutionCase("a copy into another region", "R2", edit(TWO, "read 2\n" => "copy 1 2\n")),
    SolutionCase("a load into another region", "R2", edit(LOOP, "alloc 2\n" => "load 2 1\n")),
    SolutionCase("a new object that refers to another region", "R2", edit(LOOP, "alloc 2\n" => "alloc 2 1\n")),
    SolutionCase("a store of another region", "R2", edit(TWO, "write 1\n" => "store 1 2\n")),
    SolutionCase("the second operand of a copy is in another region", "R2", edit(TWO, "read 2\n" => "copy 1 1 2\n")),

    # changes
    SolutionCase("a write to a borrowed region", "R3", edit(TWO, "write 1" => "write 2")),
    SolutionCase("a store in a borrowed region", "R3", edit(TWO, "write 1" => "store 2 2")),
    SolutionCase("a borrowed region is lent to be changed", "R3", call_of(one("mut"), "call _ callee 1\n    ")),
    SolutionCase("a write to a region that was taken", "", edit(TWO, "region 1 mut" => "region 1 move")),
    SolutionCase("a changeable region is lent to be changed", "", call_of(one("mut"), "call _ callee 2\n    call _ callee 3\n    call _ callee 2\n    ")),

    # ownership
    SolutionCase("the release of a changeable region", "R4", edit(TWO, "write 1\nret 1" => "release 0 1\nalloc 1\nret 1")),
    SolutionCase("the second operand of a release is borrowed", "R4", call_of(one("borrow"), "release 0 3 1\n    ")),
    SolutionCase("a borrowed region is given away", "R4", call_of(one("move"), "call _ callee 1\n    ")),
    SolutionCase("a changeable region is given away", "R4", call_of(one("move"), "call _ callee 2\n    ")),

    # arguments
    SolutionCase("too few arguments", "R5", call_of(two("borrow", "borrow"), "call _ callee 1\n    ")),
    SolutionCase("too many arguments", "R5", call_of(one("borrow"), "call _ callee 1 1\n    ")),
    SolutionCase("a reference for a plain parameter", "R5", call_of("params _\n    ret none\n    ", "call _ callee 1\n    ")),
    SolutionCase("a plain value for a tracked parameter", "", call_of(one("mut"), "call _ callee _\n    ")),

    # one region for each group, and the region of the result
    SolutionCase("two regions for one group", "R6", call_of(PAIR, "call _ callee 2 3\n    ")),
    SolutionCase("the result of a group in another region", "R6", call_of(one("borrow", "1"), "call 4 callee 1\n    ", "var 4 4\n    ")),
    SolutionCase("the result of a group", "", call_of(one("borrow", "1"), "call 4 callee 1\n    ", "var 4 1\n    ")),
    SolutionCase("the result of a group without arguments", "", call_of(one("borrow", "1"), "call 4 callee _\n    ", "var 4 4\n    ")),
    SolutionCase("a result that is not used", "", call_of(one("borrow", "1"), "call _ callee 1\n    ")),
    SolutionCase("a result of a function without one", "R6", call_of(one("borrow"), "call 4 callee 1\n    ", "var 4 4\n    ")),
    SolutionCase("a new result in the region that was given away", "", call_of(one("move", "new"), "call 4 callee 3\n    read 4\n    ", "var 4 3\n    ")),
    SolutionCase("the region that was given away, after the new result", "R1", call_of(one("move", "new"), "call 4 callee 3\n    read 3\n    ", "var 4 3\n    ")),

    # aliasing
    SolutionCase("one region is borrowed twice", "", call_of(two("borrow", "borrow"), "call _ callee 1 1\n    ")),
    SolutionCase("one region is changed and borrowed", "R7", call_of(two("mut", "borrow"), "call _ callee 2 2\n    ")),
    SolutionCase("one region is borrowed and changed", "R7", call_of(two("borrow", "mut"), "call _ callee 2 2\n    ")),
    SolutionCase("one region is taken and borrowed", "R7", call_of(two("move", "borrow"), "call _ callee 3 3\n    ")),
    SolutionCase("one region is changed twice", "R7", call_of(two("mut", "mut"), "call _ callee 2 2\n    ")),

    # results
    SolutionCase("returns another region", "R8", edit(TWO, "ret 1\nend" => "ret 2\nend")),
    SolutionCase("returns a borrowed region as new", "R8", edit(TWO, "ret 1\nblock" => "ret new\nblock", "ret 1\nend" => "ret 2\nend")),
    SolutionCase("returns a changeable region as new", "R8", edit(TWO, "ret 1\nblock" => "ret new\nblock")),
    SolutionCase("returns what it took as new", "", edit(TWO, "region 1 mut" => "region 1 move", "ret 1\nblock" => "ret new\nblock")),
    SolutionCase("returns a reference, but says that it does not", "R8", edit(TWO, "ret 1\nblock" => "ret none\nblock")),
    SolutionCase("returns no reference at one place", "", edit(TWO, "ret 1\nend" => "ret\nend")),

    # edges and handlers
    SolutionCase("not usable on one way", "R9", edit(LOOP, "in 1\nrelease" => "in 1 2\nrelease", "alloc 2\n" => "", "read 2\n" => "read 1\n")),
    SolutionCase("less is usable than possible", "", edit(LOOP, "in 1\nrelease 0 1\n" => "in\n")),
    SolutionCase("a handler sees a released object", "R10", edit(LOOP, "read 2\ngoto 2 3" => "release 0 1\nalloc 1\ngoto 2 3")),
    SolutionCase("a handler sees what is new in the block", "R10", edit(LOOP, "block 4\nin 1" => "block 4\nin 1 2")),
    SolutionCase("a handler sees what a call takes", "R10", edit(LOOP, "read 2\ngoto 2 3" => "call _ take 1\nalloc 1\ngoto 2 3") *
        "fn take trusted because\n    region 1 move\n    var 1 1\n    params 1\n    ret none\n    end\n"),
    SolutionCase("a handler of a block without operations", "R10", edit(LOOP, "write 1\nalloc 2\nread 2\n" => "", "block 4\nin 1" => "block 4\nin 1 2")),

    # found by mutants.jl
    SolutionCase("a group without a region", "S3", TWO, (BC, L) -> L.cfns[1].group[2] = 1),
    SolutionCase("an edge with a result", "S5", LOOP, (BC, L) -> L.cfns[1].blocks[1].retv = 1),
    SolutionCase("an unknown end that looks like an exception", "S5", LOOP, (BC, L) -> (b = L.cfns[1].blocks[3]; b.term = 0x07)),
    SolutionCase("an exception with an edge", "S5", LOOP, (BC, L) -> (b = L.cfns[1].blocks[3]; b.term = BC.TERM_THROW; push!(b.succs, 2))),
    SolutionCase("an exception with a result", "S5", LOOP, (BC, L) -> (b = L.cfns[1].blocks[3]; b.term = BC.TERM_THROW; b.retv = 1)),
    SolutionCase("a usable variable that does not exist, again", "S6", LOOP, (BC, L) -> push!(L.cfns[1].blocks[3].usable, 7)),
    SolutionCase("a call with a result that does not exist", "S7", call_of(one("borrow"), "call 1 callee 1\n"), (BC, L) -> change_dst!(BC, L, 7)),
    SolutionCase("a call with an argument that does not exist", "S7", call_of(one("borrow"), "call _ callee 1\n"), (BC, L) -> L.cfns[1].blocks[1].ops[1].args[1] = 7),
    SolutionCase("a copy to nothing", "S7", call_of(one("borrow"), "copy 1 1\n"), (BC, L) -> change_dst!(BC, L, 0)),
    SolutionCase("a load to nothing", "S7", call_of(one("borrow"), "load 1 1\n"), (BC, L) -> change_dst!(BC, L, 0)),
    SolutionCase("a read with a result, again", "S7", call_of(one("borrow"), "read 1\n"), (BC, L) -> change_dst!(BC, L, 1)),
    SolutionCase("a write with a result", "S7", call_of(one("borrow"), "write 2\n"), (BC, L) -> change_dst!(BC, L, 2)),
    SolutionCase("a store with a result", "S7", edit(TWO, "write 1\n" => "store 1 1\n"), (BC, L) -> (ops = L.cfns[1].blocks[1].ops; op = ops[2]; ops[2] = BC.Op(op.kind, op.idx, 1, op.args))),
    SolutionCase("a release with a result", "S7", call_of(one("borrow"), "release 0 3\n"), (BC, L) -> change_dst!(BC, L, 3)),
    SolutionCase("an unknown operation, again", "S7", call_of(one("borrow"), "release 0 3\n"), (BC, L) -> change_dst!(BC, L, 0, 0x0b)),
    SolutionCase("an operation that is no call calls something", "S7", call_of(one("borrow"), "read 1\n"), (BC, L) -> (ops = L.cfns[1].blocks[1].ops; op = ops[1]; ops[1] = BC.Op(op.kind, op.idx, 0, op.args; fn=2))),
    SolutionCase("others are usable after a release", "", call_of(one("borrow"), "release 0 3\nread 1\nwrite 2\n")),
    SolutionCase("a release that the handler does not notice", "", edit(LOOP, "read 2\ngoto 2 3" => "release 0 2\ngoto 2 3")),
    SolutionCase("two arguments in two regions", "", call_of(two("mut", "move"), "call _ callee 2 3\n")),
    SolutionCase("two borrowed arguments in one region", "", call_of(two("borrow", "borrow"), "call _ callee 1 1\n"))]

# What `verify_links` has to find in the hand-written ledgers after a change: `change(BC, L)` returns `false` if `L` does not have what it changes
first_op(L, kind) = (for c in L.cfns, b in c.blocks, (j, op) in enumerate(b.ops); op.kind === kind && return b, j; end; nothing)
function replace_cfn!(BC, L, i; key=L.cfns[i].key, row=L.cfns[i].row, status=L.cfns[i].status, annotated=L.cfns[i].annotated, argtypes=L.cfns[i].argtypes)
    c = L.cfns[i]
    d = L.cfns[i] = BC.CFn(i, c.name, status, c.reason, key, row, annotated, argtypes, c.vars, c.params, c.origin, c.group, c.mode, c.ret, c.blocks, c.violations, c.lints)
    i <= length(L.order) && (L.order[i].cfn = d)
    return true
end
row_with_region(L) = findfirst(c -> c.row != 0 && any(!=(0), c.params), L.cfns)
const LINK_CHANGES = Any[
    ("no bodies", "C1", (BC, L) -> (empty!(L.order); true)),
    ("a function has the key of another one", "C1", (BC, L) -> replace_cfn!(BC, L, 1; key=L.cfns[end].key)),
    ("the body has another function", "C1", (BC, L) -> (L.order[1].cfn = L.cfns[end]; true)),
    ("a trusted function without a row or a signature", "C2", (BC, L) -> replace_cfn!(BC, L, length(L.cfns); row=0)),
    ("a row that does not exist", "C2", (BC, L) -> replace_cfn!(BC, L, length(L.cfns); row=1000)),
    ("a row for another method", "C2", (BC, L) -> replace_cfn!(BC, L, length(L.cfns); row=1)),
    ("a row with another result", "C2", (BC, L) -> (c = L.cfns[end]; c.ret = c.ret == BC.RET_NEW ? BC.RET_NONE : BC.RET_NEW; true)),
    ("a row with another mode", "C2", (BC, L) -> (i = row_with_region(L); i === nothing && return false; c = L.cfns[i]; map!(m -> m === BC.MODE_VALUE ? m : BC.MODE_M, c.mode, c.mode); true)),
    ("a call is missing", "C3", (BC, L) -> ((b, j) = first_op(L, BC.OP_CALL); deleteat!(b.ops, j); true)),
    ("a call is there twice", "C3", (BC, L) -> ((b, j) = first_op(L, BC.OP_CALL); insert!(b.ops, j, b.ops[j]); true)),
    ("a call of another function", "C3", (BC, L) -> ((b, j) = first_op(L, BC.OP_CALL); op = b.ops[j]; b.ops[j] = BC.Op(op.kind, op.idx, op.dst, op.args; n=op.n, fn=length(L.cfns)); true)),
    ("a call without a statement", "C3", (BC, L) -> ((b, j) = first_op(L, BC.OP_CALL); op = b.ops[j]; b.ops[j] = BC.Op(op.kind, 0, op.dst, op.args; n=op.n, fn=op.fn); true)),
    ("an argument is missing", "C4", (BC, L) -> replace_cfn!(BC, L, 1; argtypes=L.cfns[1].argtypes[1:end-1])),
    ("the type of an argument is wrong", "C4", (BC, L) -> (ts = copy(L.cfns[1].argtypes); ts[1] = Int; replace_cfn!(BC, L, 1; argtypes=ts))),
    ("a tracked argument without a variable", "C4", (BC, L) -> (ts = copy(L.cfns[1].argtypes); ts[1] = Vector{Int}; replace_cfn!(BC, L, 1; argtypes=ts))),
    ("the signature has another mode", "C5", (BC, L) -> (c = L.cfns[1]; i = findfirst(!=(0), c.params); i === nothing && return false;
        new = c.mode[i] === BC.MODE_V ? BC.MODE_B : BC.MODE_V; map!(m -> m === BC.MODE_VALUE ? m : new, c.mode, c.mode); true)),
    ("the signature has another result", "C5", (BC, L) -> (c = L.cfns[1]; c.ret = c.ret == BC.RET_NEW ? BC.RET_NONE : BC.RET_NEW; true)),
    ("a signature that was written counts as inferred", "C5", (BC, L) -> replace_cfn!(BC, L, 1; annotated=false))]

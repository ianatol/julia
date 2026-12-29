# Loads the core of the borrow checker from the source into the running compiler, and runs it on programs. For the tests and for development, since this needs no new build.
# `Base.check_program` goes on using the core that Julia was built with.

module BorrowCoreTest

export load_core, run_check, without_shapes, Report, small_fn, parse_solution, solution_text, compare_solutions, method_at, exact_call

const C = Base.Compiler
const TREE = normpath(joinpath(@__DIR__, "..", "..", ".."))
const COREDIR = joinpath(TREE, "Compiler", "src", "ssair", "borrowck")
const COREFILES = ["../borrowck_disjoint.jl", "interface.jl", "tables.jl", "kinds.jl", "gate.jl", "lower.jl", "solve.jl", "verify.jl", "policy.jl", "stores.jl",
    "typecheck.jl", "account.jl", "records.jl", "verdict.jl"]
const CORE = Ref{Module}()

"""
    load_core(with::Pair{String,String}...) -> Module

Evaluate the core as the module `Base.Compiler.BorrowCore`. `with` replaces files, for example `"gate.jl" => "/tmp/mygate.jl"`.
It can be called again. Each time it makes a new module with new types, and `CORE[]` is the last one. Functions that use the core
must run in the latest world, so call them at top level, or with `invokelatest`.

Without an argument, `BORROWCK_CORE_WITH=gate.jl=/tmp/mygate.jl,solve.jl=...` in the environment does the same, to see whether an error in the core is found.
"""
function load_core(with::Pair{String,String}...)
    dir = COREDIR
    isempty(with) && (with = core_parts())
    if !isempty(with)
        for (f, _) in with
            f in COREFILES || throw(ArgumentError("load_core: `$f` is not a file of the core"))
        end
        dir = mkdir(joinpath(mktempdir(), "borrowck"))
        d = Dict{String,String}(with...)
        for f in vcat("BorrowCore.jl", COREFILES)
            cp(get(d, f, joinpath(COREDIR, f)), joinpath(dir, f))
        end
    end
    redirect_stderr(devnull) do # "replacing module"
        Base.include(C, joinpath(dir, "BorrowCore.jl"))
    end
    return CORE[] = invokelatest(getglobal, C, :BorrowCore)::Module
end

"""
    without_shapes(f)

Run `f` while neither the kernel nor the audit refuses code only for its shape, such as each `try` (`wrong_shape` and `account_shape`), or for a reference that is stored in a loop. For tests of the parts behind these rules, which
have to be right without them.
"""
function without_shapes(f)
    BC = CORE[]
    off = Core.eval(BC, quote
        wrong_shape(interp::KernelInterpreter, tries::Bool, ir::IRCode) = nothing
        account_shape(w::AccountWalk, src::CodeInfo, ir::IRCode) = ""
        loop_stores!(L::Ledger) = nothing
        account_stores!(w::AccountWalk) = nothing
        (which(loop_stores!, (Ledger,)), which(account_stores!, (AccountWalk,)), which(wrong_shape, (KernelInterpreter, Bool, IRCode)), which(account_shape, (AccountWalk, CodeInfo, IRCode)))
    end)
    try
        return invokelatest(f)
    finally
        foreach(Base.delete_method, off)    # this brings back those of the core
    end
end

core_parts() = (Pair{String,String}[(p = split(x, '='); String(p[1]) => String(p[2])) for x in eachsplit(get(ENV, "BORROWCK_CORE_WITH", ""), ','; keepempty=false)]...,)

################
# Run programs #
################

"""
What came out of a check. `status` is the first of these that applies:

- `:error`: an exception, see `text`
- `:refused`: the ledger has refusals. Nothing after the gate was run
- `:gate`: no refusal, and `upto=:gate`
- `:violations`: there are violations
- `:solved`: no violation, and `upto=:solve`
- `:unsolved`: `verify` found something, see `refusals`
- `:accounting`: the accounting audit found something, see `refusals`
- `:accepted`: none of that. This is the only yes
"""
struct Report
    status::Symbol
    refusals::Vector{Any}       # `(method, statement, Refusal)`
    violations::Vector{Any}     # `(name of the function, Violation)`
    ledger::Any
    text::String
end

is_yes(r::Report) = r.status === :accepted
phrases(r::Report) = unique!(Symbol[x[3].phrase for x in r.refusals])
rules(r::Report) = unique!(Symbol[x[2].rule for x in r.violations])

function Base.show(io::IO, r::Report)
    print(io, "Report: ", r.status)
    for (m, idx, x) in r.refusals
        print(io, "\n  refused: ", m isa Method ? string(m.name, " at ", basename(string(m.file)), ":", m.line, ", statement ", idx) : "program",
              ": ", x.text, x.sig === nothing ? "" : string(" [", x.sig, "]"))
    end
    for (name, v) in r.violations
        print(io, "\n  violation: ", v.rule, " in ", name, ": ", v.text)
    end
    isempty(r.text) || print(io, "\n  ", r.text)
end

# `Type{T}` in the types of a test stands for the type `T` itself. `Core.TypeEgal{T}` is what dispatch sees for it
exact(@nospecialize(t)) = Base.isTypeEq(t) && !Base.has_free_typevars(t) ? C.widenconst(C.Const(Base.type_parameter(t))) : t
exact_call(@nospecialize(tt)) = Tuple{Any[exact(t) for t in tt.parameters]...}

"""
    run_check(f, types::Type{<:Tuple}, table=RowTable(); upto=:all) -> Report
    run_check(mi::MethodInstance, table=RowTable(); upto=:all) -> Report

The whole way from a method to an answer: `check`, `lower_all!`, `solve!`, `policy!`, `verify`, `account`. With `upto=:gate` it stops after
`check`, and with `upto=:solve` before `verify`, for work on one part while another one is not written yet.
"""
function run_check(@nospecialize(f), @nospecialize(types::Type), table=nothing; upto::Symbol=:all)
    world = Base.get_world_counter()
    tt = exact_call(Base.signature_type(f, types))
    match = C._findsup(tt, nothing, world)[1]
    match === nothing && return Report(:error, [], [], nothing, "no method for $tt")
    return run_check(C.specialize_method(match), table; upto)
end
function run_check(mi::Core.MethodInstance, table=nothing; upto::Symbol=:all)
    upto in (:gate, :solve, :all) || throw(ArgumentError("run_check: upto=:$upto"))
    return invokelatest(_run_check, CORE[], mi, table, upto)::Report
end
function _run_check(BC::Module, mi::Core.MethodInstance, table, upto::Symbol)
    world = Base.get_world_counter()
    refusals, violations, ledger = Any[], Any[], nothing
    report(status::Symbol, text::String="") = Report(status, refusals, violations, ledger, text)
    try
        ledger = BC.check(world, mi, table === nothing ? BC.RowTable() : table)
        for r in ledger.refusals
            push!(refusals, (nothing, 0, r))
        end
        for fn in ledger.order, r in fn.refusals
            push!(refusals, (fn.key.mi.def, Int(r.idx), r))
        end
        isempty(refusals) == !BC.refused(ledger) || error("`refused` does not agree with the refusals")
        isempty(refusals) || return report(:refused)
        upto === :gate && return report(:gate)
        BC.lower_all!(ledger)
        BC.solve!(ledger)
        BC.policy!(ledger)
        for c in ledger.cfns, v in c.violations
            push!(violations, (c.name, v))
        end
        isempty(violations) == !BC.violated(ledger) || error("`violated` does not agree with the violations")
        isempty(violations) || return report(:violations)
        BC.loop_stores!(ledger)
        for fn in ledger.order, r in fn.refusals
            push!(refusals, (fn.key.mi.def, Int(r.idx), r))
        end
        isempty(refusals) || return report(:refused)
        upto === :solve && return report(:solved)
        for r in BC.verify(ledger)
            push!(refusals, (nothing, Int(r.idx), r))
        end
        isempty(refusals) || return report(:unsolved)
        for r in BC.account(world, mi, ledger)
            push!(refusals, (nothing, Int(r.idx), r))
        end
        isempty(refusals) || return report(:accounting)
        return report(:accepted)
    catch e
        e isa InterruptException && rethrow()
        return report(:error, sprint(showerror, e, catch_backtrace()))
    end
end

# The method of `f` at a place in the source, exactly one. For the tables of the tests
function method_at(@nospecialize(f), file::String, line::Int)
    ms = [m for m in methods(f) if basename(string(m.file)) == file && m.line == line]
    length(ms) == 1 || error("$(length(ms)) methods of `$f` at $file:$line")
    return only(ms)
end

####################
# Small pieces     #
####################

"""
    small_fn(stmts, types; argtypes=Any[], flags=nothing) -> KFn

A body with these statements and inferred types (`Any` or `Const` and so on), followed by `return nothing`. Refer to values with `SSAValue(i)`,
and to arguments with `Argument(i)`, where `argtypes[1]` is the called object. Jump targets are numbers of blocks.
The method has one type parameter.
For `authorize!(Kernel(world, table), fn, idx)`.
"""
function small_fn(stmts::Vector{Any}, types::Vector{Any}; argtypes::Vector{Any}=Any[], flags::Union{Nothing,Vector{UInt32}}=nothing)
    BC = CORE[]
    n = length(stmts) + 1
    s = C.InstructionStream(n)
    for i = 1:n
        s.stmt[i] = i < n ? stmts[i] : Core.ReturnNode(nothing)
        s.type[i] = i < n ? types[i] : Union{}
        s.info[i] = C.NoCallInfo()
        s.flag[i] = i < n && flags !== nothing ? flags[i] : UInt32(0)
    end
    cfg = C.CFG(C.BasicBlock[C.BasicBlock(C.StmtRange(1, n))], Int[])
    ir = C.IRCode(s, cfg, C.DebugInfoStream(s.line), argtypes, Expr[], C.VarState[C.VarState(DataType, 0, false)])
    mi = C.specialize_method(C._findsup(Tuple{typeof(_dummy)}, nothing, Base.get_world_counter())[1])
    return invokelatest(BC.KFn, invokelatest(BC.FnKey, mi), 1, ir)
end
_dummy() = nothing

#####################
# Solutions as text #
#####################

const SIMPLE = Dict("alloc" => :OP_ALLOC, "copy" => :OP_COPY, "load" => :OP_LOAD, "store" => :OP_STORE, "read" => :OP_READ, "write" => :OP_WRITE)
const HASDST = ("alloc", "copy", "load")
const MODES = Dict("borrow" => :MODE_B, "mut" => :MODE_M, "move" => :MODE_V)

"""
    parse_solution(text) -> Ledger or nothing

A ledger whose `cfns` are what `text` says, as `solve!` would leave them. The bodies are not real: `order` is empty, and all keys are the same.
So `verify_rules` can be used on it, and `verify` refuses it. The text is that of borrowck_format.md without the header, and `@7.1` at the end of an
operation, `ret` or `throw` for the statement and the case that it is for. `nothing` if it
has something that the core does not know yet: region 0, tokens, pointers, finalizers, tasks.
"""
parse_solution(text::String) = invokelatest(_parse_solution, CORE[], text)
function _parse_solution(BC::Module, text::String)
    key = dummy_key(BC)
    L = BC.Ledger(Base.get_world_counter(), key, BC.RowTable())
    lines = [split(l, ' ') for l in split(text, '\n') if !isempty(l) && !startswith(l, '#')]
    names = [String(l[2]) for l in lines if l[1] == "fn"]
    num(x) = x == "_" ? 0 : parse(Int, x)
    c = b = nothing
    regionmode, firstvar, group = Dict{Int,UInt8}(), Dict{Int,Int}(), Dict{Int,Int}()    # by the number of a region in the text
    region = Dict{Int,Int}()
    for l in lines
        idx = n = 0
        if startswith(l[end], '@')
            at = parse.(Int, split(pop!(l)[2:end], '.'))
            idx, n = at[1], length(at) == 2 ? at[2] : 0
        end
        k = l[1]
        if k == "borrowck" || k == "stage" || k == "entry"
            # the header of old files
        elseif k == "fn"
            c = BC.CFn(length(L.cfns) + 1, String(l[2]), Symbol(l[3]), key; reason=length(l) > 3 ? String(l[4]) : "")
            push!(L.cfns, c)
            b = nothing
            foreach(empty!, (regionmode, firstvar, group, region))
        elseif k == "region"
            haskey(MODES, l[3]) || return nothing
            regionmode[num(l[2])] = getglobal(BC, MODES[l[3]])
        elseif k == "var"
            v, r = num(l[2]), num(l[3])
            (r == 0 || length(l) > 3) && return nothing
            while length(c.vars) < v
                push!(c.vars, BC.Var(length(c.vars) + 1, 0, Any))
            end
            region[v] = r
            c.vars[v].parent = get!(firstvar, r, v)
        elseif k == "params"
            for (i, x) in enumerate(l[2:end])
                v = num(x)
                push!(c.params, v)
                push!(c.origin, i)
                push!(c.group, v == 0 ? 0 : get!(group, region[v], i))
                push!(c.mode, v == 0 ? BC.MODE_VALUE : regionmode[region[v]])
                push!(c.argtypes, v == 0 ? Int : Any)
            end
        elseif k == "ret" && b === nothing
            l[2] == "0" && return nothing
            c.ret = l[2] == "none" ? BC.RET_NONE : l[2] == "new" ? BC.RET_NEW : group[num(l[2])]
        elseif k == "block"
            b = BC.Block(length(l) == 4 ? num(l[4]) : 0)
            push!(c.blocks, b)
        elseif k == "in"
            union!(b.usable, Int[num(x) for x in l[2:end]])
        elseif k == "goto"
            append!(b.succs, num.(l[2:end]))
        elseif k == "ret"
            b.term = BC.TERM_RET
            b.retidx = idx
            length(l) == 2 && (b.retv = num(l[2]))
        elseif k == "throw"
            b.term = BC.TERM_THROW
            b.retidx = idx
        elseif k == "end"
            c = b = nothing
        elseif k == "call"
            push!(b.ops, BC.Op(BC.OP_CALL, idx, num(l[2]), Int[num(x) for x in l[4:end]]; n, fn=something(findfirst(==(l[3]), names))))
        elseif k == "release"   # the number of the hint is ignored
            push!(b.ops, BC.Op(BC.OP_RELEASE, idx, 0, Int[num(x) for x in l[3:end]]; n))
        elseif haskey(SIMPLE, k)
            d = k in HASDST
            push!(b.ops, BC.Op(getglobal(BC, SIMPLE[k]), idx, d ? num(l[2]) : 0, Int[num(x) for x in l[(d ? 3 : 2):end]]; n))
        elseif k in ("spawn", "join", "send", "recv", "pres", "ptr", "pacc", "unpres", "fin", "global")
            return nothing
        else
            error("parse_solution: unknown line: ", join(l, ' '))
        end
    end
    return L
end
dummy_key(BC::Module) = BC.FnKey(C.specialize_method(C._findsup(Tuple{typeof(_dummy)}, nothing, Base.get_world_counter())[1]))

"""
    solution_text(ledger) -> String

The text that `parse_solution` reads, to look at a ledger. Nothing in the compiler uses it.
"""
solution_text(L) = invokelatest(_solution_text, CORE[], L)
function _solution_text(BC::Module, L)
    io = IOBuffer()
    list(k, xs, idx=0, n=0) = println(io, join(Any[k; Any[x == 0 ? "_" : x for x in xs]], ' '), idx == 0 ? "" : " @$idx", n == 0 ? "" : ".$n")
    opname = Dict(getglobal(BC, v) => k for (k, v) in SIMPLE)
    modename = Dict(getglobal(BC, v) => k for (k, v) in MODES)
    for c in L.cfns
        println(io, "fn ", c.name, " ", c.status, isempty(c.reason) ? "" : string(" ", replace(c.reason, r"\s+" => "_")))
        for i in eachindex(c.params)
            c.group[i] == i && println(io, "region ", BC.region(c, c.params[i]), " ", modename[c.mode[i]])
        end
        for v in eachindex(c.vars)
            println(io, "var ", v, " ", BC.region(c, v))
        end
        list("params", c.params)
        println(io, "ret ", c.ret == BC.RET_NONE ? "none" : c.ret == BC.RET_NEW ? "new" : BC.region(c, c.params[c.ret]))
        for (i, b) in enumerate(c.blocks)
            println(io, "block ", i, b.handler == 0 ? "" : " handler $(b.handler)")
            list("in", b.usable)
            for op in b.ops
                if op.kind === BC.OP_CALL
                    list(string("call ", op.dst == 0 ? "_" : op.dst, " ", L.cfns[op.fn].name), op.args, op.idx, op.n)
                elseif op.kind === BC.OP_RELEASE
                    list("release 0", op.args, op.idx, op.n)
                else
                    list(opname[op.kind], op.dst == 0 ? op.args : [op.dst; op.args], op.idx, op.n)
                end
            end
            b.term === BC.TERM_GOTO ? list("goto", b.succs) : list(b.term === BC.TERM_RET ? "ret" : "throw", b.retv == 0 ? Int[] : [b.retv], b.retidx)
        end
        println(io, "end")
    end
    return String(take!(io))
end

"""
    compare_solutions(a::Ledger, b::Ledger) -> String

Are the `cfns` of both the same, up to the numbers of variables and the names of functions? Returns the first difference, or `""`. Functions, blocks and
operations have to be in the same order. `usable` is compared for the variables that occur, in blocks that can be reached.
"""
compare_solutions(a, b) = invokelatest(_compare_solutions, CORE[], a, b)
function _compare_solutions(BC::Module, a, b)
    length(a.cfns) == length(b.cfns) || return "$(length(a.cfns)) and $(length(b.cfns)) functions"
    for (c, d) in zip(a.cfns, b.cfns)
        what = compare_functions(BC, c, d)
        isempty(what) || return "$(c.name) and $(d.name): $what"
    end
    return ""
end
function compare_functions(BC::Module, c, d)
    to, back = Dict{Int,Int}(0 => 0), Dict{Int,Int}(0 => 0)
    same(v::Int, w::Int) = get!(to, v, w) == w && get!(back, w, v) == v
    same(v::Vector{Int}, w::Vector{Int}) = length(v) == length(w) && all(i -> same(v[i], w[i]), eachindex(v))
    (c.status === :trusted) == (d.status === :trusted) || return "status"
    same(c.params, d.params) || return "parameters"
    c.group == d.group || return "groups of parameters: $(c.group) and $(d.group)"
    c.mode == d.mode || return "modes: $(c.mode) and $(d.mode)"
    c.ret == d.ret || return "origin of the result: $(c.ret) and $(d.ret)"
    length(c.blocks) == length(d.blocks) || return "$(length(c.blocks)) and $(length(d.blocks)) blocks"
    for (i, (x, y)) in enumerate(zip(c.blocks, d.blocks))
        x.succs == y.succs && x.handler == y.handler && x.term === y.term || return "end or handler of block $i"
        length(x.ops) == length(y.ops) || return "block $i has $(length(x.ops)) and $(length(y.ops)) operations"
        for (j, (p, q)) in enumerate(zip(x.ops, y.ops))
            p.idx == 0 || q.idx == 0 || (p.idx, p.n) == (q.idx, q.n) || return "statement of operation $j of block $i: $(p.idx).$(p.n) and $(q.idx).$(q.n)"
            p.kind === q.kind && p.fn == q.fn && same(p.dst, q.dst) && same(p.args, q.args) || return "operation $j of block $i"
        end
        same(x.retv, y.retv) || return "result of block $i"
    end
    vs = sort!(filter(!=(0), collect(keys(to))))
    for v in vs, w in vs
        (BC.region(c, v) == BC.region(c, w)) == (BC.region(d, to[v]) == BC.region(d, to[w])) || return "regions of variables $v and $w"
    end
    seen, todo = Set{Int}(), isempty(c.blocks) ? Int[] : [1]
    while !isempty(todo)
        i = pop!(todo)
        i in seen && continue
        push!(seen, i)
        x, y = c.blocks[i], d.blocks[i]
        for v in vs
            (v in x.usable) == (to[v] in y.usable) || return "variable $v at the start of block $i"
        end
        append!(todo, x.succs)
        x.handler == 0 || push!(todo, x.handler)
    end
    return ""
end

end # module BorrowCoreTest

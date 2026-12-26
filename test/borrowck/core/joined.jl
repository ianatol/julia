# All parts of the core together:
#
#     julia test/borrowck/core/joined.jl [--measure]
#
# 1. How far each safe program of stage 1 gets: the gate, the solver, `verify` and the accounting audit. A measurement, not a condition: the programs that are
#    refused are listed here with their cause. What must hold is that no program is an internal error, and that the first and the second looks agree.
# 2. For each rule of the audit: an error in the gate or in the lowering, and a program that the first parts would let pass with it. The audit has to find it, with
#    this rule. Without the error the program is refused, or is a violation.
#
# With `--measure`, only the first part, with a table of all programs, and the sizes of the files.
using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")
load_core()

const STEPS = (:refused, :violations, :unsolved, :accounting, :accepted, :error)
function measure(io::IO, title::String, cases)
    count_ = Dict(s => 0 for s in STEPS)
    println(io, "\n", title)
    for c in cases
        r = run_check(load_case(c), stage1_table())
        count_[r.status] += 1
        r.status === :accepted && continue
        why = r.status === :refused ? unique(string(x[1] isa Method ? "$(x[1].name) at $(basename(string(x[1].file))):$(x[1].line): " : "", first(x[3].text, 150)) for x in r.refusals) :
            r.status === :violations ? [string(v[2].rule, ": ", v[2].text) for v in r.violations] : [first(string(r), 400)]
        println(io, "  ", rpad(c.id, 26), rpad(r.status, 12), "stage ", c.stage, "  ", first(why), length(why) > 1 ? " (and $(length(why) - 1) more)" : "")
    end
    println(io, "  ", length(cases), " programs: ", join(("$(count_[s]) $s" for s in STEPS if count_[s] > 0), ", "))
    return count_
end

small(c) = startswith(c.id, "s_")
const EXAMPLES = example_cases(joinpath(@__DIR__, ".."))
if "--measure" in ARGS
    safe(cs) = [c for c in cs if c.expect === :accepted]
    measure(stdout, "small programs of stage 1", [c for c in PROGS if small(c) && c.stage == 1])
    measure(stdout, "all small programs", filter(small, PROGS))
    measure(stdout, "all safe programs of progs.jl", safe(PROGS))
    measure(stdout, "example programs", safe(EXAMPLES))
    println("\nlines: ", join((string(f, " ", countlines(joinpath(BorrowCoreTest.COREDIR, f))) for f in ("tables.jl", "gate.jl", "kinds.jl", "lower.jl")), ", "), ", together ",
        sum(countlines(joinpath(BorrowCoreTest.COREDIR, f)) for f in ("tables.jl", "gate.jl", "kinds.jl", "lower.jl")))
    exit()
end

@testset "all parts together" begin
    for c in vcat(PROGS, EXAMPLES, HISTORY)
        c.expect === :elsewhere && continue
        r = run_check(load_case(c), stage1_table())
        @test (c.id, r.status) == (c.id, r.status in (:error, :unsolved, :accounting) ? :never : r.status)
        c.stage == 1 && c.expect === :accepted || continue
        if haskey(KNOWN_REFUSALS, c.id)
            @test (c.id, BorrowCoreTest.phrases(r)) == (c.id, [KNOWN_REFUSALS[c.id][1]])
        else
            @test (c.id, r.status) == (c.id, :accepted)
        end
    end
end

# A type that contains itself has no parts, and the checker does not look for them forever
@testset "types that contain themselves" begin
    r = run_check(load_case(Case("recursive", :accepted, 1, "f, (Base.ImmutableDict{Any,Any},)", Symbol[], "", "@borrowck f(d::Base.ImmutableDict{Any,Any}) = isdefined(d, :parent) ? 1 : 2")), stage1_table())
    @test r.status === :accepted
end

# (rule, file, the text that is changed, the new text, call, program, a change of the table)
const NEW = "macro new(T, args...) esc(Expr(:new, T, args...)) end\n"
const ERRORS = [
    ("A1", "gate.jl", "match !== nothing && match.method === m || return refusal(idx, :no_method, str(\"the compiler does", "true || return refusal(idx, :no_method, str(\"the compiler does",
        "f, (Int,)", "struct S; n::Int; end\nBase.:(!==)(a::S, b::S) = false\n@borrowck f(n::Int) = (x = S(n) !== S(2); x isa Bool ? 1 : n)", identity),
    ("A2", "tables.jl", "(2, I_FLOAT, Symbol[:add_float,", "(2, I_FLOAT, Symbol[:add_float_fast, :add_float,",
        "f, (Float64,)", "const add = Core.Intrinsics.add_float_fast\n@borrowck f(x::Float64) = add(x, x)", identity),
    ("A3", "gate.jl", "        mi.specTypes <: row.types && return authorize_row", "        return authorize_row",
        "f, (Vector{Int},)", "@borrowck f(v::Vector{Int}) = v[1]", r -> r.id == 3 ? with_field(r, :types, Tuple{typeof(getindex),Vector{Char},Int}) : r),
    ("A4", "gate.jl", "    why = closed(K, row, mi)\n", "    why = nothing\n",
        "f, (Vector{Int},)", "@borrowck f(v::Vector{Int}) = v[1]", r -> r.id == 3 ? with_field(r, :below, Method[]) : r),
    ("A5", "lower.jl", "    what = x isa GlobalRef ?", "    return 0\n    what = x isa GlobalRef ?",
        "f, (Int,)", "const G = [1]\n@borrowck f(n::Int) = G === nothing ? 1 : n", identity),
    ("A6", "gate.jl", "    !is_julia_type(t) && !is_opaque(t) && !has_pointer(t) && return Ticket[", "    !is_opaque(t) && !has_pointer(t) && return Ticket[",
        "f, (Vector{Int},)", NEW * "@borrowck f(v::Vector{Int}) = (n = length(v); s = 0; for i in @new(UnitRange{Int}, n, -n); s += v[i]; end; s)", identity),
    ("A7", "gate.jl", "fieldname(t, i) === field && return true\n        end\n        return false", "fieldname(t, i) === field && return true\n        end\n        return true",
        "f, (Vector{Int},)", "@own v=:mut f(v::Vector{Int}) = (setfield!(v, :size, (100,)); v[50])", identity),
    ("A8", "gate.jl", "    m.purity == 0 || return NOT_READABLE_PROMISE\n", "",
        "f, (Int,)", "Base.@assume_effects :foldable @borrowck g(n::Int) = n + 1\n@borrowck f(n::Int) = g(n)", identity),
    ("A9", "lower.jl", "emit!(st, OP_WRITE, 0, Int[x]) : emit!(st, OP_STORE, 0, Int[x, y])", "emit!(st, OP_WRITE, 0, Int[x]) : nothing",
        "f, (Int,)", "mutable struct B; v::Vector{Int}; end\n@borrowck f(n::Int) = (b = B([1]); v = [n]; b.v = v; drop!(v); b.v[1])", identity),
    ("A10", "lower.jl", "    h === nothing && return 0\n", "    return 0\n",
        "f, (Int,)", "@borrowck f(n::Int) = (v = [n]; w = [n]; try; drop!(v); w[n]; catch; return v[1]; end; 1)", identity),
    ("A10", "lower.jl", "stmt.dest == bb + 1 ? Int[bb+1] : Int[bb+1, stmt.dest]", "Int[bb+1]",
        "f, (Int,)", "@borrowck f(n::Int) = (v = [n]; n > 1 && drop!(v); n < 1 && return 1; v[1])", identity)]

with_field(r, field::Symbol, value) = typeof(r)((k === field ? value : getfield(r, k) for k in fieldnames(typeof(r)))...)
function with_rows(change)
    BC, t = BorrowCoreTest.CORE[], stage1_table()
    return change === identity ? t : BC.RowTable(map(change, t.rows), t.makers, t.needs)
end

"What each part says to a program: `(the status, or the report if it is not :solved, codes of verify, codes of the audit)`"
function looks(source::String, call::String, table)
    mi = load_case(Case("joined", :may, 1, call, Symbol[], "", source))
    r = run_check(mi, table; upto=:solve)
    r.status === :solved || return r, String[], String[]
    codes(rs) = sort!(unique!(String[split(split(x.text, ": ")[2], ' ')[1] for x in rs]))
    BC = BorrowCoreTest.CORE[]
    return r.status, codes(invokelatest(BC.verify, r.ledger)), codes(invokelatest(BC.account, r.ledger.world, mi, r.ledger))
end

@testset "errors that the audit finds" begin
    for (rule, file, old, new, call, source, change) in ERRORS
        r = looks(source, call, invokelatest(with_rows, change))[1]
        @test r isa Report && r.status in (:refused, :violations)
    end
    for (rule, file, old, new, call, source, change) in ERRORS
        text = read(joinpath(BorrowCoreTest.COREDIR, file), String)
        @test (rule, count(old, text)) == (rule, 1)
        path = joinpath(mktempdir(), file)
        write(path, replace(text, old => new))
        load_core(file => path)
        status, verify, audit = looks(source, call, invokelatest(with_rows, change))
        println(rpad(rule, 4), " ", rpad(file, 10), " verify: ", rpad(isempty(verify) ? "nothing" : join(verify, ' '), 10), " audit: ", join(audit, ' '))
        @test (rule, status, rule in audit) == (rule, :solved, true)
    end
    @test sort!(unique!([parse(Int, e[1][2:end]) for e in ERRORS])) == 1:10
    load_core()
end

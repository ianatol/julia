# Calls that a record says are never reached (`dead`), and the three rows of stage 1 that cannot be written without one:
#
#     julia test/borrowck/core/dead.jl
#
# The records here are made by contrib/borrowck/audit.jl and get reasons from this file. **Not an audit**.

using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    include("corpus/rows1.jl")
    include("corpus/corpus.jl")
    include("corpus/history.jl")
    include("corpus/progs.jl")
    load_core()
end
include(joinpath(BorrowCoreTest.TREE, "contrib", "borrowck", "audit.jl"))

const BC = BorrowCoreTest.CORE[]
const BA = BorrowAudit
define(code) = Base.include_string(Base, code, "bckdead.jl")
type_of(text::String) = BC.record_eval_type(Meta.parse(text))
instance(ts) = C.specialize_method(C._findsup(ts, nothing, Base.get_world_counter())[1])

"A record as the tool prints it, with reasons"
function make_record(id::Int, types::String, table=BC.RowTable(); dead=Int[], lowering=":call", modes, ret=":static")
    T = type_of(types)
    m, exs = BA.method_for(T, Any[])
    hand = Dict(:lowering => lowering, :modes => modes, :ret => ret, :claim => "\"c\"", :visible => "\"v\"", :after_throw => "\"a\"", :tests => ":t")
    text, _, _ = BA.record_text(:audit, id, T, types, m, exs, table; old=k -> get(hand, k, nothing), dead,
                                reason=(key, _, _) -> key === :dead ? ("because", "as I found out") : "because")
    return replace(text, "by = \"\", second = \"\"" => "by = \"one\", second = \"two\"")
end
function table_for(text::String)
    why = Any[]
    return BC.row_table(BC.parse_records(text), Base.get_world_counter(), why), why
end
says(text, part) = (why = table_for(text)[2]; length(why) == 1 && occursin(part, why[1].second) || (println(stderr, "expected `$part`, got: ", why); false))

"What the gate and the accounting audit say about the code of a row: nothing, or the text"
both(row, table, ts) = invokelatest() do
    K = BC.Kernel(Base.get_world_counter(), table)
    K.ledger = BC.Ledger(Base.get_world_counter(), BC.FnKey(instance(ts)), table)
    (BC.closed(K, row, instance(ts)), BC.account_row(BC.AccountWalk(Base.get_world_counter(), K.ledger), row, instance(ts)))
end
closes(x) = x[1] === nothing && x[2] == ""
refuses(x) = x[1] isa String && startswith(x[2], "A4")

# The number of the first call of `f` in the source of a method
function call_number(m::Method, f::Symbol)
    code = Base.uncompressed_ir(m).code
    calls(s) = (Meta.isexpr(s, :(=)) && (s = s.args[2]); Meta.isexpr(s, :call) && (g = s.args[1]; g isa Core.SSAValue && (g = code[g.id]); g isa GlobalRef && g.name === f))
    return findfirst(calls, code)
end

@testset "the three hard rows" begin
    REINTERPRET = "Tuple{typeof(reinterpret), Type{UInt}, Int}"
    m = which(reinterpret, (Type{UInt}, Int))
    n = call_number(m, :_reinterpret)
    hard = [(4, "Tuple{typeof(getindex), Array{T,2}, Int, Int} where T", "(:borrow, :value, :value)", "1"),
            (6, "Tuple{typeof(Base._setindex!), Array{T,2}, T, Int, Int} where T", "(:mut, :into1, :value, :value)", "1"),
            (13, "Tuple{Type{StepRange{Int,Int}}, Int, Int, Int}", "(:value, :value, :value)", ":static")]
    # Without the record of `reinterpret` there is none for the others: they reach a generated function
    for (id, types, modes, ret) in hard
        e = try; make_record(id, types; modes, ret); catch e; e; end
        @test e isa ErrorException && occursin("generated function", e.msg) && occursin("reinterpret", e.msg) && occursin("`dead`", e.msg)
    end
    # The tool says which call makes the difference
    found, all = BA.dead_candidates(m, type_of(REINTERPRET), BC.RowTable(), Int[])
    @test [x[1] for x in found] == [n] && found[1][2] < 20 && all[1] > 300
    first = make_record(22, REINTERPRET; dead=[n], lowering=":read", modes="(:value, :value)")
    t, why = table_for(first)
    @test isempty(why) && only(t.rows).dead == [n]
    texts = String[first]
    for (id, types, modes, ret) in hard
        text = make_record(id, types, t; modes, ret)
        @test occursin("\"Base.reinterpret|essentials.jl: bitcast(Out, x)\"", text)
        push!(texts, text)
    end
    table, why = table_for(join(texts, "\n"))
    @test isempty(why) && length(table.rows) == 4
    # each of them needs that of `reinterpret`
    without, why = table_for(join(texts[2:end], "\n"))
    @test isempty(why)
    signatures = Dict(4 => [Tuple{typeof(getindex),Matrix{T},Int,Int} for T in (Int, Any, String, Vector{Int})], 6 => [Tuple{typeof(Base._setindex!),Matrix{T},T,Int,Int} for T in (Int, String, Vector{Int})],
                      13 => [Tuple{Type{StepRange{Int,Int}},Int,Int,Int}], 22 => [Tuple{typeof(reinterpret),Type{UInt},Int}])
    for r in table.rows, ts in signatures[r.id]
        @test closes(both(r, table, ts))
        r.id == 22 || @test refuses(both(only(x for x in without.rows if x.id == r.id), without, ts))
    end
    # The programs of stage 1 with these records in place of the rows that were made for the tests
    old = stage1_table()
    joined = BC.RowTable(BC.Row[filter(r -> !(r.id in (4, 6, 13)), old.rows); table.rows], old.makers, old.needs)
    for c in PROGS
        c.stage == 1 && c.expect === :accepted && !haskey(KNOWN_REFUSALS, c.id) || continue
        r = run_check(load_case(c), joined)
        @test (c.id, r.status) == (c.id, :accepted)
    end
    write_ = Case("write", :accepted, 1, "f, (Matrix{Int},)", Symbol[], "", "@own a=:mut f(a::Matrix{Int}) = (Base._setindex!(a, 1, 1, 1); a[1, 1])")
    @test run_check(load_case(write_), joined).status === :accepted
    # for other types there is no row, and the code is judged as any other
    other = Case("other", :refused, 1, "f, (Float64,)", Symbol[], "", "@borrowck f(x::Float64) = reinterpret(UInt, x)")
    @test run_check(load_case(other), joined).status === :refused
end

# None of these reaches `_bckd_bad`, except `_bckd_always`, but inference does not know that. `_bckd_bad` has C code that no record mentions, so nothing with it can be accepted.
const SOURCE = """
    _bckd_bad(x) = ccall(:jl_breakpoint, Cvoid, (Any,), x)
    _bckd_same(x) = x
    function _bckd_g(x)
        x === x || return _bckd_bad(x)
        return _bckd_same(x)
    end
    function _bckd_again(x)
        x === x || return _bckd_bad(x)
        x isa Int && return _bckd_again(0x01)
        return _bckd_same(x)
    end
    function _bckd_twin(x)
        x === x || return _bckd_bad(x)
        return _bckd_same(x)
    end
    _bckd_outer(x) = _bckd_twin(x)
    function _bckd_mixed(x)
        x === x || return _bckd_bad(x)
        return _bckd_twin(x)
    end
    _bckd_always(x) = _bckd_bad(x)
    """
define(SOURCE)
# The audit has a list of the methods of Base from the time when it was loaded
fn(name) = invokelatest(getglobal, Base, name)
one(name) = only(invokelatest(methods, fn(name)))
for name in (:_bckd_bad, :_bckd_same, :_bckd_g, :_bckd_again, :_bckd_twin, :_bckd_outer, :_bckd_mixed, :_bckd_always); push!(BC.ACCOUNT_METHODS, one(name)); end
row(id, name, @nospecialize(T); kw...) = BC.mkrow(id, one(name), Tuple{typeof(fn(name)),T}, BC.L_READ, (:borrow,), :static; kw...)
table_of(rows...) = BC.RowTable(BC.Row[rows...], BC.Maker[], BC.Need[])
const SAME = one(:_bckd_same)
ask_row(r, others...; T=Int) = both(r, table_of(r, others...), Tuple{typeof(r.types.parameters[1].instance),T})

@testset "where `dead` counts" begin
    n = call_number(one(:_bckd_g), :_bckd_bad)
    @test n == call_number(one(:_bckd_twin), :_bckd_bad) == call_number(one(:_bckd_mixed), :_bckd_bad)
    good = row(1, :_bckd_g, Int; below=[SAME], dead=[n])
    @test closes(ask_row(good))
    # not without it, nor for another statement
    @test refuses(ask_row(row(1, :_bckd_g, Int; below=[SAME])))
    for k in 0:length(Base.uncompressed_ir(one(:_bckd_g)).code)+1
        k == n || @test refuses(ask_row(row(1, :_bckd_g, Int; below=[SAME], dead=[k])))
    end
    # not for other types than those of the row, even if somebody asks
    @test refuses(ask_row(good; T=String))
    # the method calls itself with other types: this is another instance, and there the call is alive
    k = call_number(one(:_bckd_again), :_bckd_bad)
    self = one(:_bckd_again)
    @test refuses(ask_row(row(2, :_bckd_again, Int; below=[SAME], dead=[k])))
    @test refuses(ask_row(row(2, :_bckd_again, Int; below=[SAME, self], dead=[k])))
    # not in a method below, even with a call at the same place
    twin = one(:_bckd_twin)
    @test refuses(ask_row(row(3, :_bckd_mixed, Int; below=[SAME, twin], dead=[n])))
    @test refuses(ask_row(row(3, :_bckd_outer, Int; below=[SAME, twin], dead=[n])))
    # if that has a row of its own, that one counts there
    own = row(4, :_bckd_twin, Int; below=[SAME], dead=[n])
    @test closes(ask_row(row(3, :_bckd_mixed, Int; below=[twin], dead=[n]), own)) && closes(ask_row(row(3, :_bckd_outer, Int; below=[twin]), own))
    @test refuses(ask_row(row(3, :_bckd_mixed, Int; below=[twin], dead=[n]), row(4, :_bckd_twin, Int8; below=[SAME], dead=[n])))
    @test refuses(ask_row(row(3, :_bckd_mixed, Int; below=[twin], dead=[n]), row(4, :_bckd_twin, Int; below=[SAME])))
    # a row with a condition has to be in `needs` of the one above
    premise = Tuple{UInt8,Int}[(BC.P_ANY_BITS, 1)]
    own2 = row(4, :_bckd_twin, Int; below=[SAME], dead=[n], premises=premise)
    @test refuses(ask_row(row(3, :_bckd_outer, Int; below=[twin]), own2)) && closes(ask_row(row(3, :_bckd_outer, Int; below=[twin], needs=[twin]), own2))
    # what every run reaches is not dead. Only the audit sees this
    r = ask_row(row(5, :_bckd_always, Int; dead=[something(call_number(one(:_bckd_always), :_bckd_bad))]))
    @test r[1] === nothing && startswith(r[2], "A4")
    # only for the types of one call
    for T in (Any, Integer, Union{Int,Int8}, Type, DataType, Tuple{Any}, Vararg{Int})
        @test_throws ArgumentError table_of(row(1, :_bckd_g, T; below=[SAME], dead=[n]))
        @test length(table_of(row(1, :_bckd_g, T; below=[SAME])).rows) == 1
    end
    W = Tuple{typeof(fn(:_bckd_g)),Vector{T}} where T
    @test_throws ArgumentError table_of(BC.mkrow(1, one(:_bckd_g), W, BC.L_READ, (:borrow,), :static; dead=[n]))
end

@testset "records with `dead`" begin
    n = call_number(one(:_bckd_g), :_bckd_bad)
    T = "Tuple{typeof(_bckd_g), Int}"
    good = make_record(1, T; dead=[n], modes="(:value,)")
    line = "\"$n: _bckd_bad(x)\" => (\"because\", \"as I found out\")"
    @test occursin(line, good) && isempty(table_for(good)[2]) && only(table_for(good)[1].rows).dead == [n]
    change(new) = replace(good, line => new)
    @test says(change("\"$(n + 1): _bckd_bad(x)\" => (\"a\", \"b\")"), "fits to nothing")
    @test says(change("\"$n: _bckd_same(x)\" => (\"a\", \"b\")"), "fits to nothing")
    @test says(change("\"_bckd_bad(x)\" => (\"a\", \"b\")"), "fits to nothing") && says(change("\"999999999999: f\" => (\"a\", \"b\")"), "fits to nothing")
    @test says(change("\"0$n: _bckd_bad(x)\" => (\"a\", \"b\")"), "fits to nothing")
    # both readers
    @test says(change("\"$n: _bckd_bad(x)\" => \"a\""), "two reasons") && says(change("\"$n: _bckd_bad(x)\" => (\"a\",)"), "two reasons")
    for r in ("(\"a\", \"\")", "(\"\", \"b\")", "(\"a\", \"TODO\")", "(\"TODO because\", \"b\")", "(\" \", \"b\")")
        @test says(change("\"$n: _bckd_bad(x)\" => $r"), "each reader")
    end
    @test says(change("\"$n: _bckd_bad(x)\" => (\"a\", \"a\")"), "same reason")
    @test says(change("\"$n: _bckd_bad(x)\" => (\"a\", \"b\"), \"$n: _bckd_bad(x)\" => (\"c\", \"d\")"), "twice")
    @test says(change("1"), "pairs of a call")
    # other types
    for types in ("Tuple{typeof(_bckd_g), Integer}", "Tuple{typeof(_bckd_g), T} where T", "Tuple{typeof(_bckd_g), Union{Int, Int8}}")
        @test says(replace(good, T => types), "only possible if `types`")
    end
    @test_throws ErrorException make_record(1, "Tuple{typeof(_bckd_g), Integer}"; dead=[n], modes="(:value,)")
    # the code has changed: neither a new line, nor a call at another place, nor another call at this place
    for (old, new) in ("|| return _bckd_bad(x)\n    return _bckd_same(x)\nend\nfunction _bckd_again" => "|| return _bckd_bad(x)\n    return _bckd_same(1)\nend\nfunction _bckd_again",
                       "function _bckd_g(x)\n" => "function _bckd_g(x)\n    Core.donotdelete(x)\n")
        @test occursin(old, SOURCE)
        define(replace(SOURCE, old => new; count=1))
        @test says(good, "fingerprint")
    end
    define(SOURCE)
    @test isempty(table_for(good)[2])

    path = tempname()
    tool(args...) = (io = IOBuffer(); r = BA.main(io, String["--file=$path", args...]); (r, String(take!(io))))
    write(path, good)
    @test tool("check")[1] == 0
    # the second reader sees the call, and no reason
    code = tool("code", "1")[2]
    @test occursin("dead:     $n: _bckd_bad(x)", code) && !occursin("because", code) && !occursin("found out", code)
    @test tool("renew", "1")[1] == 0
    @test read(path, String) == replace(good, "by = \"one\", second = \"two\"" => "by = \"\", second = \"\"")
    write(path, "")
    text = tool("new", "audit", "1", T)[2]
    @test occursin(Regex("# if this is never reached, .*: $n: _bckd_bad\\(x\\)"), text) && !occursin("dead = (", text)
    text = tool("--dead=$n", "new", "audit", "1", T)[2]
    @test occursin("\"$n: _bckd_bad(x)\" => (\"TODO\", \"TODO\")", text) && !occursin("Base._bckd_bad", text)
    for bad in (("--dead=1", "new", "audit", "1", T), ("--dead=x", "new", "audit", "1", T), ("--dead=$n", "--dead=$n", "new", "audit", "1", T), ("--dead=$n", "list"), ("--dead=$n", "new", "maker", "1", T),
                ("--dead=$n", "new", "audit", "1", "Tuple{typeof(_bckd_g), Integer}"))
        @test_throws ErrorException tool(bad...)
    end
    # another code: the reasons have to be given again, and a call that is not there any more is reported
    for (change, lost) in (("_bckd_same(x)\nend\nfunction _bckd_again" => "_bckd_same(1)\nend\nfunction _bckd_again") => false, ("function _bckd_g(x)\n" => "function _bckd_g(x)\n    Core.donotdelete(x)\n") => true)
        write(path, good)
        define(replace(SOURCE, change; count=1))
        out = tool("renew", "1")[2]
        new = read(path, String)
        @test occursin("(\"TODO (the code has changed) because\", \"TODO (the code has changed) as I found out\")", new) == !lost && occursin("dead: $n: _bckd_bad(x)", out) == lost
        @test isempty(table_for(replace(new, "by = \"\", second = \"\"" => "by = \"one\", second = \"two\""))[1].rows)
        define(SOURCE)
    end
    rm(path)
end

# The evidence that does not rest on the checker itself: oracles, conformance of rows, and fuzzers.
#
#     julia test/borrowck/core/evidence.jl [oracles] [rows] [calls] [overloads] [forms] [signatures] [programs] [behaviour] [methods] [setups]
#         [--checker=new|old] [--seed=N] [--n=N] [--quick] [--verbose] [--all-bodies] [--image=PATH] [--table=audit|rows1|PATH]
#
# With `--checker=new`, the default, nothing may be found. With `--checker=old` the checker of the running Julia is asked, and the test is that each fuzzer finds the
# bugs that this checker is known to have (`KNOWN_OLD`). This only makes sense with a Julia that has the old checker. What an oracle can see is tested by planted cases in
# `oracles`, which do not depend on any checker.

using Test
include("load.jl")
load_core()

const TESTS = filter(!startswith("--"), ARGS)
const VERBOSE = "--verbose" in ARGS
const QUICK = "--quick" in ARGS
option(key, default) = (i = findlast(startswith(key), ARGS); i === nothing ? default : ARGS[i][length(key)+1:end])
const SEED = parse(Int, option("--seed=", "1"))
CHECKER[] = Symbol(option("--checker=", "new"))
const OLD = CHECKER[] === :old
OLD || (EVIDENCE_TABLE[] = core_table())
const LOG = VERBOSE ? stdout : nothing
wants(t) = isempty(TESTS) || t in TESTS
number(default) = parse(Int, option("--n=", string(QUICK ? default ÷ 10 : default)))

function tell(findings, max=VERBOSE ? typemax(Int) : 40)
    for x in Iterators.take(findings, max)
        println("  ", first(x isa Tuple ? join(x, "  ") : string(x), 1500))
    end
    length(findings) > max && println("  and ", length(findings) - max, " more")
end
# The test of a list of findings: empty for the new checker, and with `expected` for the old one. An expected bug is a pair of a name and a function
function judge(findings, expected)
    tell(findings)
    if OLD
        for (name, is_it) in expected
            n = count(is_it, findings)
            println("  known bug ", name, ": ", n == 0 ? "NOT FOUND" : "found $n times")
            @test n > 0
        end
    else
        @test isempty(findings)
    end
end

const KNOWN_OLD = (
    calls = ["M1, `get!` changes a borrowed argument" => x -> occursin("iddict.jl", x[2]) && x[1] === :changed],
    overloads = ["getindex" => x -> x.call == "getindex" && x.kind === :unseen,
                 "Generator" => x -> x.call == "Base.Generator" && x.kind === :unseen,
                 "Filter" => x -> x.call == "Base.Iterators.Filter" && x.kind === :unseen,
                 "drop!" => x -> x.call == "drop!" && x.kind === :unseen,
                 "convert" => x -> x.call == "convert" && x.kind === :unseen,
                 "folding, by a promise of the user" => x -> x.kind === :promise && x.body === :foldable,
                 "removal, by a promise of the user" => x -> x.kind === :promise && x.body === :removable,
                 "code of the user runs during the check" => x -> x.kind === :evaluated],
    signatures = ["R4.6, a functor with keywords and an argument `self`" => x -> x.kind === :wrong_yes && x.trusted && x.shape === :keyword_functor,
                  "R4.7, an argument that is called `self`" => x -> x.kind === :wrong_no && x.shape === :function && occursin("self", x.source)],
    behaviour = ["R3.5, the check does not end" => x -> x[1] == "R3.5" && x[2] === :died,
                 "R4.10, `drop!` reads out of bounds" => x -> x[1] == "R4.10" && x[2] === :died,
                 "R4.10b, `convert` reads out of bounds" => x -> x[1] == "R4.10b" && x[2] === :died,
                 "R4.11, an error inside of the compiler" => x -> x[1] == "R4.11" && x[2] === :internal,
                 "R4.12, the same with `@inline`" => x -> x[1] == "R4.12" && x[2] === :internal,
                 "N30, an exception of the check" => x -> x[1] == "N30" && x[2] === :died],
    methods = ["R4.8, `getindex` of a tuple" => x -> x[1] == "R4.8", "R4.9, `Generator`" => x -> x[1] == "R4.9"])

@testset "evidence" begin
    wants("oracles") && include("test_oracles.jl")
    wants("rows") && @testset "rows" begin
        # the table that is tested: the audited rows, or the entries of the old checker
        cs = OLD ? old_claims() : invokelatest(claims, EVIDENCE_TABLE[])
        names = split(option("--rows=", ""), ','; keepempty=false)
        isempty(names) || filter!(c -> any(n -> startswith(c.name, n), names), cs)
        results = test_claims(cs; seed=SEED, io=LOG)
        for (c, f) in results, u in untested(c, f)
            println("  untested: ", c.name, ": ", u)
        end
        judge(row_findings(results), [])
        # and with errors in the rows. Not each of them can be seen, but the ones that cannot have to be known
        planted = OLD ? [] : [(c, what, bad) for (c, _) in results for (what, bad) in planted_claims(c)]
        n, tested = 0, Set{String}()
        for (c, what, bad) in planted
            f = in_fixed_world(test_claim, bad)
            LOG === nothing || println("  ", c.name, ": ", what, ": ", join(unique(first.(keys(f.findings))), ", "))
            isempty(f.findings) ? println("  planted error NOT found: ", c.name, ": ", what) : (n += 1; push!(tested, c.name))
        end
        if !OLD
            println("rows: $n of $(length(planted)) planted errors found, $(length(tested)) of $(length(cs)) rows have one")
            # each row has an error that would be found, or it is known that there is none
            for c in cs
                c.name in tested || println("  untested: ", c.name, ": ", get(UNTESTED_ROWS, c.name, "NOT KNOWN WHY"))
            end
            @test setdiff(Set(c.name for c in cs), tested, keys(UNTESTED_ROWS)) == Set{String}()
        end
    end
    wants("calls") && @testset "calls by themselves" begin
        items = OLD ? old_calls("get!") : Any[r.method.name in (:getindex, :setindex!, :iterate) ? getglobal(Base, r.method.name) : Base.unwrap_unionall(first(Base.uniontypes(r.types))).parameters[1] |>
            F -> Base.isType(F) ? F.parameters[1] : F.instance for r in EVIDENCE_TABLE[].rows]
        findings, asked, accepted = fuzz_calls(unique(items); seed=SEED, types=QUICK ? 1 : 4, io=LOG)
        println("calls: $asked programs, $accepted accepted")
        judge(findings, KNOWN_OLD.calls)
    end
    wants("overloads") && @testset "T6: overloads" begin
        cases = QUICK ? filter(c -> c.id in ("elt_index", "tuple", "drop", "generator_object", "filter_object", "pointer", "constant"), SEEDS) : SEEDS
        findings, stats = fuzz_overloads(cases; seed=SEED, bodies="--all-bodies" in ARGS ? sort!(collect(keys(BODIES))) : QUICK_BODIES, io=LOG)
        println("overloads: ", stats)
        judge(findings, QUICK ? KNOWN_OLD.overloads[1:7] : KNOWN_OLD.overloads)
    end
    wants("forms") && !OLD && @testset "T6: ways to call" begin
        table = EVIDENCE_TABLE[]
        @test sort!([c.id for c in ROW_CALLS]) == sort!(vcat([r.id for r in table.rows], [m.id for m in table.makers]))
        findings, accepted, stats = test_forms(table; seed=SEED, rows=[c.id for c in ROW_CALLS if !QUICK || c.id % 8 == 3], io=LOG)
        for (form, _) in FORMS
            println("  ", rpad(form, 10), " accepted for ", count(yes -> form in yes, values(accepted)), " of ", length(accepted), " rows")
        end
        println("forms: ", stats)
        judge(findings, [])
    end
    wants("signatures") && @testset "T10: signatures" begin
        findings, accepted, refused, unsupported = fuzz_signatures(number(1000); seed=SEED)
        println("signatures: $accepted accepted, $refused refused, of these $unsupported as unsupported")
        @test accepted > 0
        judge(findings, KNOWN_OLD.signatures)
    end
    wants("programs") && @testset "random programs" begin
        findings, counts = fuzz_programs(number(10000); seed=SEED)
        println("programs: ", counts)
        judge(findings, [])
        # a generator whose programs are all refused would show nothing
        @test get(counts, :accepted, 0) > 0
    end
    wants("behaviour") && @testset "T9: behaviour" begin
        cases = QUICK ? filter(c -> startswith(c.id, r"R3|R4|N30"), HISTORY) : vcat(SEEDS, HISTORY, PROGS)
        findings, results = test_behaviour(cases; timeout=30)
        println("behaviour: ", length(results), " programs, ", count(r -> get(r, :yes, false), results), " accepted")
        judge(findings, KNOWN_OLD.behaviour)
    end
    wants("methods") && @testset "O-method" begin
        findings, n = unseen_methods(QUICK ? filter(c -> startswith(c.id, "R4"), HISTORY) : vcat(SEEDS, HISTORY))
        println("O-method: $n programs ran")
        judge(findings, KNOWN_OLD.methods)
    end
    wants("setups") && @testset "T11: setups" begin
        judge(test_setups(; cases=QUICK ? HISTORY[1:20] : HISTORY, image=option("--image=", "")), [])
    end
end
CHECKER[] === :new && println("refused only by the type checker (A13): ", ONLY_A13[])

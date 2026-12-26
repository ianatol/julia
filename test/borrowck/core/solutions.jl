# The second look at the solution (verify.jl)
using Test
@isdefined(TICKET_LEDGERS) || include("corpus/ledgers.jl")
include("corpus/solutions.jl")

codes(rs) = unique!(String[split(split(r.text, ": ")[2], ' ')[1] for r in rs])
const VERIFY_IS_STUB = any(r -> endswith(r.text, "it is not written yet"), invokelatest(BorrowCoreTest.CORE[].verify_rules, solution(first(SOLUTIONS))))

@testset "solutions" begin
    BC = BorrowCoreTest.CORE[]
    @test allunique([e.name for e in SOLUTIONS])
    # each rule has a case, and cases without a violation exist
    @test issubset([RULE_CODES; ""], [e.rule for e in SOLUTIONS])
    @testset "$(e.name)" for e in SOLUTIONS
        L = solution(e)
        rs = invokelatest(BC.verify_rules, L)
        @test rs isa Vector{BC.Refusal} && all(r -> r.phrase === :solution, rs)
        VERIFY_IS_STUB && (@test_skip false; continue)
        @test codes(rs) == (isempty(e.rule) ? String[] : [e.rule])
        # there are no bodies, so this is never a yes
        @test !isempty(invokelatest(BC.verify, L))
    end
    # a refusal knows its statement, if there is one
    for (at, idx) in ((5, 5), (0, 0), (-1, 0), (typemax(Int32) + 1, 0))
        L = solution(SolutionCase("", "R3", call_of(one("borrow"), "write 1\n"), (BC, L) -> (ops = L.cfns[1].blocks[1].ops; ops[1] = BC.Op(ops[1].kind, at, 0, ops[1].args))))
        @test only(invokelatest(BC.verify_rules, L)).idx == idx
    end
    # what `verify` stumbles over is refused
    L = solution(first(SOLUTIONS))
    resize!(L.cfns, 2)
    @test codes(invokelatest(BC.verify, L)) == ["C0"]
    # solutions in text form, from the tests of the old checker, that have an equivalent
    dir = joinpath(@__DIR__, "corpus", "solutions")
    old = [f => parse_solution(read(joinpath(dir, f), String)) for f in readdir(dir)]
    filter!(x -> x[2] !== nothing, old)
    @test length(old) == 6
    @testset "$f" for (f, L) in old
        @test isempty(compare_solutions(L, parse_solution(solution_text(L))))
        VERIFY_IS_STUB && (@test_skip false; continue)
        @test isempty(invokelatest(BC.verify_rules, L)) == startswith(f, "accept_")
    end
    @testset "$(e.name)" for e in TICKET_LEDGERS
        L = solved_ledger(e)
        @test isempty(compare_solutions(L, parse_solution(solution_text(L))))
        VERIFY_IS_STUB && (@test_skip false; continue)
        @test invokelatest(BC.verify, L) == []
        @testset "$what" for (what, code, change) in LINK_CHANGES
            L = solved_ledger(e)
            invokelatest(change, BC, L) || continue     # it does not have what this changes
            @test code in codes(invokelatest(BC.verify, L))
        end
    end
end

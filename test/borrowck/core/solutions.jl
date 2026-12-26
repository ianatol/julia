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

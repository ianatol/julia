# T8: safe programs have the expected answer from their stage on, and before that they are refused as unsupported
using Test

@testset "T8: safe programs" begin
    cases = vcat(PROGS, example_cases(joinpath(@__DIR__, "..")))
    @test allunique([c.id for c in cases])
    failed = run_cases(cases, TABLE, STAGE; upto=UPTO, io=VERBOSE)
    UPTO === :all && for (c, why) in failed
        haskey(known_refusals(), c.id) && println("known refusal: ", c.id, ": ", known_refusals()[c.id][2])
    end
    @test [c.id => why for (c, why) in failed if !(UPTO === :all && haskey(known_refusals(), c.id) && (startswith(why, "not accepted: Report: refused") || startswith(why, "not accepted: Report: violations")))] == []
end

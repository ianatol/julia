# T7: no program of the earlier reviews and attacks is accepted, unless the entry says why that is right
using Test

@testset "T7: history" begin
    ids = [c.id for c in HISTORY]
    @test allunique(ids)
    base(id) = replace(id, r"[a-z]$" => "")
    wanted = vcat(["R1.$i" for i in 1:19], ["R2.$i" for i in 1:16], ["R3.$i" for i in 1:8], ["R4.$i" for i in 1:12], ["K1.1", "K1.2", "K1.3", "M1"], ["N$i" for i in 1:34])
    @test Set(base.(ids)) == Set(wanted)
    @test all(c -> c.expect in (:refused, :may, :elsewhere) && !isempty(c.why), HISTORY)
    failed = run_cases(HISTORY, TABLE, STAGE; strict=STRICT, upto=UPTO, io=VERBOSE)
    @test [c.id => why for (c, why) in failed] == []
end

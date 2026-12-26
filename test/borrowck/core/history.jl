# T7: no program of the earlier reviews and attacks is accepted, unless the entry says why that is right
using Test

@testset "T7: history" begin
    ids = [c.id for c in HISTORY]
    @test allunique(ids)
    base(id) = replace(id, r"[a-z]$" => "")
    wanted = vcat(["R1.$i" for i in 1:19], ["R2.$i" for i in 1:16], ["R3.$i" for i in 1:8], ["R4.$i" for i in 1:12], ["K1.1", "K1.2", "K1.3", "M1"], ["N$i" for i in 1:34], ["L$i" for i in 1:6])
    @test Set(base.(ids)) == Set(wanted)
    @test all(c -> c.expect in (:refused, :may, :elsewhere) && !isempty(c.why), HISTORY)
    failed = run_cases(HISTORY, TABLE, STAGE; strict=STRICT, upto=UPTO, io=VERBOSE)
    @test [c.id => why for (c, why) in failed] == []
end

# In the compiler, the code of the core runs in the world in which the image was built. Nothing may depend on what exists there: not on bindings of the user,
# nor on methods. `EARLY` is the world after the core was loaded, and all programs are loaded later. (L6)
@testset "T7: the core runs in an old world" begin
    BC = BorrowCoreTest.CORE[]
    early(mi) = Base.invoke_in_world(EARLY[], BorrowCoreTest._run_check, BC, mi, TABLE, UPTO)::Report
    for c in vcat(PROGS, HISTORY)
        c.expect === :elsewhere && continue
        mi = load_case(c)
        now, then = run_check(mi, TABLE; upto=UPTO), early(mi)
        answer(r) = (r.status, answers(r), first(r.text, 300))
        @test (c.id, answer(then)...) == (c.id, answer(now)...)
    end
end

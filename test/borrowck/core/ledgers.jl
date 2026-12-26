# The hand-written ledgers of corpus/ledgers.jl. The parts of the core that are not written yet are skipped.
using Test
@isdefined(TICKET_LEDGERS) || include("corpus/ledgers.jl")

# `f()`, or `missing` if it needs a part of the core that is a stub
function unless_stub(f)
    try
        return f()
    catch e
        e isa ErrorException && endswith(e.msg, "is not written yet") && return missing
        rethrow()
    end
end

@testset "hand-written ledgers" begin
    BC = BorrowCoreTest.CORE[]
    @testset "$(e.name)" for e in TICKET_LEDGERS
        L = ticket_ledger(e)
        @test !invokelatest(BC.refused, L)
        for fn in L.order
            @test issorted(fn.tickets; by=t -> (t.idx, t.n))
        end
        # the kernel finds the same
        K = invokelatest(BC.check, Base.get_world_counter(), L.entry.mi, stage1_table())
        if any(r -> r.phrase === :internal, K.order[1].refusals)
            @test_skip false
        else
            @test [fn.key for fn in K.order] == [fn.key for fn in L.order]
            @test all(fn -> haskey(K.fns, fn.key) && K.fns[fn.key].tickets == fn.tickets, L.order)
        end
        # the solution is the one that was written by hand
        if unless_stub(() -> (invokelatest(BC.lower_all!, L); invokelatest(BC.solve!, L); true)) === missing
            @test_skip false
        else
            @test compare_solutions(L, expected_solution(e)) == ""
            @test !invokelatest(BC.violated, L)
        end
    end
    @testset "$(e.name)" for e in OP_LEDGERS
        L = op_ledger(e)
        if unless_stub(() -> (invokelatest(BC.solve!, L); true)) === missing
            @test_skip false
        elseif e.expect isa Vector
            @test unique!(Symbol[v.rule for c in L.cfns for v in c.violations]) == e.expect
        else
            @test all(c -> isempty(c.violations), L.cfns)
            @test compare_solutions(L, expected_solution(e)) == ""
        end
    end
end

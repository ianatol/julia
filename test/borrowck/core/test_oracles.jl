# Each oracle has to be seen to find something. These cases have a known error, and next to it one without an error

@noinline first_unchecked(v::Vector{Int}, i::Int) = @inbounds v[i]

@testset "oracles" begin
    @testset "O-fresh-code" begin
        # The image was compiled without this check, so a call of it reads out of bounds. With `--check-bounds=yes` new code has to throw
        for (flag, want) in ((`--check-bounds=yes`, true), (`--check-bounds=auto`, false))
            r = only(run_jobs(:skipspace, Any[()]; flags=flag))
            println("  fresh code, $flag: skipspace_back(\"a\", 1, 500) ", r)
            @test r[:fresh_threw] == want
        end
    end
    @testset "O-access" begin
        @test_throws UncheckedAccess fresh_call(first_unchecked, [1, 2], 3; mode=:access)
        @test_throws UncheckedAccess fresh_call(first_unchecked, [1, 2], 0; mode=:access)
        @test fresh_call(first_unchecked, [1, 2], 2; mode=:access) == 2
        @test fresh_call(sort, [3, 1, 2]; mode=:access) == [1, 2, 3]
    end
    @testset "O-throw" begin
        broken = Int[]
        n = 0
        for k in 1:20
            s = C.InstructionStream(2)
            threw, _ = with_failure(k, resize!, s, 100)
            threw || (n = k - 1; break)
            what = improper(s)
            what === nothing || (push!(broken, k); println("  resize!(::InstructionStream, 100), allocation $k failed: ", what))
        end
        # it makes one list after the other larger. If the first one fails, nothing has happened yet
        @test n >= 5 && !(1 in broken) && !isempty(broken)
        # `rehash!` had this error too, and must not get it back
        for k in 1:20
            d = Dict{Int,Int}(1 => 1)
            threw, _ = with_failure(k, sizehint!, d, 100)
            @test improper(d) === nothing
            threw || break
        end
        # and an ordinary function
        @test with_failure(1, vcat, [1], [2])[1]
        @test !with_failure(100, vcat, [1], [2])[1]
        # the harness itself does not call an error of its own a failure
        @test_throws NotCompiled with_failure(1, first_unchecked, "no method")
    end
    @testset "O-value" begin
        bad = Vector{Bool}(undef, 3)
        fill!(reinterpret(UInt8, bad), 0x00)
        unsafe_store!(Ptr{UInt8}(pointer(bad)), 0x02, 2)
        d = Dict(1 => 2)
        d.count = 5
        s = trues(3)
        s.chunks[1] = ~UInt64(0)
        cases = Any[bad, Base.unchecked_oneto(-4), Any[Base.unchecked_oneto(-4)], [Base.unchecked_oneto(-4)], d, s, (1, bad), Set([1]) => d]
        for x in cases
            @test improper(x) !== nothing
        end
        good = Any[1:3, 5:4, 1:2:7, [1 2; 3 4], "abc", Dict(1 => "a"), view([1, 2, 3], 2:3), IOBuffer("abc"), Set([1]), trues(3), falses(70), SubString("abc", 2), Int[], [true, false], Dict{Int,Bool}(1 => true)]
        for x in good
            @test improper(x) === nothing
        end
    end
    @testset "O-method" begin
        source = "f(n::Int) = used(n)\n@noinline used(x) = x + 1\nunused(x) = x\n"
        r = only(run_jobs(:alone, Any[(source, "f, (Int,)", "alone", "")]; flags=`--inline=no`))
        @test any(contains("used"), r[:ran]) && !any(contains("unused"), r[:ran])
        # a checker that forgets a method
        cases = filter(c -> c.id == "functor", SEEDS)
        if OLD
            found, n = unseen_methods(cases; forget=!contains("#f\""))
            @test n == 1 && length(found) == 1
            found, _ = unseen_methods(cases)
            @test isempty(found)
        end
    end
    @testset "processes" begin
        r = run_jobs(:planted, Any[:ok, :crash, :endless, :error, :stderr, :ok]; timeout=5)
        @test r[1][:value] == 1 && r[6][:value] == 1
        @test startswith(r[2][:died], "signal")
        @test r[3][:died] == "timeout"
        @test haskey(r[4], :exception)
        @test occursin("Internal error", r[5][:stderr]) && !occursin("Internal error", r[6][:stderr])
    end
    @testset "conformance of rows" begin
        # rows with an error, each for a method of this file or of Base
        claim(f, T, modes, groups, ret; any_bits=Int[]) = Claim(string(f), f, which(f, Tuple{T.parameters[2:end]...}), T, modes, groups, ret, any_bits)
        kinds(c) = Set(first.(keys(in_fixed_world(test_claim, c).findings)))
        P = Tuple{typeof(push!),Vector{Vector{Int}},Vector{Int}}
        @test isempty(kinds(claim(push!, P, [:mut, :mut], [1, 1], 1)))
        @test :changed in kinds(claim(push!, P, [:borrow, :borrow], [1, 1], 1))
        @test :linked in kinds(claim(push!, P, [:mut, :borrow], [1, 2], 1))
        @test :not_new in kinds(claim(push!, P, [:mut, :mut], [1, 1], :new))
        U = Tuple{typeof(first_unchecked),Vector{Int},Int}
        @test :unchecked in kinds(claim(first_unchecked, U, [:borrow, :value], [1, 0], :none))
        S = Tuple{typeof(resize!),C.InstructionStream,Int}
        @test :broken_by_failure in kinds(claim(resize!, S, [:mut, :value], [1, 0], 1))
        O = Tuple{typeof(Base.unchecked_oneto),Int}
        @test :improper in kinds(claim(Base.unchecked_oneto, O, [:value], [0], :none))
    end
    @testset "model of random programs" begin
        p(modes, types, body...) = model_answer(Program(modes, types, Stmt[body...]))
        s(k, v...) = Stmt(k, Int[v...])
        all2 = [:borrow, :borrow]
        @test isempty(p(all2, [:vec, :vec], s(:read, 1)))
        @test p(all2, [:vec, :vec], s(:write, 1)) == Set([:read_only])
        @test p([:move, :borrow], [:vec, :vec], s(:drop, 1), s(:read, 1)) == Set([:use_after_move])
        @test p([:mut, :borrow], [:vec, :vec], s(:drop, 1)) == Set([:not_owned])
        @test p(all2, [:vec, :vec, :list], s(:new, 3, 1, 2)) == Set([:signature])
        @test p([:move, :borrow], [:vec, :vec], Stmt(:loop, Int[], "", [[s(:drop, 1)]])) == Set([:use_after_move])
        @test isempty(p(all2, [:vec, :vec, :vec], Stmt(:loop, Int[], "", [[s(:new, 3), s(:drop, 3)]])))
        @test p([:move, :borrow], [:vec, :vec], Stmt(:try, Int[], "", [[s(:drop, 1)], [s(:read, 1)]])) == Set([:use_after_move])
        @test p([:mut, :borrow], [:vec, :vec, :vec], s(:alias, 3, 1), s(:copy1, 1, 3)) == Set([:aliased_arguments])
    end
end

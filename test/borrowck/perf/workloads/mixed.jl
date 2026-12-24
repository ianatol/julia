const ABOUT = "a long-running service: a live index and a cache, and in turns solvers, matrices, statistics, text, small objects and paths"
const EXPECT = "gain about as large as the share of the parts that gain"
const SIZES = [:medium => ((1_000, 1), (1_000_000, 10)), :long => ((1_000, 1), (1_000_000, 300))]

# The other workloads, each in a module of its own
const PARTS = Dict{Symbol,Module}()
for part in (:bigheap, :cg, :ode, :matrices, :batches, :csv, :words, :lru, :lists, :kalman)
    m = Core.eval(@__MODULE__, Expr(:module, true, Symbol(:part_, part), Expr(:block)))
    for f in (Symbol("@borrowck"), Symbol("@own"), Symbol("@rejected"), :release!, :push_release!, :lcg, :unit)
        Core.eval(m, :(const $f = $(getglobal(@__MODULE__, f))))
    end
    Base.include(m, joinpath(@__DIR__, "$part.jl"))
    PARTS[part] = m
end

# `variant` is `run`, `released` or `inplace`. Each part takes 10 to 50 ms, and the index stays alive all the time.
for variant in (:run, :released, :inplace)
    f(part) = getglobal(PARTS[part], variant)
    query = variant === :released ? PARTS[:bigheap].query_released : PARTS[:bigheap].query
    @eval function $variant(n::Int, rounds::Int)
        index = $(PARTS[:bigheap].build)(n)
        total = 0.0
        for r in 1:rounds
            for q in 1:1_000
                total += $query(index, r * q, 2_000)
                $(PARTS[:bigheap].update!)(index, r * q)
            end
            total += sum($(f(:cg))(100, 400))
            total += sum($(f(:ode))(10_000, 400))
            total += sum($(f(:matrices))(32, 200))
            total += sum($(f(:batches))(20_000, 40))
            total += sum($(f(:csv))(2_000, 20))
            total += sum($(f(:words))(20_000, 6))
            total += sum($(f(:lru))(2_000, 50_000))
            total += sum($(f(:lists))(1_000, 1_000))
            total += sum($(f(:kalman))(15_000))
        end
        return total
    end
end

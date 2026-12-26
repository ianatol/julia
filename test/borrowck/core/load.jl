# Loads everything that the evidence tests need. Used by evidence.jl and by the processes that it starts
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/seeds.jl")
include("oracles.jl")
using .BorrowOracles
using .BorrowOracles: prepare
include("checkers.jl")
include("edges.jl")
include("overloads.jl")
include("forms.jl")
include("fuzz_signatures.jl")
include("rows.jl")
include("generate.jl")
include("jobs.jl")
include("behaviour.jl")
include("setups.jl")

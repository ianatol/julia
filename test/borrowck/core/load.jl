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
include("overloads.jl")
include("fuzz_signatures.jl")
include("rows.jl")
include("generate.jl")
include("jobs.jl")
include("behaviour.jl")
include("setups.jl")

# `BORROWCK_CORE_WITH=gate.jl=/tmp/mygate.jl,solve.jl=...` replaces files of the core, also in the processes of jobs.jl. To see whether an error in the core is found
core_parts() = Pair{String,String}[(p = split(x, '='); String(p[1]) => String(p[2])) for x in eachsplit(get(ENV, "BORROWCK_CORE_WITH", ""), ','; keepempty=false)]

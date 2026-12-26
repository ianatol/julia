# Runs the tests of the new core, with the rows of stage 1 as test data:
#
#     julia test/borrowck/core/runcore.jl [interface] [T1] [T7] [T8] [solutions] [ledgers] [--verbose] [--strict] [--stage=N] [--upto=gate|solve] [--empty]
#
# Without a name, all are run. `--empty` uses an empty table of rows. `--strict` also compares the reasons in T7. `--upto=gate` is for work on the kernel
# while the solver is not written: an accepted program only has to pass the gate. `--upto=solve` leaves out the second looks.

using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")
load_core()
const EARLY = Ref(Base.get_world_counter())

const TESTS = filter(!startswith("--"), ARGS)
const STRICT = "--strict" in ARGS
const VERBOSE = "--verbose" in ARGS ? stdout : nothing
option(key, default) = (i = findlast(startswith(key), ARGS); i === nothing ? default : ARGS[i][length(key)+1:end])
const STAGE = parse(Int, option("--stage=", "1"))
const UPTO = Symbol(option("--upto=", "all"))
const TABLE = "--empty" in ARGS ? nothing : stage1_table()
wants(t) = isempty(TESTS) || t in TESTS

@testset "core" begin
    wants("interface") && include("interface.jl")
    wants("solutions") && include("solutions.jl")
    wants("ledgers") && include("ledgers.jl")
    wants("T1") && include("default_no.jl")
    wants("T7") && include("history.jl")
    wants("T8") && include("safe.jl")
end

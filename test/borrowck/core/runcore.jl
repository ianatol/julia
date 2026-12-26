# Runs the tests of the new core:
#
#     julia test/borrowck/core/runcore.jl [interface] [T1] [T7] [T8] [solutions] [ledgers] [--verbose] [--strict] [--stage=N] [--upto=gate|solve] [--empty] [--table=audit|rows1|PATH]
#
# Without a name, all are run. T7 and T8 use the audited records, or with `--table=rows1` the test data of corpus/rows1.jl. `--empty` uses an empty table of rows. `--strict` also compares the reasons in T7. `--upto=gate` is for work on the kernel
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
const TABLE = "--empty" in ARGS ? nothing : core_table()
wants(t) = isempty(TESTS) || t in TESTS

@testset "core" begin
    wants("interface") && include("interface.jl")
    wants("solutions") && include("solutions.jl")
    wants("ledgers") && include("ledgers.jl")
    wants("T1") && include("default_no.jl")
    # before T7, whose programs add methods to functions of Base: R4.8 has a `getindex` for a tuple with a type of its own, and with it the code of rows
    # for all types can reach more, which is refused for `s_matrix` (as it should be)
    wants("T8") && include("safe.jl")
    wants("T7") && include("history.jl")
end

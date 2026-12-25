# The 27 example programs of test/borrowck and test/borrowck/programs, with the first stage that is expected to give the answer that is
# in the header of the file. (The plan wants a line `# stage: N` in these files. They belong to the tests of the present checker, so
# the numbers are here until the switch.)
#
# Stage 1 and 2 were measured by following calls. The others follow from what they use: a sort or `reshape` is 3, tasks and locks are 4,
# printing, pointers, `Owned` and finalizers are 5.

const EXAMPLE_STAGES = [
    "01_smooth" => 2, "02_pointer_across_push" => 5, "03_pointer_outlives_preserve" => 5, "04_task_race" => 4,
    "05_spawn_sum" => 4, "06_aliased_arguments" => 5, "07_borrowing_result" => 3, "08_result_not_fresh" => 4, "09_moved_when_it_threw" => 4,
    "10_locked" => 4, "11_global_state" => 2, "12_finalizer" => 5, "13_finalizer_reads_child" => 5, "14_quicksort" => 1,
    "15_unchecked_index" => 1,
    "arena" => 5, "bank" => 4, "cache" => 4, "calculator" => 5, "graph" => 5, "hashtable" => 5, "matmul" => 3,
    "parallel_sum" => 4, "pipeline" => 4, "resources" => 5, "sorting" => 5, "tree" => 2]

"The example programs as `Case`s. `dir` is test/borrowck"
function example_cases(dir::String)
    cases = Case[]
    for (name, stage) in EXAMPLE_STAGES
        path = joinpath(dir, string(name, ".jl"))
        path = isfile(path) ? path : joinpath(dir, "programs", string(name, ".jl"))
        text = read(path, String)
        k = findfirst("\n#= mutant ", text)
        source = k === nothing ? text : text[1:first(k)]
        header(key) = (m = match(Regex("^# $key: (.*)\$", "m"), source); m === nothing ? nothing : String(strip(m[1])))
        entry = Meta.parse(header("entry"))::Expr
        types = join([string("typeof(", a, "),") for a in entry.args[2:end]])
        rejected = header("verdict") == "rejected"
        push!(cases, Case(name, rejected ? :rejected : :accepted, stage, string(entry.args[1], ", (", types, ")"),
                          rejected ? [Symbol(header("rule"))] : Symbol[], "", source))
    end
    # no program was forgotten
    files = [f for f in vcat(readdir(dir), readdir(joinpath(dir, "programs"))) if endswith(f, ".jl") && isfile(joinpath(dir, f)) ? match(r"^\d\d_", f) !== nothing :
             endswith(f, ".jl") && !(f in ("common.jl", "bench.jl", "demo.jl"))]
    Set(files) == Set(string(first(x), ".jl") for x in EXAMPLE_STAGES) || error("EXAMPLE_STAGES is not complete")
    return cases
end

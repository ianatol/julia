# `Base.check_program` for all programs of the corpus: it says yes exactly if both checkers do, its report has the reason for each no, and nothing in it fails. This needs a Julia
# that was built with the files of the core as they are now, since `check_program` uses the core of the system image.
#
#     julia test/borrowck/core/whole.jl [k/n]      only the k-th of n parts

using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")
load_core()
const ROWS = core_table()
const PART, PARTS = isempty(ARGS) ? (1, 1) : (parse.(Int, split(ARGS[1], '/'))...,)

function look(c::Case)
    mod = Module(Symbol("Case_", replace(c.id, r"\W" => "_")))
    Core.eval(mod, IMPORTS)
    Base.include_string(mod, c.source, string("case ", c.id))
    f, types = Core.eval(mod, Meta.parse(string("(", c.call, ")")))
    r = invokelatest(check_program, f, Tuple{types...})
    first_yes = invokelatest(Base._check_ownership, f, Tuple{types...}).status === :no_violations
    second = invokelatest(run_check, f, Tuple{types...}, ROWS)
    text = invokelatest(sprint, show, MIME("text/plain"), r)
    bad = String[]
    yes = r.status === :no_violations
    yes == (first_yes && BorrowCoreTest.is_yes(second)) || push!(bad, "says $(r.status), and the checkers alone $first_yes and $(second.status)")
    c.expect in (:refused, :rejected) && yes && push!(bad, "accepted")
    # What fails in the checker itself is a refusal, but should not be there. (N30 has source that no program without `@eval` has, and inference throws an error for it)
    c.id != "N30" && any(d -> d.kind === :internal, r.diagnostics) && push!(bad, "failed: $text")
    errors = filter(d -> d.level === :error, r.diagnostics)
    yes == isempty(errors) == isempty(r.violations) || push!(bad, "the errors do not fit the answer")
    for d in errors
        occursin(string("error[", d.code, "]: "), text) || length(errors) > 20 || push!(bad, "`$(d.code)` is not shown")
        Base._borrowck_explanation(d.code) === nothing && push!(bad, "`$(d.code)` has no explanation")
        isempty(d.message) && push!(bad, "an error without a text")
    end
    return yes, bad
end

let yes = 0, all = 0
    @testset "check_program" begin
        for c in vcat(HISTORY, PROGS, example_cases(joinpath(@__DIR__, "..")))[PART:PARTS:end]
            isempty(c.source) && continue
            y, bad = try
                look(c)
            catch e
                false, String[string("exception: ", first(sprint(showerror, e, catch_backtrace()), 1500))]
            end
            all += 1
            yes += y
            @test isempty(bad)
            isempty(bad) || println(stderr, c.id, ": ", join(bad, "\n  "))
        end
    end
    println("$yes of $all programs accepted")
end

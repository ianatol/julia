# This file is a part of Julia. License is MIT: https://julialang.org/license

# Shows what the mutants do without the borrow checker:
#
#     julia -t4 test/borrowck/programs/demo.jl [PROGRAM]
#
# Each one runs in a process of its own, with macros that define the same methods without a signature. This is not part of the
# tests, since it has undefined behavior on purpose.

include("common.jl")

function strip_signatures(source::String)
    # in place of `using`
    return """
        macro own(args...); esc(args[end]); end
        macro borrowck(ex); esc(ex); end
        """ * source
end

if length(ARGS) == 4 && ARGS[1] == "--run"
    p = read_program(joinpath(@__DIR__, ARGS[2] * ".jl"))
    m = p.mutants[parse(Int, ARGS[3])]
    mod = Module()
    Core.eval(mod, :(using Base: move, drop!, borrow, borrow_mut))
    Base.include_string(mod, strip_signatures(ARGS[4] == "mutant" ? m.source : p.source), p.path)
    exit(Core.eval(mod, Meta.parse(m.demo)) === true ? 42 : 0)
end

function run_demo(p::Program, i::Int, which::String)
    out = IOBuffer()
    cmd = `$(Base.julia_cmd()[1]) -t4 --startup-file=no $(@__FILE__) --run $(p.name) $i $which`
    proc = run(pipeline(ignorestatus(addenv(cmd, "MALLOC_PERTURB_" => "165")); stdout=out, stderr=out))
    return proc, filter(!isempty, strip.(split(String(take!(out)), '\n')))
end

for p in read_programs()
    isempty(ARGS) || p.name in ARGS || continue
    for (i, m) in enumerate(p.mutants)
        print(rpad("$(p.name).$(m.name)", 42), rpad(string(m.rule), 19))
        if m.demo === nothing
            println("not shown")
            continue
        end
        # A demonstration is worth nothing if it says the same about the program without the mutation
        control, _ = run_demo(p, i, "original")
        if control.exitcode != 0 || control.termsignal != 0
            println("INVALID: the correct program behaves in the same way")
            continue
        end
        proc, text = run_demo(p, i, "mutant")
        println(proc.exitcode == 42 ? "wrong result" : proc.exitcode == 0 && proc.termsignal == 0 ? "nothing happened" :
                proc.termsignal != 0 || occursin("signal", join(text)) ? "crash: $(text[1])" : "error: $(text[1])")
    end
end

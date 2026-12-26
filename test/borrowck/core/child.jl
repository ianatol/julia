# A process of run_jobs, see jobs.jl
include("load.jl")
load_core(core_parts()...)
invokelatest(child_main, ARGS[1], parse(Int, ARGS[2]))

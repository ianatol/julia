# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the hints to the collector do for the programs in this directory:
#
#     julia -t4 test/borrowck/programs/bench.jl [PROGRAM]
#
# Each measurement is made in a process of its own, with hints and without them.

include("common.jl")
const CC = Base.Compiler

if length(ARGS) == 4 && ARGS[1] == "--run"
    p = read_program(joinpath(@__DIR__, ARGS[2] * ".jl"))
    CC.BCK_HINTS[] = ARGS[3] == "on"
    mod = load_program(p.source, p.path)
    f = entry_function(mod, p.entry)
    small, large = p.entry.args[2:end], p.bench.args[2:end]
    fill!(CC.BCK_STATS, 0)
    Base.invokelatest(f, small...)
    Base.invokelatest(f, small...)
    GC.gc()
    count = ARGS[4] == "count"
    count && GC.enable(false) # then only hints free anything
    a = Base.gc_num()
    t = @elapsed Base.invokelatest(f, large...)
    d = Base.GC_Diff(Base.gc_num(), a)
    freed = Base.gc_num().freed - a.freed
    calls = Base.gc_num().freecall - a.freecall
    println(join((t, d.pause, d.total_time / 1e9, Sys.maxrss() / 2^20, d.malloc, calls, freed / 1e6, d.allocd / 1e6, CC.BCK_STATS...), ' '))
    exit()
end

function measure(p, hints, mode)
    cmd = `$(Base.julia_cmd()[1]) -t4 --startup-file=no $(@__FILE__) --run $(p.name) $hints $mode`
    return parse.(Float64, split(readchomp(pipeline(cmd; stderr=devnull))))
end
median(x) = sort(x)[(end+1)÷2]

# Places in annotated methods where a buffer or an object with a finalizer is created
function candidates(p)
    mod = load_program(p.source, p.path)
    f = entry_function(mod, p.entry)
    match, _ = CC._findsup(Base.signature_type(f, Tuple{entry_types(p.entry)...}), nothing, Base.get_world_counter())
    prog, _ = CC.borrowck_program(Base.specialize_method(match), Base.get_world_counter())
    buffers = finalizers = hintedb = hintedf = 0
    for fn in prog.fns
        fn.annotated && fn.status === :checked && fn.ir !== nothing || continue
        b, o = Set{Int}(), Set{Int}()
        for block in fn.blocks, op in block.ops
            v = op.kind === CC.OP_FIN ? op.args[1] : op.dst
            v > 0 && 0 < fn.ssa[v] <= length(fn.vars) && fn.vars[fn.ssa[v]] == v || continue
            if op.kind === CC.OP_FIN || op.kind === CC.OP_CALL && op.fn.fins && op.fn.ret == CC.RET_NEW
                push!(o, v)
            elseif op.kind === CC.OP_ALLOC || op.kind === CC.OP_CALL && op.fn.ret == CC.RET_NEW
                CC.bck_has_buffer(fn.ir.stmts[fn.ssa[v]][:type]) && push!(b, v)
            end
        end
        buffers += length(b); finalizers += length(o)
        hintedb += length(Set(h.var for h in fn.hints if !h.fin && h.var in b))
        hintedf += length(Set(h.var for h in fn.hints if h.fin && h.var in o))
    end
    return (; buffers, hintedb, finalizers, hintedf)
end

println("Hints: places that got one / places that create a buffer of plain data, or an object with a finalizer.")
println("Early: buffers and MB that were released before a collection, of all buffers from `malloc`. Pairs are with / without hints.")
println(rpad("program", 14), rpad("buffers", 9), rpad("final.", 8), rpad("early", 18), rpad("MB early", 10), rpad("time (s)", 16), rpad("collections", 13),
        rpad("GC time (s)", 16), rpad("peak RSS (MB)", 15), "direct finalizers, removed hints")
for p in read_programs()
    isempty(ARGS) || p.name in ARGS || continue
    c = candidates(p)
    n = measure(p, "on", "count")
    on, off = Vector{Float64}[], Vector{Float64}[]
    for _ in 1:3
        push!(on, measure(p, "on", "time"))
        push!(off, measure(p, "off", "time"))
    end
    pair(i, digits) = string(round(median([x[i] for x in on]); digits), " / ", round(median([x[i] for x in off]); digits))
    whole(i) = string(Int(median([x[i] for x in on])), " / ", Int(median([x[i] for x in off])))
    println(rpad(p.name, 14), rpad("$(c.hintedb)/$(c.buffers)", 9), rpad("$(c.hintedf)/$(c.finalizers)", 8), rpad("$(Int(n[6])) of $(Int(n[5]))", 18),
            rpad(round(n[7]; digits=1), 10), rpad(pair(1, 2), 16), rpad(whole(2), 13), rpad(pair(3, 3), 16),
            rpad(string(round(Int, median([x[4] for x in on])), " / ", round(Int, median([x[4] for x in off]))), 15),
            "$(Int(n[10])) of $(Int(n[9])), $(Int(n[12]))")
end

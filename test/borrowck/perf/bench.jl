# This file is a part of Julia. License is MIT: https://julialang.org/license

# Compares versions of Julia, hints on and off, and variants written by hand, on the workloads in `workloads/`:
#
#     julia bench.jl [OPTION...] [WORKLOAD[:SIZE]...]
#
#   --config=NAME=JULIA[,hints=off][,variant=released][,gc=off][,VAR=VALUE...]
#                   what to measure. Can be repeated, the first one is the base of the ratios. `VAR=VALUE` is an
#                   environment variable. The default is this julia with hints off, with hints on, `released` and `inplace`
#   --rounds=N      processes per configuration (default 3). Each round runs all configurations, in an order that alternates
#   --scale=K       divide the last size argument, which is the number of repetitions for most workloads
#   --threads=N     for all workloads. The default is 4 for `threads` and 1 for all others
#   --lock=FILE     hold an exclusive lock on this file during each round of a workload, for machines that are shared
#   --csv=FILE      also write each measurement
#   --jit           compile in the process that is measured, and not as a package before that
#   --classes       instead of timing, show what the first configuration allocates, by kind, with sizes reduced
#   --hints         instead of timing, show how many buffers the hints of the first configuration release, with GC disabled
#   --all           also those sizes that are not the default
#
# A size is a name from `SIZES`, or the arguments themselves, like `ode:3000x50000`.
# Example: julia bench.jl --config=stock=/path/to/julia --config=on=usr/bin/julia ode cg:long

include("common.jl")

const FIELDS = (:time, :gctime, :pauses, :full, :allocd, :mark, :sweep, :maxpause, :rss, :faults, :cpu, :malloc, :pool, :big, :freecall, :safepoint, :result)

function scaled(args, k)
    k == 1 && return args
    last(args) <= 40 && return args # a depth
    return (args[1:end-1]..., max(1, last(args) ÷ k))
end

# minor page faults and CPU time of this process
function procstat()
    f = split(split(read("/proc/self/stat", String), ") ")[end])
    return parse(Int, f[8]), (parse(Int, f[12]) + parse(Int, f[13])) / 100
end

# The workload is precompiled as a package, as annotated code would be used. Otherwise the checker runs in the process that is
# measured, and what it leaves behind there (about 60 MB of sparsely used pages) makes every later collection slower.
package_name(name) = "Perf_" * name
function make_package(dir, name)
    path = mkpath(joinpath(dir, package_name(name), "src"))
    write(joinpath(path, package_name(name) * ".jl"), """
        module $(package_name(name))
        get(ENV, "PERF_HINTS", "on") == "off" && isdefined(Base.Compiler, :BCK_HINTS) && (Base.Compiler.BCK_HINTS[] = false)
        include($(repr(joinpath(@__DIR__, "common.jl"))))
        include($(repr(joinpath(WORKLOAD_DIR, name * ".jl"))))
        for f in (run, released, inplace)
            precompile(f, Tuple(map(typeof, SIZES[1].second[2])))
        end
        end
        """)
end
function find_workload(name)
    haskey(ENV, "PERF_PACKAGES") || return load_workload(name)
    pushfirst!(LOAD_PATH, ENV["PERF_PACKAGES"])
    return Base.require(Main, Symbol(package_name(name)))
end

function setup(name, size, variant, scale)
    m = find_workload(name)
    f = Base.invokelatest(getglobal, m, Symbol(variant))
    sizes = Base.invokelatest(getglobal, m, :SIZES)
    warm, args = if isdigit(first(size)) # the arguments themselves, like `ode:3000x50000`
        sizes[1].second[1], Tuple(parse.(Int, split(size, 'x')))
    else
        Dict(sizes)[Symbol(size)]
    end
    return f, warm, scaled(args, scale)
end

function worker(name, size, variant, hints, gc, scale)
    STOCK || (Base.Compiler.BCK_HINTS[] = hints == "on")
    f, warm, args = setup(name, size, variant, parse(Int, scale))
    Base.invokelatest(f, warm...)
    Base.invokelatest(f, warm...)
    GC.gc(); GC.gc()
    gc == "off" && GC.enable(false)
    rss = Sys.maxrss()
    faults, cpu = Sys.islinux() ? procstat() : (0, 0.0)
    a = Base.gc_num()
    t0 = time_ns()
    r = Base.invokelatest(f, args...)
    t = (time_ns() - t0) / 1e9
    b = Base.gc_num()
    faults1, cpu1 = Sys.islinux() ? procstat() : (0, 0.0)
    d = Base.GC_Diff(b, a)
    println("RESULT ", join((t, d.total_time / 1e9, d.pause, d.full_sweep, d.allocd / 1e6, (b.total_mark_time - a.total_mark_time) / 1e9,
                  (b.total_sweep_time - a.total_sweep_time) / 1e9, b.max_pause / 1e9, (Sys.maxrss() - rss) / 2^20, faults1 - faults, cpu1 - cpu,
                  d.malloc, d.poolalloc, d.bigalloc, b.freecall - a.freecall, (b.total_time_to_safepoint - a.total_time_to_safepoint) / 1e9, sum(r)), ' '))
end

holds_refs(@nospecialize E) = !(isbitstype(E) || Base.isbitsunion(E))

# What is allocated: called in a process of its own
function classes(name, size, scale)
    f, warm, args = setup(name, size, "run", parse(Int, scale))
    Base.invokelatest(f, warm...)
    a = Base.gc_num()
    Base.invokelatest(f, args...)
    d = Base.GC_Diff(Base.gc_num(), a)
    n = d.poolalloc + d.bigalloc + d.malloc
    rate = n <= 1_000_000 ? 1.0 : 2e5 / n
    Core.eval(Main, :(using Profile))
    Base.invokelatest() do
        A = Main.Profile.Allocs
        A.clear()
        A.start(; sample_rate = rate)
        f(args...)
        A.stop()
        kinds = Dict{String,Vector{Float64}}()
        grow = (:_growend!, :_growend_internal!, :_growbeg!, :_growbeg_internal!, :rehash!, :ensureroom, :ensureroom_slowpath, :_resize!, :array_new_memory, :_growat!, :sizehint!)
        allocs = A.fetch().allocs
        for (i, x) in enumerate(allocs)
            T = x.type
            grown = any(fr -> fr.func in grow, x.stacktrace)
            kind = if T === A.BufferType
                # a block from `malloc`, whose Memory is the next to be allocated
                H = rate == 1 && i < length(allocs) ? allocs[i+1].type : nothing
                ref = H isa DataType && H <: Memory && holds_refs(H.parameters[2])
                (ref ? "LARGE ref buffer" : "LARGE buffer") * (grown ? ", growth" : "")
            elseif T isa DataType && T <: Memory
                (holds_refs(T.parameters[2]) ? "small ref buffer" : "small buffer") * (grown ? ", growth" : "")
            elseif T === String
                "string"
            elseif T isa DataType && T <: Array
                "array header"
            else
                "object"
            end
            c = get!(() -> [0.0, 0.0], kinds, kind)
            c[1] += 1 / rate; c[2] += x.size / rate
        end
        total = sum(last, values(kinds); init=0.0)
        println(rpad(name * ":" * size, 20), "pool ", d.poolalloc, ", big ", d.bigalloc, ", malloc ", d.malloc, ", ", round(d.allocd / 1e6; digits=1), " MB; args ", args)
        for (k, c) in sort!(collect(kinds); by = x -> -x[2][2])
            println("    ", rpad(k, 28), lpad(round(Int, c[1]), 10), lpad(round(c[2] / 1e6; digits=2), 10), " MB", lpad(round(100 * c[2] / max(total, 1); digits=1), 7), " %", lpad(round(Int, c[2] / c[1]), 9), " B each")
        end
    end
end

const JIT = Ref(false)
const TEMP = Ref("")

struct Config
    name::String
    julia::String
    opts::Dict{String,String}
end
function Config(s::String)
    name, rest = split(s, '='; limit=2)
    parts = split(rest, ',')
    return Config(name, parts[1], Dict{String,String}(Tuple(split(p, '='; limit=2)) for p in parts[2:end]))
end

function command(c::Config, mode, args...; threads)
    env = Pair{String,Any}[k => v for (k, v) in c.opts if !(k in ("hints", "variant", "gc"))]
    if !JIT[] && mode == "--worker"
        # one cache of compiled packages for each way to compile them
        plain = haskey(c.opts, "PERF_PLAIN")
        depot = joinpath(TEMP[], string("depot-", hash((c.julia, get(c.opts, "hints", "on"), plain)), "-", args[1]))
        push!(env, "PERF_HINTS" => get(c.opts, "hints", "on"), "PERF_PACKAGES" => TEMP[], "JULIA_DEPOT_PATH" => depot)
        isdir(joinpath(TEMP[], package_name(args[1]))) || make_package(TEMP[], args[1])
        if !isdir(depot)
            mkpath(depot)
            code = "pushfirst!(LOAD_PATH, $(repr(TEMP[]))); using $(package_name(args[1]))"
            err = IOBuffer()
            success(pipeline(addenv(`$(c.julia) --startup-file=no -e $code`, env...); stdout=devnull, stderr=err)) ||
                error("cannot precompile ", args[1], " for ", c.name, ":\n", first(String(take!(err)), 2000))
        end
    end
    return addenv(`$(c.julia) -t$threads --startup-file=no $(abspath(PROGRAM_FILE)) $mode $args`, env...)
end
function measure(c::Config, name, size, scale, threads)
    out, err = IOBuffer(), IOBuffer()
    cmd = command(c, "--worker", name, size, get(c.opts, "variant", "run"), get(c.opts, "hints", "on"), get(c.opts, "gc", "on"), scale; threads)
    ok = success(pipeline(cmd; stdout=out, stderr=err)) # `run` would show the whole environment
    ok || error(c.name, " failed for ", name, ":\n", first(String(take!(err)), 2000))
    out = String(strip(String(take!(out))))
    line = split(out, '\n')[end]
    startswith(line, "RESULT ") || error("no result from ", c.name, ": ", out)
    return NamedTuple{FIELDS}(Tuple(parse.(Float64, split(line)[2:end])))
end

function locked(f, file)
    isempty(file) && return f()
    io = open(file, "a")
    try
        ccall(:flock, Cint, (Cint, Cint), fd(io), 2) == 0 || error("flock failed")
        return f()
    finally
        close(io)
    end
end

median(x) = (s = sort(x); n = length(s); (s[(n+1)÷2] + s[n÷2+1]) / 2)
spread(x) = string(round(minimum(x); digits=2), "-", round(maximum(x); digits=2))

function cases(names, all)
    out = Tuple{String,String}[]
    for name in (isempty(names) ? workload_names() : names)
        if ':' in name
            push!(out, Tuple(String.(split(name, ':'))))
            continue
        end
        sizes = Base.invokelatest(getglobal, load_workload(name), :SIZES)
        for (k, s) in enumerate(sizes)
            (k == 1 || all) && push!(out, (name, String(s.first)))
        end
    end
    return out
end

function main(argv)
    rounds, scale, threads, lockfile, csv, mode = 3, 1, 0, "", "", :time
    configs, names, all = Config[], String[], false
    for a in argv
        v() = String(split(a, '='; limit=2)[2])
        if startswith(a, "--config="); push!(configs, Config(v()))
        elseif startswith(a, "--rounds="); rounds = parse(Int, v())
        elseif startswith(a, "--scale="); scale = parse(Int, v())
        elseif startswith(a, "--threads="); threads = parse(Int, v())
        elseif startswith(a, "--lock="); lockfile = v()
        elseif startswith(a, "--csv="); csv = v()
        elseif a == "--jit"; JIT[] = true
        elseif a == "--classes"; mode = :classes
        elseif a == "--hints"; mode = :hints
        elseif a == "--all"; all = true
        elseif startswith(a, "-"); error("unknown option ", a)
        else push!(names, a)
        end
    end
    if isempty(configs)
        me = joinpath(Sys.BINDIR, "julia")
        append!(configs, Config.(["off=$me,hints=off", "on=$me", "released=$me,variant=released,PERF_PLAIN=1", "inplace=$me,variant=inplace,PERF_PLAIN=1"]))
    end
    TEMP[] = mktempdir()
    nt(name) = threads > 0 ? threads : name == "threads" ? 4 : 1
    if mode === :classes
        for (name, size) in cases(names, all)
            success(pipeline(command(configs[1], "--classes-worker", name, size, max(scale, name == "words" ? 60 : 20); threads=nt(name)); stdout, stderr)) || println(name, " failed")
        end
        return
    elseif mode === :hints
        println("Buffers from malloc and how many were freed while the collector was disabled, at reduced size")
        c = configs[1]
        for (name, size) in cases(names, all)
            x = measure(Config(c.name, c.julia, merge(c.opts, Dict("gc" => "off", "hints" => "on"))), name, size, max(scale, 20), nt(name))
            println(rpad(name * ":" * size, 20), lpad(Int(x.freecall), 9), " of ", lpad(Int(x.malloc), 9), "  peak RSS +", round(Int, x.rss), " MB of ", round(Int, x.allocd), " MB")
        end
        return
    end
    out = isempty(csv) ? devnull : open(csv, "w")
    println(out, "workload,size,config,round,", join(FIELDS, ','))
    println(rpad("workload", 18), rpad("config", 10), lpad("time s", 8), "  ", rpad("(min-max)", 13), lpad("ratio", 6), lpad("GC s", 8), lpad("GC %", 6), lpad("coll.", 7), lpad("full", 5),
            lpad("avg pause ms", 13), lpad("alloc MB", 10), lpad("RSS +MB", 9), lpad("faults", 9), lpad("cpu s", 7))
    for (name, size) in cases(names, all)
        data = [NamedTuple[] for _ in configs]
        for r in 1:rounds
            locked(lockfile) do
                for i in (isodd(r) ? eachindex(configs) : reverse(eachindex(configs)))
                    x = measure(configs[i], name, size, scale, nt(name))
                    push!(data[i], x)
                    println(out, join((name, size, configs[i].name, r, x...), ',')); flush(out)
                end
            end
        end
        m(i, f) = median([getfield(x, f) for x in data[i]])
        for i in eachindex(configs)
            isapprox(m(i, :result), m(1, :result); rtol=1e-6, atol=1e-6) || println("*** ", configs[i].name, " has another result: ", m(i, :result), ", not ", m(1, :result))
            println(rpad(i == 1 ? name * ":" * size : "", 18), rpad(configs[i].name, 10), lpad(round(m(i, :time); digits=3), 8), "  ", rpad(spread([x.time for x in data[i]]), 13),
                    lpad(round(m(i, :time) / m(1, :time); digits=2), 6), lpad(round(m(i, :gctime); digits=3), 8), lpad(round(100 * m(i, :gctime) / m(i, :time); digits=1), 6),
                    lpad(Int(floor(m(i, :pauses))), 7), lpad(Int(floor(m(i, :full))), 5), lpad(round(1000 * m(i, :gctime) / max(1, m(i, :pauses)); digits=2), 13), lpad(round(Int, m(i, :allocd)), 10),
                    lpad(round(Int, m(i, :rss)), 9), lpad(round(Int, m(i, :faults)), 9), lpad(round(m(i, :cpu); digits=2), 7))
        end
        flush(stdout)
    end
    out === devnull || close(out)
    return
end

if !isempty(ARGS) && ARGS[1] == "--worker"
    worker(ARGS[2:end]...)
elseif !isempty(ARGS) && ARGS[1] == "--classes-worker"
    classes(ARGS[2:end]...)
else
    main(ARGS)
end

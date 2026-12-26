# Programs that may crash or never end run in a process of their own. It works on a list of items and writes one result for each. If it dies or takes too long,
# this is the result of the item that it was working on, and a new process goes on with the next one.

using Serialization

const JOBS = Dict{Symbol,Function}()        # name => function of an item, which returns a `Dict{Symbol,Any}` of plain values

"""
    run_jobs(job, items; timeout=60, flags=``, env=()) -> Vector{Dict{Symbol,Any}}

`:died` in a result says how the process ended (`"timeout"` or the signal), and `:stderr` has what was written there for this item.
"""
function run_jobs(job::Symbol, items::Vector; timeout::Real=60, flags::Cmd=``, julia::Cmd=Base.julia_cmd(), env=())
    dir = mktempdir()
    results = Dict{Symbol,Any}[]
    serialize(joinpath(dir, "items"), (job, items, CHECKER[]))
    exe = first(julia.exec)
    while length(results) < length(items)
        k = length(results) + 1
        err = joinpath(dir, "stderr$k")
        p = run(pipeline(addenv(`$exe --startup-file=no $flags $(joinpath(@__DIR__, "child.jl")) $dir $k`, env...); stdin=devnull, stdout=devnull, stderr=err); wait=false)
        started, read_until = false, 0
        since = time()
        while true
            out = joinpath(dir, string("out", k))
            done = isfile(out)
            if done || process_exited(p) || started && time() - since > timeout || time() - since > timeout + 120
                r = done ? deserialize(out) : isfile(joinpath(dir, "started")) ?
                    Dict{Symbol,Any}(:died => process_exited(p) ? (p.termsignal != 0 ? "signal $(p.termsignal)" : "exit code $(p.exitcode)") : "timeout") :
                    error("run_jobs: the process did not start:\n", read(err, String))
                # the process may already have written something for the next item
                bytes = read(err)
                upto = pop!(r, :written, length(bytes))
                r[:stderr] = String(bytes[read_until+1:min(end, upto)])
                read_until = upto
                push!(results, r)
                k += 1
                since = time()
                if !done
                    process_exited(p) || (kill(p, Base.SIGKILL); wait(p))
                    break
                end
                if k > length(items)
                    wait(p)
                    break
                end
            else
                started = started || isfile(joinpath(dir, "started"))
                sleep(0.02)
            end
        end
        rm(joinpath(dir, "started"); force=true)
    end
    rm(dir; recursive=true, force=true)
    return results
end

function child_main(dir::String, from::Int)
    job, items, checker = deserialize(joinpath(dir, "items"))
    CHECKER[] = checker
    checker === :new && (EVIDENCE_TABLE[] = core_table())
    touch(joinpath(dir, "started"))
    for k in from:length(items)
        r = try
            invokelatest(JOBS[job], items[k])
        catch e
            Dict{Symbol,Any}(:exception => first(sprint(showerror, e, catch_backtrace()), 2000))
        end
        flush(stderr)
        Libc.flush_cstdio()
        r[:written] = filesize(joinpath(dir, "stderr$from"))
        serialize(joinpath(dir, "tmp"), r)
        mv(joinpath(dir, "tmp"), joinpath(dir, string("out", k)))
    end
end

##################
# O-method alone #
##################

method_key(m::Method) = string(m.sig, " at ", basename(string(m.file)), ":", m.line)

# An item is `(source, call, id, code that is evaluated in the module after the program)`. The macros of the checker do nothing here
JOBS[:alone] = function (item)
    source, call, id, more = item
    before = Base.get_world_counter()
    mod, f, types = load_program(source, call, id; annotated=false)
    isempty(more) || Base.include_string(mod, more, "more")
    rng = Xoshiro(1)
    args = try
        Any[sample(rng, T; small=true) for T in types]
    catch e
        e isa NoSample || rethrow()
        return Dict{Symbol,Any}(:ran => String[], :threw => sprint(showerror, e))
    end
    threw = try
        invokelatest(f, args...)
        ""
    catch e
        first(sprint(showerror, e), 200)
    end
    return Dict{Symbol,Any}(:ran => String[method_key(m) for m in ran_methods(before)], :threw => threw)
end

JOBS[:listed] = function (item)
    _, f, types = load_program(item[1:3]...)
    a = in_fixed_world(answer, f, types)
    return Dict{Symbol,Any}(:yes => a.yes, :trusted => !isempty(a.trusted), :methods => String[method_key(m) for m in a.methods])
end

"""
    unseen_methods(cases) -> Vector of `(id, methods, how the run ended)`, and a number

O-method: for each program that the checker accepts, a new process runs it and nothing else, with calls that are not inlined. The methods that were compiled there, but that the checker
does not list, are returned, and how many programs ran. Programs with trusted functions of the user are left out, as nobody claims to know what those call. `forget` is for the test of the oracle: it
removes methods from the list of the checker.
"""
function unseen_methods(cases::Vector{Case}; forget=m -> false)
    all = Any[(c.source, c.call, c.id, "") for c in cases if c.source != ""]
    known, items = Vector{String}[], Any[]
    # in another process, as a check may never end
    for (item, a) in zip(all, run_jobs(:listed, all; timeout=30))
        get(a, :yes, false) && !a[:trusted] || continue
        push!(known, filter(!forget, a[:methods]))
        push!(items, item)
    end
    r = Any[]
    for (k, item, out) in zip(known, items, run_jobs(:alone, items; flags=`--inline=no`))
        haskey(out, :ran) || (push!(r, (item[3], ["?"], string(get(out, :died, ""), get(out, :exception, "")))); continue)
        # a method that was inferred for this call may be listed for a more special signature only; keys are those of methods, so this is exact
        missed = filter(x -> !(x in k), out[:ran])
        isempty(missed) || push!(r, (item[3], missed, out[:threw]))
    end
    return r, length(items)
end

# For the tests of the oracles
JOBS[:planted] = function (what)
    # the value is used, or the compiler would remove the load
    what === :crash && return Dict{Symbol,Any}(:value => unsafe_load(Ptr{Int}(8)))
    what === :endless && while true; yield(); end
    what === :error && error("planted")
    what === :stderr && println(stderr, "Internal error: planted")
    return Dict{Symbol,Any}(:value => 1)
end
JOBS[:skipspace] = function (_)
    result(f) = try string(f()) catch e; string(typeof(e)) end
    image = result(() -> invokelatest(Base.skipspace_back, "a", 1, 500))
    fresh = result(() -> fresh_call(Base.skipspace_back, "a", 1, 500))
    return Dict{Symbol,Any}(:image => image, :fresh => fresh, :fresh_threw => fresh == "BoundsError")
end

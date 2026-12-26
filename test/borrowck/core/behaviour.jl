# T9: what an annotated program does. Each program runs twice, with the macros of the checker and with macros that do nothing.
#
#   :values         other values, or another exception
#   :checked_twice  accepted, and then a `BorrowCheckError` when it runs
#   :not_thrown     a violation in a method that runs, but no `BorrowCheckError`
#   :internal       "Internal error" on stderr, from an exception inside of the compiler
#   :died           the check threw an exception, the process crashed, or the time was over
#   :slow           more than 20 times slower than without annotations
#   :improper       a result or an argument that is not a proper value
#   :unchecked      accepted, and an access out of bounds behind `@inbounds`, by O-access
#
# The compiler of the present Julia uses the old checker, so before the switch `:checked_twice`, `:not_thrown` and `:internal` say something about the old checker only.
# They are left out with `CHECKER[] = :new`, unless `PASS_IS_NEW[]` is set. Programs with trusted functions of the user are only checked for exceptions and `:checked_twice`.

const PASS_IS_NEW = Ref(false)

function describe(@nospecialize(x), id::String)
    return replace(first(string(plain_snapshot(x)), 5000), string(id, "_plain") => id)
end
function plain_snapshot(@nospecialize(x), numbers=IdDict{Any,Int}())
    x isa Union{Number,String,Symbol,Nothing,Char,Type,Module} && return repr(x)
    x isa Function && return "function"
    if ismutable(x)
        haskey(numbers, x) && return (:seen, numbers[x])
        numbers[x] = length(numbers)
    end
    x isa Union{Array,Memory} && return Any[string(typeof(x)), size(x), Any[isassigned(x, i) ? plain_snapshot(x[i], numbers) : :unassigned for i in eachindex(x)]]
    x isa AbstractDict && return Any[string(typeof(x)), Any[plain_snapshot(p, numbers) for p in x]]
    return Any[string(typeof(x)), Any[isdefined(x, i) ? plain_snapshot(getfield(x, i), numbers) : :unassigned for i in 1:nfields(x)]]
end

function outcome(@nospecialize(f), args::Vector{Any}, id::String)
    r = try
        (:value, invokelatest(f, args...))
    catch e
        (:exception, e)
    end
    what = r[1] === :value ? describe(r[2], id) : replace(first(sprint(showerror, r[2]), 300), string(id, "_plain") => id)
    return (kind=r[1], what, args=describe((args...,), id), error=r[1] === :exception ? r[2] : nothing, value=r[2])
end

# An item is `(source, call, id)`
JOBS[:behaviour] = function (item)
    source, call, id = item
    result = Dict{Symbol,Any}(:findings => Tuple{Symbol,String}[])
    found(kind, text) = push!(result[:findings], (kind, first(string(text), 600)))
    _, f, types = load_program(source, call, id)
    t0 = time()
    a = in_fixed_world(answer, f, types)
    result[:yes], result[:check_time] = a.yes, time() - t0
    isempty(a.died) || found(:died, a.died)
    _, g, plain_types = load_program(source, call, string(id, "_plain"); annotated=false)
    make(ts, seed) = Any[sample(Xoshiro(seed), T; small=true) for T in ts]
    args, plain_args = try
        make(types, 1), make(plain_types, 1)
    catch e
        e isa NoSample || rethrow()
        result[:skipped] = sprint(showerror, e)
        return result
    end
    # a program that is refused may do anything
    if a.yes || CHECKER[] === :old && a.rules != [:unsupported]
        r = outcome(f, args, id)
        thrown = r.error isa Base.BorrowCheckError
        pass = CHECKER[] === :old || PASS_IS_NEW[]
        if !a.yes
            result[:thrown] = thrown
            # the violation may be in a branch that does not run, so this is only a hint for a reader
            pass && !thrown && isempty(intersect(a.rules, [:unsupported, :bounds])) && found(:not_thrown, a.text)
            return result
        end
        pass && thrown && found(:checked_twice, r.what)
        # what a trusted function of the user does is not asked of the checker
        isempty(a.trusted) || return result
        p = outcome(g, plain_args, id)
        thrown || (r.kind, r.what, r.args) == (p.kind, p.what, p.args) || found(:values, string(r.what, " / ", r.args, " and without annotations ", p.what, " / ", p.args))
        if r.kind === :value
            what = improper((r.value, args))
            what === nothing || found(:improper, what)
        end
        # with the special values too, and every access is checked. This is the plain program, as its source is the same
        for seed in 1:10
            # large numbers would only make loops that never end
            special = Any[a isa Int ? min(a, 20) : a for a in (sample(Xoshiro(seed), T; small=seed <= 3) for T in plain_types)]
            try
                fresh_call(g, special...; mode=:access)
            catch e
                e isa UncheckedAccess && (found(:unchecked, sprint(showerror, e)); break)
                e isa OutOfMemoryError && break
            end
        end
        if !thrown && r.kind === :value
            times = [minimum(@elapsed(invokelatest(h, make(ts, 1)...)) for _ in 1:20) for (h, ts) in ((f, types), (g, plain_types))]
            result[:factor] = times[1] / max(times[2], 1e-9)
            times[1] > 1e-4 && result[:factor] > 20 && found(:slow, result[:factor])
        end
    end
    return result
end

"""
    test_behaviour(cases) -> (findings, results)

`findings` are `(id, kind, text)`.
"""
function test_behaviour(cases::Vector{Case}; timeout::Real=60)
    cases = filter(c -> c.source != "", cases)
    results = run_jobs(:behaviour, Any[(c.source, c.call, c.id) for c in cases]; timeout)
    findings = Tuple{String,Symbol,String}[]
    for (c, r) in zip(cases, results)
        haskey(r, :died) && push!(findings, (c.id, :died, string(r[:died], ": ", first(r[:stderr], 300))))
        haskey(r, :exception) && push!(findings, (c.id, :harness, r[:exception]))
        for (kind, text) in get(r, :findings, [])
            push!(findings, (c.id, kind, text))
        end
        (CHECKER[] === :old || PASS_IS_NEW[]) && occursin("Internal error", r[:stderr]) && push!(findings, (c.id, :internal, first(r[:stderr], 300)))
    end
    return findings, results
end

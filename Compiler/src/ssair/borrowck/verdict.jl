# The whole way from a method to an answer, for `Base.check_program`: `verdict`. This file never decides that something is fine. It runs the parts one after the other,
# stops after the first one that has something to say, and turns what that part said into `Problem`s, which base/borrowck_report.jl shows. Whatever goes wrong here is a
# `Problem` too, so there is no way to `accepted` other than that each part has finished and none has said anything.

using ..Compiler: _findsup

# A statement of the program: a line of a method
struct Place
    method::Method
    line::Int
    julia::Bool             # is this code of Julia itself?
end
Place(m::Method, line::Int) = Place(m, line, is_julia_method(m))

struct Problem
    kind::Symbol            # :refusal (it is not known if the program is safe), :violation (it breaks a rule), :lint, or :internal (the checker has a bug)
    code::Symbol            # a rule, or one of `REFUSAL_CODES`
    text::String
    call::Any               # the signature of the call that is refused, or `nothing`
    path::Vector{Place}     # the calls from the entry point to the statement, which is the last one. Empty if this is about the whole program
    other::Int              # another line of the same method that has to do with it, or 0
end

struct Verdict
    finished::Bool          # has each part been run?
    problems::Vector{Problem}
    methods::Int            # how many bodies were read
end
accepted(v::Verdict) = v.finished && !any_error(v.problems)
function any_error(ps::Vector{Problem})
    for p in ps
        p.kind === :lint || return true
    end
    return false
end

# What a user sees instead of the phrase of a refusal. Several phrases are the same for a user. (`audit_problem` has one more, `:unconfirmed_types`)
const REFUSAL_CODES = Pair{Symbol,Symbol}[
    :form         => :unsupported_code,
    :operand      => :unsupported_code,
    :builtin      => :unsupported_code,
    :intrinsic    => :unsupported_code,
    :field        => :unsupported_code,
    :new          => :unsupported_code,
    :global       => :global_value,
    :bounds       => :inbounds,
    :cases        => :too_many_types,
    :not_concrete => :unknown_type,
    :no_method    => :no_unique_method,
    :types        => :not_audited,
    :premise      => :not_audited,
    :closure      => :not_audited,
    :needs        => :not_audited,
    :not_readable => :not_audited,
    :inference    => :not_inferred,
    :native       => :compiler_mismatch,
    :too_large    => :too_large,
    :setup        => :setup,
    :accounting   => :internal_error,
    :loop_store   => :loop_store,
    :solution     => :internal_error,
    :internal     => :internal_error]
const SHAPE_CODES = Pair{String,Symbol}[
    SHAPE_TRY   => :try_block,
    SHAPE_UNSET => :maybe_undefined,
    SHAPE_BOOL  => :mixed_bool,
    SHAPE_KIND  => :unknown_kind,
    SHAPE_HALF  => :half_precision]

# The reason without the text that all refusals with this phrase have, if it says enough alone
function refusal_detail(r::Refusal)
    text = phrase_text(r.phrase)
    r.phrase === :native || r.phrase === :not_readable || r.phrase === :needs || r.phrase === :internal || return r.text
    text === nothing && return r.text
    start = str(text, ": ")
    return Base.startswith(r.text, start) ? Base.String(Base.SubString(r.text, ncodeunits(start) + 1)) : r.text
end

function refusal_code(r::Refusal)
    if r.phrase === :native
        for i = 1:length(SHAPE_CODES)
            shape, code = SHAPE_CODES[i]
            Base.occursin(shape, r.text) && return code
        end
    end
    for i = 1:length(REFUSAL_CODES)
        phrase, code = REFUSAL_CODES[i]
        phrase === r.phrase && return code
    end
    return :internal_error
end

# For each body the call by which the program first gets there: the number of the caller and the statement, or `(0, 0)`
function first_calls(L::Ledger)
    calls = Tuple{Int,Int}[(0, 0) for _ = 1:length(L.order)]
    for i = 1:length(L.order), t in L.order[i].tickets
        t.kind === T_BODY && t.callee !== nothing || continue
        fn = get(L.fns, t.callee, nothing)
        # `L.order` is in the order of discovery, so a caller with a smaller number is never below the body
        fn === nothing || fn.number <= i || calls[fn.number] === (0, 0) && (calls[fn.number] = (i, Int(t.idx)))
    end
    return calls
end

function line_of(fn::KFn, idx::Int)
    m = fn.key.mi.def::Method
    ir = fn.ir
    return ir === nothing || !(1 <= idx <= length(ir.stmts)) ? Int(m.line) : line_near(m, ir.debuginfo, idx)
end

function path_to(L::Ledger, calls::Vector{Tuple{Int,Int}}, number::Int, line::Int)
    path = Place[Place(L.order[number].key.mi.def::Method, line)]
    while true
        number, idx = calls[number]
        number == 0 && break
        fn = L.order[number]
        push!(path, Place(fn.key.mi.def::Method, line_of(fn, idx)))
    end
    return Base.reverse!(path)
end

# All calls in the code of the user by which the program gets to the body `number` of Julia, through other code of Julia: the caller, the statement, and which body of Julia is called
function user_calls(L::Ledger, callers::Vector{Vector{Tuple{Int,Int}}}, number::Int)
    seen, todo, found = BitSet(number), Int[number], NTuple{3,Int}[]
    while !isempty(todo)
        below = pop!(todo)
        for (i, idx) in callers[below]
            if !is_julia_method(L.order[i].key.mi.def::Method)
                push!(found, (i, idx, below))
            elseif !(i in seen)
                push!(seen, i)
                push!(todo, i)
            end
        end
    end
    return Base.sort!(found)
end
function all_callers(L::Ledger)
    callers = Vector{Tuple{Int,Int}}[Tuple{Int,Int}[] for _ = 1:length(L.order)]
    for i = 1:length(L.order), t in L.order[i].tickets
        t.kind === T_BODY && t.callee !== nothing || continue
        fn = get(L.fns, t.callee, nothing)
        fn === nothing || push!(callers[fn.number], (i, Int(t.idx)))
    end
    return callers
end

# If a body of Julia is refused, then so is each call of the user that gets there, and not only the first one
const MAX_CALLS = 200
function add_problem!(problems::Vector{Problem}, L::Ledger, calls::Vector{Tuple{Int,Int}}, callers::Vector{Vector{Tuple{Int,Int}}}, fn::KFn, r::Refusal)
    p = problem_of(L, calls, fn, r)
    sites = is_julia_method(fn.key.mi.def::Method) ? user_calls(L, callers, fn.number) : NTuple{3,Int}[]
    isempty(sites) && return push!(problems, p)
    below = Place[]
    for place in p.path
        # the statement in this body, and the method that it calls
        place.method === fn.key.mi.def && empty!(below)
        push!(below, place)
    end
    for (i, idx, callee) in sites[1:min(end, MAX_CALLS)]
        path = path_to(L, calls, i, line_of(L.order[i], idx))
        callee == fn.number || (m = L.order[callee].key.mi.def::Method; push!(path, Place(m, Int(m.line))))
        append!(path, below)
        push!(problems, Problem(p.kind, p.code, p.text, p.call, path, p.other))
    end
    return problems
end

function problem_of(L::Ledger, calls::Vector{Tuple{Int,Int}}, fn::KFn, r::Refusal)
    path = path_to(L, calls, fn.number, r.idx == 0 && r.line != 0 ? Int(r.line) : line_of(fn, Int(r.idx)))
    if r.idx != 0 && r.sig !== nothing && (r.phrase === :not_readable || r.phrase === :native || r.phrase === :inference)
        # the reason is in the method that is called
        match = _findsup(r.sig, nothing, L.world)[1]
        match === nothing || push!(path, Place(match.method, r.line == 0 ? Int(match.method.line) : Int(r.line)))
    end
    return Problem(r.phrase === :internal ? :internal : :refusal, refusal_code(r), refusal_detail(r), r.sig, path, 0)
end

const NO_PLACE = Place[]
program_problem(r::Refusal) = (code = refusal_code(r); Problem(code === :internal_error ? :internal : :refusal, code, refusal_detail(r), r.sig, NO_PLACE, 0))

# What the audit says. It finds what the kernel has missed, which is a bug of the checker. But it also works out all types again, and knows less than the compiler
function audit_problem(L::Ledger, calls::Vector{Tuple{Int,Int}}, r::Refusal)
    text = refusal_detail(r)
    start = "the accounting of the checker does not agree: A13 "
    Base.startswith(text, start) || return program_problem(r)
    text = str("the types or constants that the compiler finds are not confirmed: ", Base.String(Base.SubString(text, ncodeunits(start) + 1)))
    for fn in L.order
        # the first call of this method is as good as any other
        r.sig !== nothing && fn.key.mi.specTypes == r.sig || continue
        return Problem(:refusal, :unconfirmed_types, text, r.sig, path_to(L, calls, fn.number, Int((fn.key.mi.def::Method).line)), 0)
    end
    return Problem(:refusal, :unconfirmed_types, text, nothing, NO_PLACE, 0)
end

# Which part failed, and how. The text of an exception is made by methods that can fail as well
function failure(part::String, @nospecialize(e))
    text = try
        str(": ", Base.sprint(Base.showerror, e)::String)
    catch e2
        e2 isa InterruptException && rethrow()
        ""
    end
    ncodeunits(text) > 500 && (text = str(Base.first(text, 400), "..."))
    return Problem(:internal, :internal_error, str(part, " has failed with a `", Core.typeof(e).name.name, "`", text), nothing, NO_PLACE, 0)
end

"""
    verdict(world, mi, table=ROW_TABLE[]) -> Verdict

Is the program that starts with a call of `mi` accepted, and if not, why not? This does not throw for a program, except for an `InterruptException`.
"""
function verdict(world::UInt, mi::MethodInstance, table::RowTable=ROW_TABLE[])
    problems, methods, part = Problem[], 0, "the kernel"
    try
        L = check(world, mi, table)
        methods = length(L.order)
        calls = first_calls(L)
        callers = all_callers(L)
        for fn in L.order, r in fn.refusals
            add_problem!(problems, L, calls, callers, fn, r)
        end
        for r in L.refusals
            p = program_problem(r)
            # the limits of the size are also reported for the call that is over them
            known = false
            for q in problems
                known |= q.code === p.code && q.text == p.text
            end
            known || push!(problems, p)
        end
        refused(L) == !isempty(problems) || push!(problems, Problem(:internal, :internal_error, "a refusal was lost", nothing, NO_PLACE, 0))
        isempty(problems) || return Verdict(false, problems, methods)

        part = "the solver"
        lower_all!(L)
        solve!(L)
        policy!(L)
        loop_stores!(L)
        for c in L.cfns
            c.number <= length(L.order) || (isempty(c.violations) || push!(problems, Problem(:internal, :internal_error, "a trusted function has a violation", nothing, NO_PLACE, 0)); continue)
            for (vs, kind) in ((c.violations, :violation), (c.lints, :lint)), v in vs
                line = statement_line(L, c, v.idx)
                other = v.other > 0 ? statement_line(L, c, v.other) : 0
                push!(problems, Problem(v.rule === :unsupported ? :refusal : kind, v.rule, v.text, nothing, path_to(L, calls, c.number, line), other == line ? 0 : other))
            end
        end
        violated(L) == any_error(problems) || push!(problems, Problem(:internal, :internal_error, "a violation was lost", nothing, NO_PLACE, 0))
        for fn in L.order, r in fn.refusals
            add_problem!(problems, L, calls, callers, fn, r)
        end
        any_error(problems) && return Verdict(false, problems, methods)

        part = "the second look at the regions"
        for r in verify(L)
            push!(problems, program_problem(r))
        end
        any_error(problems) && return Verdict(false, problems, methods)

        part = "the audit"
        for r in account(world, mi, L)
            push!(problems, audit_problem(L, calls, r))
        end
        return Verdict(true, problems, methods)
    catch e
        e isa InterruptException && rethrow()
        push!(problems, failure(part, e))
        return Verdict(false, problems, methods)
    end
end

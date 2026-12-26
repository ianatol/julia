# The programs that the new core is measured with. The expected answers were written before the kernel existed. Entries are never deleted.
#
# history.jl    findings of the earlier reviews and attacks (test T7)
# progs.jl      small programs that should be accepted (test T8)
# examples.jl   stages of the example programs in test/borrowck (test T8)

"""
One program.

- `expect`: what the checker has to say.
  - `:refused`: anything but a yes. The program is wrong, or uses something that must never be accepted
  - `:may`: a refusal is right, and so is a yes, for the reason in `why`
  - `:accepted`: a yes from stage `stage` on
  - `:rejected`: a violation of the rule `ways[1]` from stage `stage` on
  - `:elsewhere`: this cannot be shown by the verdict about one program. `why` says which test is about it. There may be no source
- `ways`: phrases of refusals and rules of violations. The core of stage 1 is expected to give at least one of them. This is only
  compared with `strict=true`, except for `:rejected`
- `call`: the entry point and the types of its arguments, as Julia code that is evaluated in the module of the program
"""
struct Case
    id::String
    expect::Symbol
    stage::Int
    call::String
    ways::Vector{Symbol}
    why::String
    source::String
end

const IMPORTS = :(using Base: @borrowck, move, drop!, borrow, borrow_mut, Owned, Locked, with_lock, checked_pointer; const var"@own" = $(@__MODULE__).var"@own")

# `@own` as section 6 of the plan has it: `self` is only a name for the called object in `(c::T)(...)`, and the macro replaces it, so that the
# compiler never sees it. (This goes to base/borrowck.jl with the switch.)
macro own(args...)
    isempty(args) && throw(ArgumentError("@own: expected a method definition"))
    ex, self = name_functor(args[end])
    parts = self === nothing ? args[1:end-1] : map(a -> replace_self(a, self), args[1:end-1])
    return esc(Expr(:macrocall, GlobalRef(Base, Symbol("@own")), __source__, parts..., ex))
end
# The definition, in which the called object has a name, and this name, or `nothing` if it is not a functor
function name_functor(@nospecialize ex)
    ex isa Expr || return ex, nothing
    if ex.head === :macrocall
        new, self = name_functor(ex.args[end])
        return Expr(:macrocall, ex.args[1:end-1]..., new), self
    elseif ex.head in (:function, :(=), :where, :call) || ex.head === :(::) && Meta.isexpr(ex.args[1], (:call, :where))
        if ex.head === :call && Meta.isexpr(ex.args[1], :(::))
            f = ex.args[1]
            name = length(f.args) == 1 ? gensym(:self) : f.args[1]::Symbol
            return Expr(:call, Expr(:(::), name, f.args[end]), ex.args[2:end]...), name
        end
        new, self = name_functor(ex.args[1])
        return Expr(ex.head, new, ex.args[2:end]...), self
    end
    return ex, nothing
end
replace_self(@nospecialize(x), self::Symbol) = x === :self ? self : x isa QuoteNode && x.value === :self ? QuoteNode(self) :
    x isa Expr ? Expr(x.head, Any[replace_self(a, self) for a in x.args]...) : x

"The method instance of the entry point, after the program was loaded in a new module"
function load_case(c::Case)
    mod = Module(Symbol("Case_", replace(c.id, r"\W" => "_")))
    Core.eval(mod, IMPORTS)
    Base.include_string(mod, c.source, string("case ", c.id))
    return invokelatest(entry_instance, mod, c.call)
end

function entry_instance(mod::Module, call::String)
    f, types = Core.eval(mod, Meta.parse(string("(", call, ")")))
    tt = exact_call(Base.signature_type(f, Tuple{types...}))
    match = Base.Compiler._findsup(tt, nothing, Base.get_world_counter())[1]
    match === nothing && error("no method for $tt")
    return Base.Compiler.specialize_method(match)
end

# The rules that the user sees
reported(r) = unique!(vcat(BorrowCoreTest.rules(r), Symbol[invokelatest(BorrowCoreTest.CORE[].report_rule, x[3]) for x in r.refusals]))
answers(r) = vcat(BorrowCoreTest.phrases(r), reported(r))

"""
Is this report right for a core of stage `stage`? Returns `nothing` or what is wrong.
"""
function judge(c::Case, r, stage::Int; strict::Bool=false)
    yes = BorrowCoreTest.is_yes(r)
    # With `upto`, the end was reached without an objection. This is what a program that is accepted has to show, and it says nothing about the others
    if r.status === :gate || r.status === :solved
        return r.status === :solved && c.expect in (:refused, :rejected) && (c.expect === :refused || c.stage <= stage) ? "no violation" : nothing
    end
    r.status === :error && return string("exception: ", first(r.text, 300))
    r.status in (:unsolved, :accounting) && return string("the first and a second look do not agree: ", r)
    if c.expect === :refused
        yes && return "accepted"
        strict && !isempty(c.ways) && isempty(intersect(c.ways, answers(r))) && return string("refused for another reason: ", answers(r), ", expected one of ", c.ways)
    elseif c.expect === :accepted
        yes && return nothing
        c.stage <= stage && return string("not accepted: ", r)
        # below its stage it is refused as unsupported, and not with a wrong rule
        rules = setdiff(reported(r), [:unsupported])
        isempty(rules) || return string("wrong rule below its stage: ", rules)
    elseif c.expect === :rejected
        yes && return "accepted"
        if c.stage <= stage
            c.ways[1] in reported(r) || return string("not rejected with the rule ", c.ways[1], ": ", r)
        else
            rules = setdiff(reported(r), [:unsupported, c.ways[1]])
            isempty(rules) || return string("wrong rule below its stage: ", rules)
        end
    end
    return nothing
end

"Check all of `cases` against the core that is loaded. Returns `(case, what is wrong)` for those that are not right."
function run_cases(cases::Vector{Case}, table, stage::Int; strict::Bool=false, upto::Symbol=:all, io::Union{Nothing,IO}=nothing)
    failed = Tuple{Case,String}[]
    for c in cases
        c.expect === :elsewhere && continue
        r = try
            run_check(load_case(c), table; upto)
        catch e
            Report(:error, [], [], nothing, string("the program does not load: ", sprint(showerror, e)))
        end
        what = judge(c, r, stage; strict)
        what === nothing || push!(failed, (c, what))
        io === nothing || println(io, rpad(c.id, 26), rpad(c.expect, 10), rpad(r.status, 12), what === nothing ? "" : first(first(split(what, '\n')), 200))
    end
    return failed
end

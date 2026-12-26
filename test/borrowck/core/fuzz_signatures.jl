# T10: generated signatures. Each program has a function with a random signature for `@own`, whose body does exactly what the signature allows, and a caller that keeps
# to the rules. This has to be accepted. Then one thing is changed, in the body or in the caller, so that it breaks one rule. This has to be refused.
#
# Functions, functors, and both with keywords; the names of the arguments are drawn from a list that has `self`; bodies that are checked and bodies that are trusted.

using Random

struct SigArg
    name::Symbol
    holds::Bool         # a `Vector{Vector{Int}}`, or for the called object of a functor a mutable struct. Otherwise a `Vector{Int}`
    mode::Symbol        # :borrow, :mut, :move or :into
    into::Int           # :into: the argument in which it is stored
end
struct Sig
    shape::Symbol       # :function, :functor, :keyword, :keyword_functor
    trusted::Bool
    args::Vector{SigArg}    # for functors, the first one is the called object
    ret::Int            # the argument that is returned, 0 for a new array, -1 for a number
    names_called::Bool  # the signature calls the object of a functor `self` and not by its name
end
functor(s::Sig) = s.shape in (:functor, :keyword_functor)
keyword(s::Sig) = s.shape in (:keyword, :keyword_functor)

const ARGUMENT_NAMES = [:self, :v, :c, :x, :args, :f, :ret_, :new, :a1, :this]

function random_signature(rng)
    shape = rand(rng, (:function, :functor, :keyword, :keyword_functor))
    isf = shape in (:functor, :keyword_functor)
    n = rand(rng, 1:4)
    names = shuffle(rng, ARGUMENT_NAMES)[1:n]
    # In a functor, `self` in a signature is the called object, so an argument with that name cannot be meant there
    isf && (names[2:end] .= [x === :self ? :self_ : x for x in names[2:end]])
    holds = [i == 1 && isf || rand(rng) < 0.4 for i in 1:n]
    modes = Any[]
    for i in 1:n
        targets = [j for j in 1:n if j != i && holds[j]]
        mode = rand(rng, i == 1 && isf ? (:borrow, :mut) : (:borrow, :mut, :move, :into, :into))
        mode === :into && (isempty(targets) || holds[i]) && (mode = :mut)
        push!(modes, mode === :into ? (:into, rand(rng, targets)) : (mode, 0))
    end
    for (m, j) in copy(modes)
        # something is stored in it
        m === :into && (modes[j] = (:mut, 0))
    end
    args = [SigArg(names[i], holds[i], modes[i]...) for i in 1:n]
    rets = [i for i in 1:n if modes[i][1] in (:borrow, :mut) && !holds[i]]
    ret = rand(rng, [rets; 0; -1])
    return Sig(shape, rand(rng) < 0.3, args, ret, rand(rng, Bool))
end

# What can be done wrong, and the rules of which one has to be reported
function ways_to_break(s::Sig)
    ways = Tuple{Symbol,Int,Vector{Symbol}}[]
    for (i, a) in enumerate(s.args)
        if !s.trusted
            a.mode === :borrow && !any(b -> b.mode === :into && b.into == i, s.args) && push!(ways, (:write, i, [:read_only]))
            a.mode in (:borrow, :mut) && i != s.ret && push!(ways, (:drop, i, [:not_owned]))
            a.mode in (:borrow, :mut) && !a.holds && s.ret == 0 && push!(ways, (:return, i, [:signature]))
            a.mode === :into && push!(ways, (:unsaid, i, [:signature, :read_only]))
        end
        a.mode === :move && push!(ways, (:use_moved, i, [:use_after_move]))
        a.mode === :into && push!(ways, (:drop_stored, i, [:use_after_move]))
        a.mode === :mut && any(j -> j != i && s.args[j].holds == a.holds && !(j == 1 && functor(s)), eachindex(s.args)) && !(i == 1 && functor(s)) && push!(ways, (:twice, i, [:aliased_arguments]))
        a.mode === :move && any(j -> j != i && s.args[j].holds == a.holds && !(j == 1 && functor(s)), eachindex(s.args)) && push!(ways, (:twice, i, [:aliased_arguments, :use_after_move]))
    end
    return ways
end

"The program as text. `break_` is `(way, argument)` or `nothing`"
function signature_program(s::Sig, break_=nothing)
    way, at = break_ === nothing ? (:none, 0) : break_
    name(i) = string(s.args[i].name)
    called(i) = i == 1 && functor(s)
    first_(i) = called(i) ? "$(name(i)).v[1]" : s.args[i].holds ? "$(name(i))[1][1]" : "$(name(i))[1]"
    body = ["s = 0"]
    for i in eachindex(s.args)
        push!(body, "s += $(first_(i))")
    end
    for (i, a) in enumerate(s.args)
        (a.mode === :mut || way === :write && i == at) && push!(body, "$(first_(i)) = 2")
    end
    for (i, a) in enumerate(s.args)
        a.mode === :into && push!(body, called(a.into) ? "$(name(a.into)).v = $(a.name)" : "$(name(a.into))[1] = $(a.name)")
    end
    for (i, a) in enumerate(s.args)
        (a.mode === :move || way === :drop && i == at) && push!(body, "drop!($(a.name))")
    end
    push!(body, way === :return ? "return $(name(at))" : s.ret > 0 ? "return $(name(s.ret))" : s.ret == 0 ? "return [s]" : "return s")
    sig = String[]
    s.trusted && push!(sig, "trusted=:the_test_says_so")
    for (i, a) in enumerate(s.args)
        n = called(i) && s.names_called ? "self" : name(i)
        target = a.mode === :into ? (called(a.into) && s.names_called ? "self" : name(a.into)) : ""
        a.mode === :into ? (way === :unsaid && i == at || push!(sig, "$n=into($target)")) : push!(sig, "$n=:$(a.mode)")
    end
    s.ret > 0 && push!(sig, "ret=:$(name(s.ret) |> x -> called(s.ret) && s.names_called ? "self" : x)")
    type(i) = s.args[i].holds ? "Vector{Vector{Int}}" : "Vector{Int}"
    args = join(["$(name(i))::$(type(i))" for i in eachindex(s.args) if !called(i)], ", ")
    head = functor(s) ? "($(name(1))::Obj)($args" : "callee($args"
    head *= keyword(s) ? "; times::Int=1)" : ")"
    main = String[]
    for (i, a) in enumerate(s.args)
        push!(main, "a$i = $(called(i) ? "Obj([n])" : a.holds ? "[[n]]" : "[n]")")
    end
    given = ["a$i" for i in eachindex(s.args)]
    if way === :twice
        j = findfirst(j -> j != at && s.args[j].holds == s.args[at].holds && !called(j), eachindex(s.args))
        given[at] = given[j]
    end
    push!(main, "r = $(functor(s) ? "a1" : "callee")($(join(given[(1+functor(s)):end], ", "))$(keyword(s) ? "; times=2" : ""))")
    push!(main, "t = $(s.ret == -1 ? "r" : "r[1]")")
    way === :drop_stored && push!(main, "drop!(a$at)")
    # what still belongs to the caller is used again
    for (i, a) in enumerate(s.args)
        (a.mode === :move && !(way === :use_moved && i == at) || way === :drop_stored && i == at) && continue
        push!(main, called(i) ? "t += a$i.v[1]" : a.holds ? "t += a$i[1][1]" : "t += a$i[1]")
    end
    text = """
        mutable struct Obj; v::Vector{Int}; end
        @own $(join(sig, " ")) @noinline function $head
            $(join(body, "\n            "))
        end
        @borrowck function f(n::Int)
            $(join(main, "\n            "))
            return t
        end
        """
    CHECKER[] === :old && return text
    # `[n]` calls `vect`, which is refused as long as the rows of the test data do not cover what it does
    return PLAIN_VECTORS * replace(text, "[[n]]" => "nest(n)", "[n]" => "fresh(n)", "[s]" => "fresh(s)")
end
const PLAIN_VECTORS = """
    @borrowck fresh(n::Int) = (v = Vector{Int}(undef, 1); v[1] = n; v)
    @borrowck nest(n::Int) = (v = Vector{Vector{Int}}(undef, 1); v[1] = fresh(n); v)
    """

struct SigFinding
    kind::Symbol        # :wrong_yes, :wrong_no, :wrong_rule or :died
    way::Symbol
    shape::Symbol
    trusted::Bool
    text::String
    source::String
end
Base.show(io::IO, x::SigFinding) = print(io, rpad(x.kind, 12), rpad(x.way, 13), rpad(x.shape, 17), x.trusted ? "trusted  " : "checked  ", x.text)

"""
    fuzz_signatures(n; seed=1, stage=1) -> (findings, accepted, refused, unsupported)

`n` signatures, each with one correct program and all ways to break it. Below stage 2 keywords are refused, and only a wrong yes counts for them. `unsupported` are those of the refused that the new
core refuses before it looks at signatures.
"""
fuzz_signatures(n::Int; seed::Int=1, stage::Int=1) = in_fixed_world(fuzz_signatures_, n, seed, stage)
function fuzz_signatures_(n::Int, seed::Int, stage::Int)
    findings, accepted, refused, unsupported = SigFinding[], 0, 0, 0
    rng = Xoshiro(seed)
    for k in 1:n
        s = random_signature(rng)
        for (way, at, rules) in [(:none, 0, Symbol[]); ways_to_break(s)]
            source = signature_program(s, way === :none ? nothing : (way, at))
            note(kind, text) = push!(findings, SigFinding(kind, way, s.shape, s.trusted, text, source))
            _, f, types = load_program(source, "f, (Int,)", "sig_$(k)_$(way)_$at")
            a = answer(f, types)
            a.yes ? (accepted += 1) : (refused += 1)
            isempty(a.died) || (note(:died, a.died); continue)
            # refused before the solver: this says nothing about signatures
            CHECKER[] === :new && !a.yes && startswith(a.text, "Report: refused") && (unsupported += 1; continue)
            if way === :none
                a.yes || keyword(s) && stage < 2 && a.rules == [:unsupported] || note(:wrong_no, a.text)
            elseif a.yes
                note(:wrong_yes, "expected one of $rules")
            elseif isempty(intersect(a.rules, rules)) && !(keyword(s) && stage < 2 && a.rules == [:unsupported])
                note(:wrong_rule, "$(a.text), expected one of $rules")
            end
        end
    end
    return findings, accepted, refused, unsupported
end

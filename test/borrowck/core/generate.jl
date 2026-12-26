# Random programs in the language of stage 1, with a model that knows the right answer. The model is the rules in their simplest form: regions of a whole function by
# union-find, and which regions may have been given up at a point. It is written from the rules in the plan and does not look at the solver. A program is a small tree
# (`Stmt`), so that the model does not have to read Julia code.
#
# About half of the programs break a rule, as nothing keeps the generator from doing so.

using Random

struct Stmt
    kind::Symbol
    vars::Vector{Int}           # the new variable first, if there is one
    text::Any                   # what is printed for numbers, or the way in which something is called
    blocks::Vector{Vector{Stmt}}
end
Stmt(kind::Symbol, vars::Vector{Int}, @nospecialize(text)="") = Stmt(kind, vars, text, Vector{Stmt}[])

struct Program
    modes::Vector{Symbol}       # of the arguments v1, v2 (both `Vector{Int}`)
    types::Vector{Symbol}       # of all variables: :vec, :box, :list or :closure
    body::Vector{Stmt}
    words::Symbol
end
Program(modes, types, body) = Program(modes, types, body, :all)

const HELPERS = raw"""
    mutable struct Box; v::Vector{Int}; end
    mutable struct Two; a::Vector{Int}; b::Vector{Int}; end
    @borrowck @noinline total(v::Vector{Int}) = (s = 0; for x in v; s += x; end; s)
    @own v=:mut bump!(v::Vector{Int}) = (v[1] += 1; nothing)
    @own v=:move eat(v::Vector{Int}) = (s = v[1]; drop!(v); s)
    @own v=:borrow ret=:v same(v::Vector{Int}) = v
    @own b=:mut v=into(b) fill_box!(b::Box, v::Vector{Int}) = (b.v = v; nothing)
    @own a=:mut b=:borrow copy1!(a::Vector{Int}, b::Vector{Int}) = (a[1] = b[1]; nothing)
    @borrowck fresh(n::Int) = (v = Vector{Int}(undef, 2); v[1] = n; v[2] = 1; v)
    @borrowck with(g, v::Vector{Int}) = g(v)
    @borrowck twice(x::Int) = 2x
    """

# How a function with one argument is called
const CALL_FORMS = Pair{Symbol,Function}[
    :direct => (f, x) -> "$f($x)",
    :pipe => (f, x) -> "($x |> $f)",
    :splat => (f, x) -> "$f(($x,)...)",
    :compose => (f, x) -> "(identity ∘ $f)($x)",
    :do_block => (f, x) -> "with($x) do y; $f(y); end",
    :closure => (f, x) -> "(y -> $f(y))($x)",
    :argument => (f, x) -> "with($f, $x)"]
# What a program uses besides the rules. `:plain` keeps to what the audited methods of stage 1 can do, as a program that is refused as unsupported tests nothing
const WORDS = Dict{Symbol,NamedTuple}(
    :all => (vectors=("[n, 2]", "fill(n, 3)", "zeros(Int, 2)", "[total([n]), 1]"), numbers=("s += twice(n)", "s = s ⊻ 5", "s += round(Int, s / 3)", "s += min(s, n)", "s > 1000 && (s = 0)"),
             forms=[:direct, :pipe, :splat, :compose, :do_block, :closure, :argument]),
    :plain => (vectors=("fresh(n)",), numbers=("s += twice(n)", "s = s ⊻ 5", "s > 1000 && (s = 0)"), forms=[:direct, :pipe, :splat, :do_block, :closure, :argument]))

mutable struct Builder
    rng::Xoshiro
    words::NamedTuple
    types::Vector{Symbol}
    size::Int
end
new_var!(b::Builder, t::Symbol) = (push!(b.types, t); length(b.types))

function random_program(rng, words::Symbol; size::Int=rand(rng, 3:14))
    b = Builder(rng, WORDS[words], [:vec, :vec], size)
    modes = [rand(rng, (:borrow, :mut, :move)) for _ in 1:2]
    return Program(modes, b.types, block!(b, [1, 2], 0), words)
end
function block!(b::Builder, visible::Vector{Int}, depth::Int)
    rng, body, scope = b.rng, Stmt[], copy(visible)
    for _ in 1:rand(rng, 1:max(1, b.size >> depth))
        pick(t) = (c = filter(v -> b.types[v] === t, scope); isempty(c) ? 0 : rand(rng, c))
        v, w, box, list, g = pick(:vec), pick(:vec), pick(:box), pick(:list), pick(:closure)
        r = rand(rng, 1:22)
        add(kind, vars, text="") = push!(body, Stmt(kind, vars, text))
        def(kind, t, vars, text="") = (x = new_var!(b, t); add(kind, [x; vars], text); push!(scope, x))
        if r <= 2
            def(:new, :vec, Int[], rand(rng, b.words.vectors))
        elseif r == 3
            def(:new, :box, [v])
        elseif r == 4
            def(:new, :list, [v, w])
        elseif r <= 6
            add(:read, [v], rand(rng, b.words.forms))
        elseif r == 7
            add(:write, [v], rand(rng, (:index, :loop, :bump)))
        elseif r == 8 && box != 0
            add(:store, [box, v], rand(rng, (:field, :call)))
        elseif r == 9 && box != 0
            def(:load, :vec, [box])
        elseif r == 10 && list != 0
            def(:load, :vec, [list])
        elseif r == 11 && list != 0
            add(:store, [list, v], :index)
        elseif r == 12
            def(:move, :vec, [v])
        elseif r == 13
            add(:drop, [v], rand(rng, (:drop, :eat)))
        elseif r == 14
            def(:alias, :vec, [v], rand(rng, (:same, :plain, :typed)))
        elseif r == 15
            v == w || add(:copy1, [v, w])
        elseif r == 16
            def(:capture, :closure, [v])
        elseif r == 17 && g != 0
            add(:call, [g])
        elseif r == 18 && box != 0
            add(rand(rng, (:readbox, :drop)), [box], :drop)
        elseif depth < 3 && r == 19
            push!(body, Stmt(:if, Int[], rand(rng, ("n > 2", "n < 7", "isodd(n)")), [block!(b, scope, depth + 1), block!(b, scope, depth + 1)]))
        elseif depth < 3 && r == 20
            push!(body, Stmt(:loop, Int[], rand(rng, ("i in 1:3", "i in 1:n")), [block!(b, scope, depth + 1)]))
        elseif depth < 3 && r == 21
            push!(body, Stmt(:try, Int[], "", [block!(b, scope, depth + 1), block!(b, scope, depth + 1)]))
        else
            add(:number, Int[], rand(rng, b.words.numbers))
        end
    end
    return body
end

function source_text(p::Program)
    lines = String[]
    two = p.words === :plain        # a list is an object with two fields, as `[a, b]` calls more of Base
    form(x, f, y) = Dict(CALL_FORMS)[x](f, y)
    function emit(body, d)
        put(x) = push!(lines, "    "^d * x)
        for s in body
            v = ["v$i" for i in s.vars]
            k, t = s.kind, s.text
            k === :new ? put(p.types[s.vars[1]] === :vec ? "$(v[1]) = $t" : p.types[s.vars[1]] === :box ? "$(v[1]) = Box($(v[2]))" : two ? "$(v[1]) = Two($(v[2]), $(v[3]))" : "$(v[1]) = [$(v[2]), $(v[3])]") :
            k === :read ? put("s += " * form(t, "total", v[1])) :
            k === :readbox ? put("s += $(v[1]).v[1]") :
            k === :write ? put(t === :index ? "$(v[1])[1] = s" : t === :loop ? "for j in eachindex($(v[1])); $(v[1])[j] = j; end" : "bump!($(v[1]))") :
            k === :store ? put(t === :field ? "$(v[1]).v = $(v[2])" : t === :call ? "fill_box!($(v[1]), $(v[2]))" : two ? "$(v[1]).a = $(v[2])" : "$(v[1])[1] = $(v[2])") :
            k === :load ? put(p.types[s.vars[2]] === :box ? "$(v[1]) = $(v[2]).v" : two ? "$(v[1]) = $(v[2]).b" : "$(v[1]) = $(v[2])[2]") :
            k === :move ? put("$(v[1]) = move($(v[2]))") :
            k === :drop ? put(t === :eat && p.types[s.vars[1]] === :vec ? "s += eat($(v[1]))" : "drop!($(v[1]))") :
            k === :alias ? put(t === :same ? "$(v[1]) = same($(v[2]))" : t === :plain ? "$(v[1]) = $(v[2])" : "$(v[1]) = $(v[2])::Vector{Int}") :
            k === :copy1 ? put("copy1!($(v[1]), $(v[2]))") :
            k === :capture ? put("$(v[1]) = x -> $(v[2])[1] + x") :
            k === :call ? put("s += $(v[1])(n)") :
            k === :number ? put(t) :
            k === :if ? (put("if $t"); emit(s.blocks[1], d + 1); put("else"); emit(s.blocks[2], d + 1); put("end")) :
            k === :loop ? (put("for $t"); emit(s.blocks[1], d + 1); put("end")) :
            k === :try ? (put("try"); put("    n > 100 && throw(ArgumentError(\"n\"))"); emit(s.blocks[1], d + 1); put("catch"); emit(s.blocks[2], d + 1); put("end")) : error("source_text: $k")
            # a value that is not used could be left out by inference, and a handler for code that cannot throw too
            k in (:new, :load, :alias, :capture) && length(v) > 1 && put("s += " * (p.types[s.vars[1]] === :vec ? "$(v[1])[1]" : p.types[s.vars[1]] === :box ? "$(v[1]).v[1]" : p.types[s.vars[1]] === :list ? (two ? "$(v[1]).a[1]" : "$(v[1])[1][1]") : "$(v[1])(1)"))
        end
    end
    push!(lines, "@own v1=:$(p.modes[1]) v2=:$(p.modes[2]) function f(v1::Vector{Int}, v2::Vector{Int}, n::Int)")
    push!(lines, "    s = 0")
    emit(p.body, 1)
    push!(lines, "    return s", "end")
    return HELPERS * join(lines, "\n") * "\n"
end

"""
The right answer: the set of rules that are broken. Empty if the program has to be accepted.
"""
function model_answer(p::Program)
    parent = collect(eachindex(p.types))
    root(v) = (while parent[v] != v; v = parent[v]; end; v)
    # 1. regions. Objects that refer to each other are in one region, everywhere in the function
    function link(body)
        for s in body
            s.kind in (:new, :store, :load, :alias, :capture) && foreach(v -> parent[root(v)] = root(s.vars[1]), s.vars[2:end])
            foreach(link, s.blocks)
        end
    end
    link(p.body)
    broken = Set{Symbol}()
    root(1) == root(2) && push!(broken, :signature)
    mode(v) = (m = [p.modes[i] for i in 1:2 if root(i) == root(v)]; isempty(m) ? :own : :borrow in m ? :borrow : :mut in m ? :mut : :move)
    # 2. what is dead at each point. A set of roots
    function walk(body, dead)
        for s in body
            use(v) = root(v) in dead && push!(broken, :use_after_move)
            write(v) = mode(v) === :borrow && push!(broken, :read_only)
            giveup(v) = (mode(v) in (:borrow, :mut) && push!(broken, :not_owned); push!(dead, root(v)))
            k = s.kind
            if k in (:new, :load, :alias, :capture)
                foreach(use, s.vars[2:end])
                # the result is a new value, but in a region that may be dead
            elseif k in (:read, :readbox, :call)
                use(s.vars[1])
            elseif k === :write
                use(s.vars[1]); write(s.vars[1])
            elseif k === :store
                foreach(use, s.vars); write(s.vars[1])
            elseif k === :move
                use(s.vars[2]); giveup(s.vars[2])
            elseif k === :drop
                use(s.vars[1]); giveup(s.vars[1])
            elseif k === :copy1
                foreach(use, s.vars); write(s.vars[1])
                root(s.vars[1]) == root(s.vars[2]) && push!(broken, :aliased_arguments)
            elseif k === :if
                a, b = copy(dead), copy(dead)
                walk(s.blocks[1], a); walk(s.blocks[2], b)
                union!(dead, a, b)
            elseif k === :loop
                a = copy(dead)
                while true
                    n = length(a)
                    fresh_in(s.blocks[1], a)
                    walk(s.blocks[1], a)
                    length(a) == n && break
                end
                union!(dead, a)
            elseif k === :try
                a = copy(dead)
                walk(s.blocks[1], a)
                b = copy(a)
                walk(s.blocks[2], b)
                union!(dead, a, b)
            end
        end
    end
    # A region that is made anew in each turn of a loop is alive again. It is only known to be a new one if all of its variables are defined in the loop
    function fresh_in(body, dead)
        inside = Set{Int}()
        collect_new(b) = foreach(b) do s
            s.kind in (:new, :load, :alias, :capture, :move) && push!(inside, s.vars[1])
            foreach(collect_new, s.blocks)
        end
        collect_new(body)
        for r in collect(dead)
            all(v -> root(v) != r || v in inside, eachindex(p.types)) && delete!(dead, r)
        end
    end
    walk(p.body, Set{Int}())
    return broken
end

"""
    fuzz_programs(n; seed=1, run=0.1, words=:all) -> (findings, counts)

`n` programs, each compared with the model, and a part of those that are accepted is run with checked accesses. `findings` are `(kind, number, detail, source)`:
`:wrong_yes`, `:wrong_no`, `:wrong_rule`, `:unchecked`, `:improper`, `:died`. A program that the new core refuses before it knows about regions is counted as `:unsupported`, which is not a disagreement.
"""
fuzz_programs(n::Int; seed::Int=1, run::Float64=0.1, first::Int=1, words::Symbol=CHECKER[] === :old ? :all : :plain) = in_fixed_world(fuzz_programs_, n, seed, run, first, words)
function fuzz_programs_(n::Int, seed::Int, run::Float64, first_::Int, words::Symbol)
    findings = Tuple{Symbol,Int,String,String}[]
    counts = Dict{Symbol,Int}()
    count!(k) = counts[k] = get(counts, k, 0) + 1
    for k in first_:first_+n-1
        rng = Xoshiro(hash(k, UInt(seed)))
        p = random_program(rng, words)
        source = source_text(p)
        broken = model_answer(p)
        found(kind, detail) = push!(findings, (kind, k, detail, source))
        mod, f, types = load_program(source, "f, (Vector{Int}, Vector{Int}, Int)", "g$k")
        a = answer(f, types)
        unsupported = CHECKER[] === :new && isempty(a.died) && !a.yes && startswith(a.text, "Report: refused")
        count!(a.yes ? :accepted : unsupported ? :unsupported : :refused)
        if unsupported
            continue
        elseif !isempty(a.died)
            found(:died, a.died)
        elseif a.yes && !isempty(broken)
            found(:wrong_yes, string("the model says ", sort!(collect(broken))))
        elseif !a.yes && isempty(broken)
            found(:wrong_no, a.text)
        elseif !a.yes && isempty(intersect(a.rules, broken))
            found(:wrong_rule, string(a.text, ", the model says ", sort!(collect(broken))))
        end
        if a.yes && rand(rng) < run
            count!(:run)
            _, g, _ = load_program(source, "f, (Vector{Int}, Vector{Int}, Int)", "g$k"; annotated=false)
            args = Any[sample(rng, T; small=true) for T in types]
            try
                r = fresh_call(g, args...; mode=:access)
                what = improper((r, args))
                what === nothing || found(:improper, what)
            catch e
                e isa UncheckedAccess && found(:unchecked, sprint(showerror, e))
                e isa NotCompiled && count!(:not_compiled)
            end
        end
    end
    return findings, counts
end

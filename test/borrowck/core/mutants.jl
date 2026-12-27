# T2, second half, and T12: takes one condition of the core away and looks if a test notices it.
#
#     julia test/borrowck/core/mutants.jl [--list] [--files=tables,kinds,gate] [--only=gate.jl:81,kinds.jl:13] [--numbers=3,7] [--from=N] [--to=N] [--tests=kernel.jl] [--limit=SECONDS] [--every=N] [--dump=DIR] [--known] [--unknown]
#
# In `a && b` and `a || b` each side that is not a `return` is replaced by the value that makes it vanish. A condition of `if` is replaced by `true` and by `false`, and so is
# a comparison that is returned or assigned with `&=`. In tables.jl the conditions of the entries are made weaker, and each function that has to be refused is removed.
# `--files` can be any files of the core: `account` has the rules of the audit, and `verify` the lines of the validator.
#
# After each N changes (`--every`, 50 if it is not given) the tests run without a change, and "# fine" is printed. If they fail then, a change has left something behind, and what was said since the last "# fine" does not count.
#
# A change that no test notices is printed as "SURVIVES". The changes are made in this process, and the tests run in it again and again. With `--limit` the process
# ends if a change needs more time of the processor, as some never end. mutants.sh goes on with the next one then, and tries what survives with further test files, each in a process of its own:
# this is what `--dump` is for, which writes the changed files. mutants_known.txt has the changes that no test can notice, with the reason. They are printed as "known", and
# `--known` tests if this file still fits to the core. `--unknown` prints the numbers of the others.

using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")

const JS = Base.JuliaSyntax

struct Mutant
    file::String
    text::String        # the whole file
    line::Int
    range::UnitRange{Int}
    new::String
    what::String
end

children(n) = something(JS.children(n), ())
leaves_function(n) = JS.kind(n) in JS.KSet"return continue break"
function mutants!(out, file, text, n, path)
    k = JS.kind(n)
    if k == JS.K"&&" || k == JS.K"||"
        cs = children(n)
        last_leaves = leaves_function(cs[end])
        for c in cs
            leaves_function(c) && continue
            # `c && return` never leaves with `false`. As a value, `a && b` loses `a` with `true`
            new = (k == JS.K"&&") == last_leaves ? "false" : "true"
            JS.kind(c) in JS.KSet"&& ||" && !last_leaves && continue
            push!(out, Mutant(file, text, JS.source_line(c), JS.byte_range(c), new, string(JS.sourcetext(c), " -> ", new)))
        end
    elseif k == JS.K"call" && file == "tables.jl"
        cs = children(n)
        change(c, new) = JS.sourcetext(c) == new || push!(out, Mutant(file, text, JS.source_line(c), JS.byte_range(c), new, string(JS.sourcetext(n), ": ", JS.sourcetext(c), " -> ", new)))
        rule = JS.sourcetext(cs[1])
        # name, smallest and largest number of arguments, condition
        rule == "BuiltinRule" && foreach(change, cs[3:5], ("0", "typemax(Int)", "B_ANY"))
        # name, new type, old type, sizes
        rule == "ConversionRule" && foreach(change, cs[3:5], ("Any", "Any", "S_ANY"))
    elseif file == "tables.jl" && JS.sourcetext(n) in ("I_DIV", "I_SHIFT", "I_INT", "I_FLOAT") && "tuple" in path
        new = JS.sourcetext(n) == "I_DIV" ? "I_INT" : JS.sourcetext(n) == "I_INT" ? "I_LOGIC" : "I_DIV"
        push!(out, Mutant(file, text, JS.source_line(n), JS.byte_range(n), new, string(JS.sourcetext(n), " -> ", new)))
    elseif file == "tables.jl" && k == JS.K"ref" && startswith(JS.sourcetext(n), "Any[UnionAll")
        for c in children(n)[2:end]
            push!(out, Mutant(file, text, JS.source_line(c), JS.byte_range(c), "", string("without ", JS.sourcetext(c))))
        end
    end
    # values that no `&&` or `||` belongs to
    function both(c)
        (JS.kind(c) in JS.KSet"&& ||" || JS.sourcetext(c) in ("true", "false")) && return
        for new in ("true", "false")
            push!(out, Mutant(file, text, JS.source_line(c), JS.byte_range(c), new, string("[", JS.sourcetext(c), "] -> ", new)))
        end
    end
    if k == JS.K"if" || k == JS.K"elseif" || k == JS.K"?"
        both(children(n)[1])
    elseif k == JS.K"return" && length(children(n)) == 1 && is_comparison(children(n)[1])
        both(children(n)[1])
    elseif k == JS.K"op=" && startswith(JS.sourcetext(n)[length(JS.sourcetext(children(n)[1]))+1:end], " &= ")
        both(children(n)[end])
    elseif k == JS.K"op=" && startswith(JS.sourcetext(n)[length(JS.sourcetext(children(n)[1]))+1:end], " |= ")
        both(children(n)[end])
    end
    for c in children(n)
        mutants!(out, file, text, c, [path; string(k)])
    end
end

# `a == b`, `!f(x)`, `a in b` and so on
function is_comparison(n)
    JS.kind(n) == JS.K"comparison" && return true
    JS.kind(n) == JS.K"call" || return false
    cs = children(n)
    return any(c -> JS.sourcetext(c) in ("==", "!=", "===", "!==", "<", ">", "<=", ">=", "<:", "in", "isa", "!"), cs[1:min(2, end)])
end

function all_mutants(files)
    out = Mutant[]
    for f in files
        file = f * ".jl"
        text = read(joinpath(BorrowCoreTest.COREDIR, file), String)
        mutants!(out, file, text, JS.parseall(JS.SyntaxNode, text), String[])
    end
    return out
end

# The definition around a change, by its first line without the arguments
function place(m::Mutant)
    top = only(c for c in children(JS.parseall(JS.SyntaxNode, m.text)) if first(m.range) in JS.byte_range(c))
    line = first(split(strip(JS.sourcetext(top)), '\n'))
    return string(match(r"^(?:mutable struct |struct |const |function )?([^( ]*)", line)[1])
end
label(m::Mutant) = string(m.file, " ", place(m), ": ", replace(replace(strip(m.what), r"\s+" => " "), r"^\[ " => "["))

# mutants_known.txt: `file place: change`, and in the next lines, which start with a space, why no test can notice it
function known_changes()
    known, last = Dict{String,String}(), ""
    for line in eachline(joinpath(@__DIR__, "mutants_known.txt"))
        (isempty(strip(line)) || startswith(line, '#')) && continue
        startswith(line, ' ') ? (known[last] = strip(string(known[last], " ", strip(line)))) : (last = line; known[last] = "")
    end
    return known
end

# The whole file with the change. The space is there because in `return x isa T`, the text of `x isa T` may start with one
function changed_text(m::Mutant)
    t = codeunits(m.text)
    after = String(t[last(m.range)+1:end])
    m.new == "" && (after = replace(after, r"^\s*," => ""; count=1))     # an entry of a list, with its comma
    return string(String(t[1:first(m.range)-1]), " ", m.new, after)
end

# Evaluates the definition around the change in the loaded core, with or without the change. The rest of the core stays compiled
function define(m::Mutant, changed::Bool)
    BC = BorrowCoreTest.CORE[]
    text = m.text
    top = only(c for c in children(JS.parseall(JS.SyntaxNode, text)) if first(m.range) in JS.byte_range(c))
    a, b = first(m.range), last(m.range)
    from, to = first(JS.byte_range(top)), last(JS.byte_range(top))
    part(x, y) = String(codeunits(text)[x:y])
    after = part(b + 1, to)
    m.new == "" && (after = replace(after, r"^\s*," => ""; count=1))     # an entry of a list, with its comma
    source = changed ? string(part(from, a - 1), " ", m.new, after) : part(from, to)
    JS.kind(top) == JS.K"for" && empty!(BC.INTRINSICS)
    redirect_stderr(() -> Base.include_string(BC, source, m.file), devnull)
    return nothing
end


# `nothing` if all tests pass, or what failed first
function run_tests(tests)
    path = tempname()
    passed = open(path, "w") do io
        redirect_stdio(stdout=io, stderr=io) do
            try
                @testset failfast=true "mutant" begin
                    foreach(t -> include(joinpath(@__DIR__, t)), tests)
                end
                true
            catch e
                e isa InterruptException && rethrow()
                false
            end
        end
    end
    passed && return nothing
    text = read(path, String)
    place = match(r"(\w+\.jl:\d+)\n", text)
    what = match(r"(Evaluated: |Test threw|Got exception).*\n.*", text)
    return string(place === nothing ? "" : place[1], " ", what === nothing ? "" : first(replace(what.match, r"\s+" => " "), 150))
end

# The signal SIGPROF ends this process after so much time of the processor. 0: no limit
set_limit(seconds::Int) = ccall(:setitimer, Cint, (Cint, Ptr{Clong}, Ptr{Cvoid}), 2, Clong[0, 0, seconds, 0], C_NULL)

function main()
    arg(name, default) = (i = findfirst(startswith("--$name="), ARGS); i === nothing ? default : split(ARGS[i], '='; limit=2)[2])
    ms = all_mutants(split(arg("files", "tables,kinds,gate"), ','))
    places = split(arg("only", ""), ',')
    filter!(m -> any(p -> p == "" || p == string(m.file, ":", m.line), places), ms)
    start, stop = parse(Int, arg("from", "1")), parse(Int, arg("to", string(length(ms))))
    numbers = parse.(Int, split(arg("numbers", ""), ','; keepempty=false))
    limit, tests = parse(Int, arg("limit", "0")), split(arg("tests", "kernel.jl"), ',')
    every = parse(Int, arg("every", "50"))
    if arg("dump", "") != ""
        for (i, m) in enumerate(ms)
            write(joinpath(arg("dump", ""), "$i.jl"), changed_text(m))
        end
        open(io -> foreach(((i, m),) -> println(io, i, " ", m.file, ":", m.line, ": ", replace(m.what, r"\s+" => " ")), enumerate(ms)), joinpath(arg("dump", ""), "list.txt"), "w")
        return println(length(ms))
    end
    if "--unknown" in ARGS
        known = known_changes()
        return println(join([i for i in (isempty(numbers) ? eachindex(ms) : numbers) if !haskey(known, label(ms[i]))], ","))
    end
    if "--known" in ARGS
        labels, known = Set(label.(all_mutants(split(arg("files", "tables,kinds,gate,interface,account,records,lower,solve,verify"), ',')))), known_changes()
        foreach(k -> k in labels || println("there is no such change: ", k), sort!(collect(keys(known))))
        foreach(k -> isempty(known[k]) && println("no reason for ", k), sort!(collect(keys(known))))
        return println(length(known), " changes that no test can notice, of ", length(labels))
    end
    if "--list" in ARGS
        foreach(m -> println(m.file, ":", m.line, ": ", replace(m.what, r"\s+" => " ")), ms)
        return println(length(ms))
    end
    ENV["JULIA_TEST_FAILFAST"] = "1"
    ENV["KERNEL_MUTANTS"] = "1"
    load_core()
    function unchanged()
        r = invokelatest(run_tests, tests)
        r === nothing || error("the tests fail without a change: $r")
        println("# fine"); flush(stdout)
    end
    # again later, to see that a run does not disturb the next one
    unchanged()
    killed, tried, known = 0, 0, known_changes()
    for (i, m) in enumerate(ms)
        start <= i <= stop || continue
        isempty(numbers) || i in numbers || continue
        # the signal ends this process
        limit == 0 || set_limit(0)
        tried > 0 && tried % every == 0 && unchanged()
        tried += 1
        limit == 0 || set_limit(limit)
        println("# ", i); flush(stdout)
        t = time()
        what = string(m.file, ":", m.line, ": ", replace(m.what, r"\s+" => " "))
        r = try
            define(m, true)
            invokelatest(run_tests, tests)
        catch e
            e isa InterruptException && rethrow()
            "THE CHANGE IS NOT VALID: " * first(sprint(showerror, e), 100)
        end
        define(m, false)
        killed += r !== nothing
        println(r !== nothing ? "killed   " : haskey(known, label(m)) ? "known    " : "SURVIVES ", what, "  (", round(Int, time() - t), " s) ", something(r, ""))
        flush(stdout)
    end
    limit == 0 || set_limit(0)
    unchanged()
    println(killed, " of ", isempty(numbers) ? length(start:stop) : length(numbers), " changes were noticed")
end
main()

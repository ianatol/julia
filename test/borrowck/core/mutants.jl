# T2, second half: takes one condition of the kernel away and looks if a test of kernel.jl fails.
#
#     julia test/borrowck/core/mutants.jl [--list] [--files=tables,kinds,gate] [--only=gate.jl:81,kinds.jl:13] [--from=N] [--tests=types.jl]
#
# In `a && b` and `a || b` each side that is not a `return` is replaced by the value that makes it vanish. In tables.jl the conditions of the
# entries are made weaker, and each function that has to be refused is removed.
# A change that no test notices is printed as "survives". The conditions about types that are not known and about native code are also tested by types.jl. Without a limit some changes never end: stop the program then, and go on with the next number.
#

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
    for c in children(n)
        mutants!(out, file, text, c, [path; string(k)])
    end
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
    source = changed ? string(part(from, a - 1), m.new, after) : part(from, to)
    JS.kind(top) == JS.K"for" && empty!(BC.INTRINSICS)
    redirect_stderr(() -> Base.include_string(BC, source, m.file), devnull)
    return nothing
end

const TESTS = (i = findfirst(startswith("--tests="), ARGS); i === nothing ? "kernel.jl" : ARGS[i][9:end])

# `nothing` if all tests pass, or what failed first
function run_tests()
    ENV["JULIA_TEST_FAILFAST"] = "1"
    ENV["KERNEL_MUTANTS"] = "1"
    path = tempname()
    passed = open(path, "w") do io
        redirect_stdio(stdout=io, stderr=io) do
            try
                @testset failfast=true "mutant" begin
                    include(joinpath(@__DIR__, TESTS))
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

function main()
    arg(name, default) = (i = findfirst(startswith("--$name="), ARGS); i === nothing ? default : split(ARGS[i], '='; limit=2)[2])
    ms = all_mutants(split(arg("files", "tables,kinds,gate"), ','))
    places = split(arg("only", ""), ',')
    filter!(m -> any(p -> p == "" || p == string(m.file, ":", m.line), places), ms)
    start = parse(Int, arg("from", "1"))
    if "--list" in ARGS
        foreach(m -> println(m.file, ":", m.line, ": ", replace(m.what, r"\s+" => " ")), ms)
        return println(length(ms))
    end
    load_core()
    function unchanged()
        r = invokelatest(run_tests)
        r === nothing || error("the tests fail without a change: $r")
    end
    # again later, to see that a run does not disturb the next one
    unchanged()
    killed = 0
    for (i, m) in enumerate(ms)
        i < start && continue
        i % 25 == 0 && unchanged()
        println("# ", i); flush(stdout)
        t = time()
        what = string(m.file, ":", m.line, ": ", replace(m.what, r"\s+" => " "))
        r = try
            define(m, true)
            invokelatest(run_tests)
        catch e
            e isa InterruptException && rethrow()
            "is not valid: " * first(sprint(showerror, e), 100)
        end
        define(m, false)
        killed += r !== nothing
        println(r === nothing ? "SURVIVES " : "killed   ", what, "  (", round(Int, time() - t), " s) ", something(r, ""))
        flush(stdout)
    end
    unchanged()
    println(killed, " of ", length(ms), " changes were noticed")
end
main()

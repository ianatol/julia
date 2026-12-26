# This file is a part of Julia. License is MIT: https://julialang.org/license

# Reads the programs in this directory. Each file is a program in which no violations are found, with a header:
#
#   # entry: main(20)      the call to check and to run
#   # bench: main(150)     the same with a larger problem, for benchmarks
#   # result: 85300.0      what the entry returns
#   # about: ...
#
# After the program there are mutants: small changes that make it wrong. `rule` and `at` are the violation that has to be
# reported, as in the other examples. `demo` is a call that returns `true`, or crashes, if the mutant misbehaves when it runs
# without checks (see `demo.jl`), and `false` for the program without the mutation. It is omitted where this cannot be shown reliably. The lines with `-` are
# replaced by those with `+` after them. They have to occur exactly once in the program.

struct Mutant
    name::String
    rule::Symbol
    at::String
    demo::Union{Nothing,String}
    source::String
end
struct Program
    name::String
    path::String
    entry::Expr
    bench::Expr
    result::String
    source::String
    mutants::Vector{Mutant}
end

function read_program(path::String)
    text = read(path, String)
    k = findfirst("\n#= mutant ", text)
    source = k === nothing ? text : text[1:first(k)]
    header(name) = String(match(Regex("^# $name: (.*)\$", "m"), source)[1])
    mutants = Mutant[]
    for m in eachmatch(r"^#= mutant (\w+)\n(.*?)^=#$"ms, text)
        fields = Dict{String,String}()
        mutated = source
        old, new = String[], String[]
        function apply()
            isempty(old) && isempty(new) && return
            a, b = join(old), join(new)
            count(a, mutated) == 1 || error("$path: mutant $(m[1]): the text occurs $(count(a, mutated)) times:\n$a")
            mutated = replace(mutated, a => b)
            empty!(old); empty!(new)
        end
        for l in eachline(IOBuffer(m[2]); keep=true)
            if startswith(l, "-")
                isempty(new) || apply()
                push!(old, l[2:end])
            elseif startswith(l, "+")
                push!(new, l[2:end])
            else
                f = match(r"^(\w+): (.*)\n$", l)
                f === nothing || (fields[f[1]] = f[2])
            end
        end
        apply()
        push!(mutants, Mutant(m[1], Symbol(fields["rule"]), fields["at"], get(fields, "demo", nothing), mutated))
    end
    parsed(name) = Meta.parse(header(name))::Expr
    return Program(basename(path)[1:end-3], path, parsed("entry"), parsed("bench"), header("result"), source, mutants)
end

read_programs() = [read_program(joinpath(@__DIR__, f)) for f in readdir(@__DIR__) if !(f in ("common.jl", "demo.jl", "bench.jl")) && endswith(f, ".jl")]

# Evaluate a program in a new module. The file name is that of the mutant, if there is a directory for it.
function load_program(source::String, path::String)
    mod = Module()
    Core.eval(mod, :(using Base: @own, @borrowck, move, drop!, borrow, borrow_mut))
    Base.include_string(mod, source, path)
    return mod
end

entry_function(mod::Module, call::Expr) = Base.invokelatest(getglobal, mod, call.args[1])
entry_types(call::Expr) = map(typeof, call.args[2:end])

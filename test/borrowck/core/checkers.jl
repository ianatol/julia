# One interface to the two checkers, so that the fuzzers can be tried on the old one, whose holes are known.
#
#     CHECKER[] = :old     `Base._check_ownership` of the Julia that runs, which is the first half of `check_program`
#     CHECKER[] = :new     the core that `load_core` loaded, with `TABLE[]` as the table
#
# Needs core.jl, corpus/rows1.jl and corpus/corpus.jl.

const CHECKER = Ref(:new)
const EVIDENCE_TABLE = Ref{Any}(nothing)

"""
What a checker says about a program. `methods` are the methods that it claims to have looked at or to know, `trusted` those of the user whose signature it believes,
`rules` the rules that are violated, `died` an exception that came out of the checker, or `""`.
"""
struct Answer
    yes::Bool
    rules::Vector{Symbol}
    methods::Vector{Method}
    trusted::Vector{Method}
    text::String
    died::String
end

answer(@nospecialize(f), types::Tuple) = CHECKER[] === :old ? answer_old(f, types) : answer_new(f, types)

"""
    in_fixed_world(f, args...)

Run a part of the harness in the world in which it was compiled. The fuzzers define and delete thousands of methods, for functions that the harness and the compiler
use too; in the latest world all of that would be compiled again after each of them. Code that runs like this has to use `invokelatest` for whatever belongs to a
program, also to read a global. The checkers take the world that they are asked about as an argument.
"""
in_fixed_world(@nospecialize(f), @nospecialize(args...)) = Base.invoke_in_world(FIXED_WORLD[] == 0 ? (FIXED_WORLD[] = Base.get_world_counter()) : FIXED_WORLD[], f, args...)
const FIXED_WORLD = Ref{UInt}(0)

function answer_old(@nospecialize(f), types::Tuple)
    r = try
        Base._check_ownership(f, Tuple{types...})
    catch e
        e isa InterruptException && rethrow()
        return Answer(false, Symbol[], Method[], Method[], "", first(sprint(showerror, e, catch_backtrace()), 1000))
    end
    yes = isempty(r.violations)
    ms, trusted = Method[], Method[]
    if yes
        world = Base.get_world_counter()
        mi = C.specialize_method(C._findsup(exact_call(Base.signature_type(f, Tuple{types...})), nothing, world)[1])
        prog, _ = Base.invoke_in_world(C.bck_world(), C.borrowck_program, mi, world)
        for fn in prog.fns
            fn.mi === nothing && continue
            push!(ms, fn.mi.def)
            fn.status === :trusted && !in_base(fn.mi.def) && push!(trusted, fn.mi.def)
        end
    end
    return Answer(yes, unique!(Symbol[v.rule for v in r.violations]), ms, trusted, isempty(r.violations) ? "" : string(r.violations[1].rule, ": ", r.violations[1].msg), "")
end

const ONLY_A13 = Ref(0)      # how often
"What only the type checker of the audit refuses is a refusal as any other: the gate cannot know that a claim of inference has no rule there"
refused_by_a13(r) = r.status === :accounting && all(x -> occursin(": A13 ", string(x[end])), r.refusals)
function answer_new(@nospecialize(f), types::Tuple)
    world = Base.get_world_counter()
    match = C._findsup(exact_call(Base.signature_type(f, Tuple{types...})), nothing, world)[1]
    match === nothing && return Answer(false, Symbol[], Method[], Method[], "no method", "")
    r = BorrowCoreTest._run_check(BorrowCoreTest.CORE[], C.specialize_method(match), EVIDENCE_TABLE[], :all)     # `run_check` without `invokelatest`
    if refused_by_a13(r)
        ONLY_A13[] += 1
        return Answer(false, Symbol[], Method[], Method[], string("Report: refused by A13: ", first(sprint(show, r), 2000)), "")
    end
    # neither may the parts of the core disagree
    r.status in (:error, :unsolved, :accounting) && return Answer(false, Symbol[], Method[], Method[], "", first(sprint(show, r), 2000))
    ms, trusted = Method[], Method[]
    if r.ledger !== nothing
        BC = BorrowCoreTest.CORE[]
        for fn in r.ledger.order
            push!(ms, fn.key.mi.def)
            for t in fn.tickets
                t.callee === nothing && continue
                push!(ms, t.callee.mi.def)
                t.kind === BC.T_TRUSTED && push!(trusted, t.callee.mi.def)
            end
        end
        for row in r.ledger.table.rows
            any(m -> m === row.method, ms) && append!(ms, row.below)
        end
    end
    return Answer(BorrowCoreTest.is_yes(r), reported(r), unique!(ms), unique!(trusted), first(sprint(show, r), 600), "")
end

in_base(m::Method) = (r = Base.moduleroot(m.module); r === Base || r === Core)

############
# Programs #
############

# `@own` and `@borrowck` that do nothing, to compare with
module PlainMacros
    macro borrowck(ex) esc(ex) end
    macro own(args...) esc(args[end]) end
end

"""
    load_program(source, call; annotated=true) -> (module, function, types)

A new module with the program. `call` is Julia code for `(function, (types...,))`. The names that a user of the checker needs are imported.
"""
function load_program(source::String, call::String, id::String="program"; annotated::Bool=true)
    mod = Module(Symbol("Program_", replace(id, r"\W" => "_")))
    macros = annotated ? (CHECKER[] === :old ? Base : nothing) : PlainMacros
    if macros === nothing
        Core.eval(mod, IMPORTS)
    else
        Core.eval(mod, :(using Base: move, drop!, borrow, borrow_mut, Owned, Locked, with_lock, checked_pointer;
            const $(Symbol("@own")) = $(getglobal(macros, Symbol("@own"))); const $(Symbol("@borrowck")) = $(getglobal(macros, Symbol("@borrowck")))))
    end
    Base.include_string(mod, source, string("case ", id))
    f, types = Core.eval(mod, Meta.parse(string("(", call, ")")))
    return mod, f, types
end

##########
# Values #
##########

const SPECIAL_INTS = (0, 1, 2, 3, -1, 5, 17, typemin(Int), typemax(Int), typemin(Int) + 1)

"""
    sample(rng, T; small=false) -> a value of `T`

With `small`, numbers are small and positive, as programs that make arrays need them. Throws `NoSample` for a type that it does not know.
"""
sample(rng, @nospecialize(T); small::Bool=false, depth::Int=0) = sample_(rng, T, small, depth)
struct NoSample <: Exception
    T::Any
end
Base.showerror(io::IO, e::NoSample) = print(io, "no value of the type ", e.T)

function sample_(rng, @nospecialize(T), small::Bool, depth::Int)
    s(@nospecialize S) = sample_(rng, S, small, depth + 1)
    len() = depth > 1 ? rand(rng, 0:2) : small ? rand(rng, 3:9) : rand(rng, (0, 1, 2, 3, 7, 17, 40, 1000))
    T === Any && return s(rand(rng, (Int, String, Vector{Int}, Nothing)))
    T === Union{} && throw(NoSample(T))
    T isa Union && return s(rand(rng, filter(U -> depth < 4 || U === Nothing || !(Nothing <: T), Base.uniontypes(T))))
    Base.isType(T) && return T.parameters[1]
    T isa DataType && isconcretetype(T) || throw(NoSample(T))
    T === Bool && return rand(rng, Bool)
    T <: Base.BitInteger && return small ? T(rand(rng, 1:9)) : rand(rng, (rand(rng, T), rand(rng, SPECIAL_INTS) % T, rand(rng, -3:12) % T))
    T <: Base.IEEEFloat && return small ? T(rand(rng, 1:9)) : rand(rng, (T(NaN), T(Inf), -T(0), T(rand(rng)), T(3)))
    T === Char && return rand(rng, ('a', '1', ' ', 'é', '∀'))
    T === String && return rand(rng, ("", "a", "abc", "1 b", "é∀x", " \xff\x80 ", "12", "1.5"))
    T === Symbol && return rand(rng, (:a, :b, :long_name))
    T === Nothing && return nothing
    isdefined(T, :instance) && return T.instance
    T <: Tuple && return map(s, (T.parameters...,))
    T <: NamedTuple && return T(map(s, (fieldtypes(T)...,)))
    if T <: Array
        E, n = eltype(T), ndims(T)
        dims = n == 1 ? (len(),) : ntuple(_ -> min(len(), 5), n)
        # it lies in the middle of a larger memory, and references may be missing
        total = prod(dims)
        mem = Memory{E}(undef, total + 6)
        for i in eachindex(mem)
            if 4 <= i <= total + 3
                !small && !(Base.allocatedinline(E)) && rand(rng) < 0.1 || (mem[i] = s(E))
            elseif Base.allocatedinline(E)
                mem[i] = s(E)
            end
        end
        return Base.wrap(Array, memoryref(mem, 4), dims)
    end
    T <: Memory && return (v = s(Vector{eltype(T)}); m = T(undef, length(v)); copyto!(m, v); m)
    if T <: AbstractDict && hasmethod(T, Tuple{}) && in_base_type(T)
        d = T()
        for _ in 1:len()
            d[s(keytype(T))] = s(valtype(T))
        end
        for k in collect(keys(d))
            rand(rng) < 0.3 && delete!(d, k)
        end
        return d
    end
    T <: Set && return (d = T(); for _ in 1:len(); push!(d, s(eltype(T))); end; d)
    # (`hash` goes through all of a range, so a large one cannot be a part of a key)
    T === Base.OneTo{Int} && return Base.OneTo(rand(rng, small || depth > 0 ? (3:9) : (0, 1, 3, typemax(Int))))
    T === UnitRange{Int} && return small || depth > 0 ? (1:rand(rng, 3:9)) : rand(rng, (1:0, 1:3, 2:3, s(Int):s(Int)))
    T === StepRange{Int,Int} && return rand(rng, (1:2:3, 3:-1:1, 1:2:0, 0:3:9))
    T <: SubArray && T.parameters[3] <: Array && T.parameters[4] === Tuple{UnitRange{Int}} && return (v = s(T.parameters[3]); view(v, 1:length(v)))
    T === SubString{String} && return SubString(string("xx", s(String), "y"), 3)
    T === IOBuffer && return (io = IOBuffer(); write(io, s(String)); rand(rng, Bool) && seekstart(io); io)
    T === BitVector && return BitVector(rand(rng, Bool, len()))
    T === C.InstructionStream && return C.InstructionStream(rand(rng, 0:5))
    T === ReentrantLock && return ReentrantLock()
    T <: Threads.Atomic && return T(s(eltype(T)))
    T === Channel{Int} && return (c = T(5); put!(c, 1); c)
    if !in_base_type(T) || T <: Union{Pair,Complex,Base.RefValue,Some}
        depth > 8 && throw(NoSample(T))
        return ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), T, Any[s(F) for F in fieldtypes(T)], fieldcount(T))
    end
    throw(NoSample(T))
end
in_base_type(@nospecialize T) = (r = Base.moduleroot(parentmodule(T)); r === Base || r === Core)

##########################
# What a program can call #
##########################

"""
    reached(mi; limit) -> Vector of `(signature, Method)`

Every call that inference sees in `mi` and below it, with the method for it, in code of Base too, whatever a checker thinks of it. Nothing is evaluated.
It uses `infer_ir` and `call_operands` of interface.jl, but neither the gate nor the accounting audit.
"""
reached(mi::Core.MethodInstance; limit::Int=600) = reached_(BorrowCoreTest.CORE[], mi, limit)
function reached_(BC::Module, entry::Core.MethodInstance, limit::Int)
    interp = BC.KernelInterpreter(Base.get_world_counter())
    found = Tuple{Any,Method}[]
    seen, sigs, todo = Base.IdSet{Any}(), Set{Any}(), Any[entry]
    while !isempty(todo) && length(seen) < limit
        mi = popfirst!(todo)
        mi in seen && continue
        push!(seen, mi)
        isdefined(mi.def, :source) && mi.def.source !== nothing || continue
        ir = BC.infer_ir(interp, BC.FnKey(mi))
        ir === nothing && continue
        for i in 1:length(ir.stmts)
            s = ir.stmts[i][:stmt]
            Meta.isexpr(s, :call) || continue
            ops = BC.call_operands(ir, s)
            ops === nothing && continue
            types = Any[BC.dispatch_type(o.type) for o in ops]
            types[1] <: Core.Builtin && continue
            any(t -> t === Union{}, types) && continue
            cases = BC.split_cases(types)
            for c in (cases === nothing ? [types] : cases)
                sig = Tuple{c...}
                sig in sigs && continue
                push!(sigs, sig)
                r = C.findall(sig, C.method_table(interp); limit=4)
                r === nothing && continue
                for match in r
                    push!(found, (match.spec_types, match.method))
                    push!(todo, C.specialize_method(match))
                end
            end
        end
    end
    return found
end

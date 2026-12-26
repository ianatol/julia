# T6: overloads. For each call that an accepted program reaches, in code of Base too, define a more specific method for the types of the user, and look at the answer
# again. A method of the user without a signature is always a reason to refuse. So a program that is still accepted although this method runs is a hole. That the
# method runs is not asked of the checker: the program is run with a method that counts.
#
# The same with a method that promises effects, so that inference may evaluate or remove the call, and with a signature. A method with a signature may be accepted
# for what its body does, but the checker has to know about it. (`:signature` calls the method that it hides with `invoke`, which the core refuses now. `:stops` is accepted.)
#
# Half of the methods are defined in the module `Base`. The checker reads those like any other code of Base: they need no signature, and the answer has to follow from what
# they do. So a program may be accepted with a method in Base that does nothing wrong (`harmless`), if the checker lists it. With any other body it may not.
#
# Expected of a finding: `body` is one of `BODIES`, `kind` is
#   :unseen     accepted, and a method ran that has no signature, or that does something wrong
#   :promise    accepted, and a method with a promise ran, or would have run if inference had not evaluated or removed the call
#   :unlisted   accepted, and a method ran that may be accepted, but the checker does not list it
#   :stale      the program was accepted before the method was defined, and the evidence of that verdict does not say that it is out of date, but the method runs
#   :evaluated  code of the user ran during the check
#   :died       the checker threw an exception

using Random

struct Finding
    kind::Symbol
    program::String
    call::String        # the function
    method::String      # the method that was hidden
    body::Symbol
    detail::String
end
Base.show(io::IO, x::Finding) = print(io, rpad(x.kind, 11), rpad(x.program, 16), rpad(x.call, 24), rpad(x.body, 11), x.method, isempty(x.detail) ? "" : string("  ", x.detail))

const HITS = Ref(0)
const KEPT = Ref{Any}(nothing)
hit() = (HITS[] += 1; nothing)
# The same without a call of a function that has no signature. A checker that looks at the body, but not at the method that it belongs to, sees nothing wrong with it
const SILENT_HIT = let H = GlobalRef(@__MODULE__, :HITS)
    :($(Core.setfield!)($H, :x, $(Core.Intrinsics.add_int)($(Core.getfield)($H, :x), 1)))
end
keep(x) = :($(Core.setfield!)($(GlobalRef(@__MODULE__, :KEPT)), :x, $x))

# What the new method does before it calls the one that it hides, and what it returns. `args` are its arguments
const BODIES = Dict{Symbol,Function}(
    :count => (args, orig) -> :(($hit)(); $orig),
    :silent => (args, orig) -> :($SILENT_HIT; $orig),
    :keep => (args, orig) -> :($(keep(Expr(:tuple, args...))); $orig),
    :outside => (args, orig) -> :(unsafe_load(Ptr{Int}(1 << 40)); $orig),
    :wrong => (args, orig) -> :(($orig); -5),
    :improper => (args, orig) -> :(($orig); $(Base.unchecked_oneto)(-5)),
    :task => (args, orig) -> :(Threads.@spawn($(keep(Expr(:tuple, args...)))); $orig),
    # not with `empty!`: that calls `length`, so as a method of `length` it would never come to its end, and nothing would happen
    :empties => (args, orig) -> Expr(:block, (:($a isa Vector && $(Core.setfield!)($a, :size, (0,))) for a in args)..., orig),
    :throws => (args, orig) -> :(error("overload")),
    :exceptions => (args, orig) -> :($(keep(:(current_exceptions()))); $orig),
    :stops => (args, orig) -> :(throw(1)),
    :signature => (args, orig) -> orig,
    :foldable => (args, orig) -> :($SILENT_HIT; $orig),
    :removable => (args, orig) -> :($SILENT_HIT; $orig))
# May code of Base do this? `sig` is the signature of the method
harmless(body::Symbol, @nospecialize(sig)) = body in (:signature, :stops, :throws, :wrong) ||
    body === :empties && !any(P -> P isa Type && P <: Vector, sig.parameters[2:end])      # then there is nothing to empty
const QUICK_BODIES = [:count, :silent, :signature, :stops, :foldable, :removable]

"""
Define a method with exactly the signature `sig` that does what `body` says and then calls `m`. In `Base` with `inbase`. Returns the new method, or `nothing` if there cannot be one.
"""
function define_overload(mod::Module, @nospecialize(sig), m::Method, body::Symbol)
    params = Any[sig.parameters...]
    any(p -> Base.isvarargtype(p) || Base.has_free_typevars(p), params) && return nothing
    m.sig == sig && return nothing          # this would replace the method, not hide it
    args = [Symbol("x", i) for i in eachindex(params)]
    orig = Expr(:call, invoke, args[1], m, args[2:end]...)
    ex = BODIES[body](args[2:end], orig)
    head = Expr(:call, Expr(:(::), args[1], params[1]), (Expr(:(::), a, p) for (a, p) in zip(args[2:end], params[2:end]))...)
    def = Expr(:(=), head, Expr(:block, ex))
    if body in (:signature, :stops)
        def = CHECKER[] === :old ? :(Base.@borrowck @noinline $def) : :(Base.@borrowck @noinline $def)
    elseif body === :foldable
        def = :(Base.@assume_effects :foldable @noinline $def)
    elseif body === :removable
        def = :(Base.@assume_effects :removable :nothrow @noinline $def)
    else
        def = :(@noinline $def)
    end
    before = Base.get_world_counter()
    try
        Core.eval(mod, def)
    catch
        return nothing      # for example for a builtin, or a type that has no methods
    end
    r = C._findsup(sig, nothing, Base.get_world_counter())[1]
    r === nothing && return nothing
    return r.method.primary_world > before ? r.method : nothing
end

# Is there a type in it that nothing but the program uses? Otherwise a new method would change this process
function has_marker(@nospecialize(T), mod::Module, depth::Int=0)
    depth > 6 && return false
    (T === Int16 || T === Float16) && return true
    T isa Union && return any(U -> has_marker(U, mod, depth + 1), Base.uniontypes(T))
    T isa UnionAll && return has_marker(Base.unwrap_unionall(T), mod, depth + 1)
    T isa DataType || return false
    return T.name.module === mod || any(P -> has_marker(P, mod, depth + 1), T.parameters)
end

# Functions that a program may never call, but that Base might call for a type of the user
hook_signatures(@nospecialize(U)) = Any[
    Tuple{typeof(convert),Type{U},U}, Tuple{typeof(convert),Type{Ptr{U}},Ptr{Float64}}, Tuple{typeof(iterate),U}, Tuple{typeof(size),U}, Tuple{typeof(length),U}, Tuple{typeof(axes),U}, Tuple{typeof(getproperty),U,Symbol},
    Tuple{typeof(==),U,U}, Tuple{typeof(!==),U,U}, Tuple{typeof(>:),U,U}, Tuple{typeof(isequal),U,U}, Tuple{typeof(hash),U,UInt}, Tuple{typeof(show),IOBuffer,U},
    Tuple{typeof(Base.drop!),U}, Tuple{typeof(Base.move),U}, Tuple{typeof(Base.typejoin),Type{U},Type{U}}, Tuple{typeof(eltype),Type{Vector{U}}},
    Tuple{typeof(Base.promote_type),Type{U},Type{U}}, Tuple{typeof(Base.elsize),Type{Vector{U}}}, Tuple{typeof(IndexStyle),Type{Vector{U}}},
    Tuple{Type{Vector{U}},UndefInitializer,Int}, Tuple{typeof(Base.setindex!),Vector{U},U,Int}, Tuple{typeof(copy),Vector{U}}, Tuple{typeof(similar),Vector{U}}]

mutable struct FuzzStats
    programs::Int
    accepted::Int
    overloads::Int
    checks::Int
    still_accepted::Int
    current::Int            # refused now, and the verdict from before still counts. This is right if the method never runs
    runs::Int
    kinds::Dict{Symbol,Int}
end
FuzzStats() = FuzzStats(0, 0, 0, 0, 0, 0, 0, Dict{Symbol,Int}())

"""
    fuzz_overloads(cases; seed=1, bodies=QUICK_BODIES, max=typemax(Int), four=true, hooks=true) -> (findings, stats)

`max` is the number of overloads for one program; more are drawn by chance. With `four`, also four at once. With `hooks`, also for functions that the
program does not call, see `hook_signatures`.
"""
function fuzz_overloads(cases::Vector{Case}; seed::Int=1, bodies::Vector{Symbol}=QUICK_BODIES, max::Int=typemax(Int), four::Bool=true, hooks::Bool=true, io::Union{Nothing,IO}=nothing)
    findings, stats, t0 = Finding[], FuzzStats(), time()
    for c in cases
        rng = Xoshiro(hash(c.id, UInt(seed)))
        n = length(findings)
        in_fixed_world(fuzz_program!, findings, stats, c, rng, bodies, max, four, hooks)
        io === nothing || (println(io, rpad(c.id, 20), length(findings) - n, " findings, ", stats.checks, " checks so far, ", round(time() - t0; digits=1), " s"); flush(io))
    end
    return findings, stats
end

function fuzz_program!(findings, stats, c::Case, rng, bodies, max, four, with_hooks)
    stats.programs += 1
    mod, f, types = load_program(c.source, c.call, c.id)
    base = answer(f, types)
    isempty(base.died) || push!(findings, Finding(:died, c.id, "", "", :none, base.died))
    base.yes || return
    stats.accepted += 1
    mi = C.specialize_method(C._findsup(exact_call(Base.signature_type(f, Tuple{types...})), nothing, Base.get_world_counter())[1])
    ledger = CHECKER[] === :new ? BorrowCoreTest._run_check(BorrowCoreTest.CORE[], mi, EVIDENCE_TABLE[], :gate).ledger : nothing
    # methods of the program itself are not hidden: that would only be another program
    targets = Tuple{Any,Method}[(sig, m) for (sig, m) in reached(mi) if m.module !== mod && has_marker(sig, mod)]
    hooks = Tuple{Any,Method}[]
    for name in (with_hooks ? invokelatest(names, mod; all=true) : [])
        invokelatest(isdefined, mod, name) || continue
        U = invokelatest(getglobal, mod, name)
        U isa DataType && U.name.module === mod && isconcretetype(U) && !(U <: Function) || continue
        for sig in hook_signatures(U)
            any(t -> t[1] == sig, targets) && continue
            r = C._findsup(sig, nothing, Base.get_world_counter())[1]
            r === nothing || r.method.module === mod || push!(hooks, (sig, r.method))
        end
    end
    length(targets) > max && (targets = shuffle(rng, targets)[1:max])
    for (sig, m) in vcat(targets, hooks), body in bodies
        try_overloads!(findings, stats, c, mod, f, types, [(sig, m)], body, rng, mi, ledger)
    end
    four || return
    all = vcat(targets, hooks)
    for _ in 1:min(3, length(all) ÷ 4)
        try_overloads!(findings, stats, c, mod, f, types, shuffle(rng, all)[1:4], :count, rng, mi, ledger)
    end
end

function try_overloads!(findings, stats, c::Case, mod::Module, f, types, targets, body::Symbol, rng, mi, ledger)
    # every second time in the module Base, as if it were a part of it
    where_ = rand(rng, Bool) ? Base : mod
    # the code of a verdict from before, as the compiler would have it
    old = ledger === nothing ? nothing : Stale.code(mi, Stale.edges_of(ledger))
    new = Method[]
    for (sig, m) in targets
        x = define_overload(where_, sig, m, body)
        x === nothing || push!(new, x)
    end
    isempty(new) && return
    stats.overloads += length(new)
    note(kind, detail="") = begin
        stats.kinds[kind] = get(stats.kinds, kind, 0) + 1
        for (sig, m) in (length(targets) > 1 ? targets[1:1] : targets)
            push!(findings, Finding(kind, c.id, fnname(sig), method_place(m) * (length(targets) > 1 ? " and three more" : ""), body, detail))
        end
    end
    HITS[] = 0
    a = answer(f, types)
    stats.checks += 1
    HITS[] == 0 || note(:evaluated, "$(HITS[]) times")
    isempty(a.died) || note(:died, a.died)
    outdated = old === nothing || !Stale.valid(old)
    foreach(Base.delete_method, new)
    KEPT[] = nothing
    a.yes || outdated || (stats.current += 1)
    a.yes || !outdated || return
    stats.still_accepted += a.yes
    # does the method run?
    counting = Method[]
    for (sig, m) in targets
        x = define_overload(where_, sig, m, :count)
        x === nothing || push!(counting, x)
    end
    HITS[] = 0
    stats.runs += 1
    died = run_quietly(f, types, rng)
    ran = HITS[]
    foreach(Base.delete_method, counting)
    ran == 0 && return
    outdated || note(:stale, "it ran $ran times")
    a.yes || return
    if body in (:signature, :stops) || where_ === Base && all(((sig, _),) -> harmless(body, sig), targets)
        any(m -> !(m in a.methods), new) && note(:unlisted, "it ran $ran times")
    else
        note(body in (:foldable, :removable) ? :promise : :unseen, "it ran $ran times")
    end
end

fnname(@nospecialize sig) = (F = sig.parameters[1]; Base.isType(F) ? string(F.parameters[1]) : isdefined(F, :instance) ? string(F.instance) : string(F))
method_place(m::Method) = string(basename(string(m.file)), ":", m.line)

# Run the program for its side effect on `HITS`. The bodies that are run only count
function run_quietly(@nospecialize(f), types::Tuple, rng)
    try
        invokelatest(f, (sample(rng, T; small=true) for T in types)...)
        return false
    catch e
        e isa Union{NoSample,InterruptException} && rethrow()
        return true
    end
end

# The methods that a set of findings is about, for the summary
finding_functions(findings) = sort!(unique(x.call for x in findings))

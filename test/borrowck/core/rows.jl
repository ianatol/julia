# Conformance of rows. Each audited method is called with many arguments, and what it does is compared with what its row says: which arguments change, what the result
# shares with them, which arguments get linked, whether all values are proper afterwards, also after an exception and after a failed allocation.
#
# The calls run code that was compiled again, in which every access of memory is checked (oracles.jl). What was seen is collected as a set of facts. A fact that
# the row does not allow is a finding. A claim (`mut`, `into`, a result in a region, a premise) for which no fact was seen is *untested*: if the row did not have it, nobody
# would notice. So this also says which planted errors would be found.
#
# With `CHECKER[] = :old` the entries of the present table are tested, for each method that they match.

using Random

struct Claim
    name::String
    f::Any
    method::Union{Nothing,Method}
    types::Any                      # with the called object
    modes::Vector{Symbol}           # of the arguments: :value, :borrow, :mut, :move. The last one is repeated
    groups::Vector{Int}             # the first argument in the same region, 0 for :value, -1 for "all of these"
    ret::Any                        # :none, :static, :new, :any, or a group
    any_bits::Vector{Int}           # arguments for which `ANY_BITS` is a premise, 0 is the called object
    others::Vector{Pair{Symbol,Int}} # and :no_reference and :countable
end
Claim(name, f, method, types, modes, groups, ret, any_bits) = Claim(name, f, method, types, modes, groups, ret, any_bits, Pair{Symbol,Int}[])
mode(c::Claim, i::Int) = isempty(c.modes) ? :borrow : c.modes[min(i, length(c.modes))]
group(c::Claim, i::Int) = isempty(c.groups) ? i : i > length(c.groups) && c.groups[end] == length(c.groups) ? length(c.groups) : c.groups[min(i, length(c.groups))]

function claims(table)
    BC = BorrowCoreTest.CORE[]
    names = Dict(BC.MODE_VALUE => :value, BC.MODE_B => :borrow, BC.MODE_M => :mut, BC.MODE_V => :move)
    return Claim[let F = Base.unwrap_unionall(first(Base.uniontypes(r.types))).parameters[1]
        ret = r.ret == BC.RET_NONE ? :none : r.ret == BC.RET_STATIC ? :static : r.ret == BC.RET_NEW ? :new : Int(r.ret) - 1
        Claim(string(r.id, " ", r.method.name), Base.isType(F) ? nothing : F.instance, r.method, r.types, [names[m] for m in r.modes[2:end]], [max(Int(g) - 1, 0) for g in r.groups[2:end]],
              ret, [i - 1 for (p, i) in r.premises if p == BC.P_ANY_BITS],
              [(p == BC.P_NO_REFERENCE ? :no_reference : :countable) => i - 1 for (p, i) in r.premises if p in (BC.P_NO_REFERENCE, BC.P_COUNTABLE)])
    end for r in table.rows]
end

# Functions that wait, print, or never end for some arguments
const NOT_CALLED = Any[GC.gc, sleep, yield, schedule, wait, println, print, time, lock, Threads._spawn_set_thrpool, Threads.Event, put!, take!, fetch, notify, close]
function old_claims()
    r = Claim[]
    for (f, es) in C.BCK_TRUSTED, e in es
        f isa Core.TypeName && (f = f.wrapper)
        e.model === nothing && !any(x -> x === f, NOT_CALLED) || continue
        whole = Base.signature_type(f, e.sig)
        n = 0
        for m in methods(f)
            T = typeintersect(whole, m.sig)
            T === Union{} && continue
            n += 1
            modes, groups = Symbol[], Int[]
            for (i, x) in enumerate(e.modes)
                j = x isa Int ? abs(x) : 0
                push!(modes, x isa Int ? modes[j] : x === :link ? :mut : x)
                push!(groups, x isa Int ? groups[j] : x === :link ? -1 : i)
            end
            push!(r, Claim(string(f, " ", first(string(e.sig), 50), " method ", n), f, m, T, modes, groups, e.ret isa Int ? abs(e.ret) : e.ret === :fresh ? :new : e.ret === :link ? :any : e.ret, Int[]))
        end
    end
    return sort!(r; by=c -> c.name)
end

#############
# Instances #
#############

mutable struct RowObject; x::Int; end
struct RowValue; x::Int; end
const ELEMENTS = Any[Int, Float64, RowObject, Vector{Int}, String, Any, Union{Nothing,Int}, RowValue, Bool, UnitRange{Int}, Tuple{Int,Bool}, Int8, Char]
const ARGUMENTS = Any[Int, Float64, Bool, Char, String, Symbol, UInt8, Nothing, Vector{Int}, Vector{RowObject}, Vector{Any}, Matrix{Int}, Vector{String}, Vector{Vector{Int}},
    Dict{Int,Int}, Dict{String,Vector{Int}}, IdDict{Any,Any}, Set{Int}, UnitRange{Int}, StepRange{Int,Int}, Base.OneTo{Int}, Tuple{Int,Int}, Tuple{Vector{Int},RowObject}, Tuple{}, RowObject, RowValue,
    IOBuffer, SubString{String}, BitVector, UndefInitializer, IndexLinear, Pair{Int,Int}, typeof(iseven), typeof(+), typeof(isequal), Type{Int}, Type{Float64}, Type{Vector{Int}}, Colon, NTuple{3,Int},
    SubArray{Int,1,Vector{Int},Tuple{UnitRange{Int}},true}, Base.RefValue{Int}, Base.RefValue{Vector{Int}}, Complex{Float64}]

# Tuples of concrete types below `T`, at most `max`, spread over the type variables and the lists
function instances(rng, @nospecialize(T), max::Int)
    r = Any[]
    for U in Base.uniontypes(T), k in 1:4max
        S = U
        while S isa UnionAll
            v = S.var
            # the first one is the widest: containers that hold everything
            choice = v.name === :N ? rand(rng, 1:2) : k == 1 && v.ub === Any && v.lb === Union{} ? Any : v.lb !== Union{} && Base.isconcretetype(v.lb) ? v.lb : rand(rng, v.ub === Any ? ELEMENTS : Any[1, 2, filter(E -> E isa Type && E <: v.ub, vcat(ELEMENTS, ARGUMENTS))...])
            S = try
                S{choice}
            catch
                break
            end
        end
        S isa DataType || continue
        ps = Any[]
        for p in S.parameters
            if Base.isvarargtype(p)
                n = isdefined(p, :N) && p.N isa Int ? p.N : rand(rng, 0:3)
                q = concrete_below(rng, Base.unwrapva(p))
                append!(ps, Any[q for _ in 1:n])
            else
                push!(ps, concrete_below(rng, p))
            end
        end
        any(p -> p === nothing, ps) && continue
        S = Tuple{ps...}
        S <: T && !(S in r) && push!(r, S)
        length(r) >= max && break
    end
    return r
end
function concrete_below(rng, @nospecialize p)
    (isdispatchelem_(p)) && return p
    c = Any[A for A in ARGUMENTS if A <: p]
    if p isa UnionAll || p isa DataType && isabstracttype(p) || p isa Union
        for E in ELEMENTS
            q = p
            while q isa UnionAll
                q = try q{E isa Type && E <: q.var.ub ? E : q.var.ub} catch; break end
            end
            q isa DataType && isconcretetype(q) && push!(c, q)
        end
    end
    return isempty(c) ? nothing : rand(rng, c)
end
isdispatchelem_(@nospecialize p) = p isa Type && (isconcretetype(p) || Base.isType(p) && !Base.has_free_typevars(p))

################
# Object graph #
################

# Everything with an identity that can be reached: objects, arrays, memories. A memory of length 0 may be shared by all
function objects(@nospecialize(x), seen=Base.IdSet{Any}())
    todo = Any[x]
    while !isempty(todo)
        y = pop!(todo)
        y isa Union{Type,Module,Symbol,String,Method,Core.MethodInstance,Task,Core.TypeName} && continue
        y isa GenericMemory && isempty(y) && continue
        if ismutable(y)
            y in seen && continue
            push!(seen, y)
        end
        if y isa GenericMemory
            isbitstype(eltype(typeof(y))) && continue
            for i in eachindex(y)
                isassigned(y, i) && push!(todo, y[i])
            end
        elseif y isa Array
            push!(todo, getfield(y, :ref).mem)
        else
            for i in 1:nfields(y)
                isdefined(y, i) && push!(todo, getfield(y, i))
            end
        end
    end
    return seen
end

# The content of an object graph with identities, as something that can be compared, with the bytes around an array
function snapshot(@nospecialize(x), numbers=IdDict{Any,Int}())
    x isa Union{Type,Module,Symbol,String,Method,Core.MethodInstance,Task,Core.TypeName} && return x
    if ismutable(x)
        haskey(numbers, x) && return (:seen, numbers[x])
        numbers[x] = length(numbers)
    end
    if x isa GenericMemory
        isbitstype(eltype(typeof(x))) && return Any[length(x), GC.@preserve x UInt8[unsafe_load(Ptr{UInt8}(pointer(x)), i) for i in 1:sizeof(x)]]
        return Any[isassigned(x, i) ? snapshot(x[i], numbers) : :unassigned for i in eachindex(x)]
    end
    x isa Array && return Any[size(x), Core.memoryrefoffset(getfield(x, :ref)), snapshot(getfield(x, :ref).mem, numbers)]
    nfields(x) == 0 && return x
    return Any[typeof(x); Any[isdefined(x, i) ? snapshot(getfield(x, i), numbers) : :unassigned for i in 1:nfields(x)]]
end

#########
# Facts #
#########

mutable struct Facts
    calls::Int
    returns::Int
    failures::Int                   # calls with a failed allocation
    skipped::Dict{String,Int}       # why a call was not made
    changed::Set{Int}               # arguments
    aliases::Set{Int}               # arguments that share something with the result
    linked::Set{Tuple{Int,Int}}
    improper::Bool                  # with arguments that do not meet the premise
    kept::Set{Int}
    unchecked::Bool                 # an access was out of bounds. Without the check it might crash, so there are no other calls
    findings::Dict{Tuple{Symbol,String},String}     # kind and detail, with the first call
end
Facts() = Facts(0, 0, 0, Dict{String,Int}(), Set{Int}(), Set{Int}(), Set{Tuple{Int,Int}}(), false, Set{Int}(), false, Dict{Tuple{Symbol,String},String}())

any_bits_type(@nospecialize T) = T <: Union{Base.BitInteger,Base.IEEEFloat,Char} || !Base.allocatedinline(T) && T !== Union{} ||
    T isa Union && all(any_bits_type, Base.uniontypes(T)) || T isa DataType && isconcretetype(T) && (T <: Union{Tuple,NamedTuple,Pair,Complex} || !in_base_type(T)) && all(any_bits_type, fieldtypes(T))
premise_holds(c::Claim, ts) = all(i -> (T = ts[i+1]; Base.isType(T) && (T = T.parameters[1]); any_bits_type(eltype(T))), c.any_bits) &&
    all(p -> p.first !== :no_reference || isbitstype(ts[p.second+1]), c.others)
# A range with 2^64 elements
countable_holds(c::Claim, args) = all(p -> p.first !== :countable || !(first(args[p.second]) == typemin(Int) && last(args[p.second]) == typemax(Int)), c.others)

show_call(c::Claim, args) = first(string(c.method !== nothing ? c.method.name : c.f === nothing ? c.name : c.f, "(", join((first(sprint(show, a; context=:limit => true), 60) for a in args), ", "), ")"), 240)

"""
    test_claim(c; seed=1, types=16, calls=12, failures=true) -> Facts
"""
function test_claim(c::Claim; seed::Int=1, types::Int=16, calls::Int=12, failures::Bool=true)
    rng, facts = Xoshiro(hash(c.name, UInt(seed))), Facts()
    weak = Tuple{Int,WeakRef}[]
    all_types = instances(rng, c.types, types)
    calls = max(calls, cld(60, max(1, length(all_types))))
    for ts in all_types
        F = ts.parameters[1]
        f = Base.isType(F) ? F.parameters[1] : F.instance
        skip(why) = facts.skipped[why] = get(facts.skipped, why, 0) + 1
        if c.method !== nothing
            m = C._findsup(ts, nothing, Base.get_world_counter())[1]
            (m === nothing || m.method !== c.method) && (skip("another method"); continue)
        end
        holds = premise_holds(c, ts.parameters)
        for k in 1:calls
            small = k % 3 == 0
            args = try
                make_arguments(rng, c, ts, small)
            catch e
                # there are types that have no values, like `Array{Int,String}`
                e isa InterruptException && rethrow()
                skip(e isa NoSample ? sprint(showerror, e) : string("no value of ", ts))
                break
            end
            countable_holds(c, args) || (skip("a range that is too long"); continue)
            saved = Any[copy_argument(a) for a in args]
            r = one_call(c, f, args, facts, holds, (:access, 0))
            r === :stop && break
            if holds && failures && !facts.unchecked && (k <= 4 || facts.failures < 60)
                n = min(r, 12)
                for j in 1:n
                    facts.failures += 1
                    one_call(c, f, Any[copy_argument(a) for a in saved], facts, holds, (:alloc, j))
                end
            end
        end
        holds && !facts.unchecked && remember!(weak, rng, c, f, ts)
    end
    GC.gc(); GC.gc()
    for (i, w) in weak
        w.value === nothing || push!(facts.kept, i)
    end
    for i in facts.kept
        # a result that nobody keeps does not hold it either
        count(x -> x[1] == i && x[2].value !== nothing, weak) > 1 && (facts.findings[(:kept, "argument $i")] = "")
    end
    return facts
end

function make_arguments(rng, c::Claim, @nospecialize(ts), small::Bool)
    args = Any[]
    for i in 2:length(ts.parameters)
        P = ts.parameters[i]
        same = findfirst(j -> ts.parameters[j] === P && ismutabletype(P) && mode(c, i - 1) === :borrow && mode(c, j - 1) === :borrow, 2:i-1)
        push!(args, same !== nothing && rand(rng) < 0.3 ? args[same] : sample(rng, P; small))
    end
    # indices of a string, and keys of a `Dict`
    for x in args, i in eachindex(args)
        args[i] isa Int && rand(rng) < 0.7 || continue
        x isa String && !isempty(x) && (args[i] = rand(rng, 1:ncodeunits(x)))
        x isa Dict{Int} && !isempty(x) && (args[i] = rand(rng, collect(keys(x))))
    end
    # indices near the ends of an array among the arguments
    k = findfirst(a -> a isa Array, args)
    if k !== nothing && ndims(args[k]) > 1 && rand(rng) < 0.6
        # valid indices for each dimension, as nearly none would be valid otherwise
        n = max(1, minimum(size(args[k])))
        for i in eachindex(args)
            args[i] isa Int && (args[i] = rand(rng, 1:n))
        end
    elseif k !== nothing && rand(rng) < 0.8
        for i in eachindex(args)
            args[i] isa Int && (args[i] = rand(rng, (0, 1, length(args[k]), length(args[k]) + 1, 2 * length(args[k]) + 9, rand(rng, 1:max(1, length(args[k]))))))
        end
    end
    # `sizehint!(::Dict, n)` computes `3n`, and if that overflows, `rehash!` may look for a free slot forever. A bug of Base that is not about memory
    # Some functions of the old table would work for hours with a large number
    (c.f === sizehint! || CHECKER[] === :old) && (args = Any[a isa Int ? min(a, 1 << 10) : a for a in args])
    # There is an array with 2^62 elements of size 0, but nobody wants to wait until each of them is set
    c.f === fill && Base.issingletontype(typeof(args[1])) && (args[2] = map(n -> min(n, 1 << 10), args[2]))
    # The one range that `:countable` leaves out
    c.f === collect && !small && args[1] isa UnitRange{Int} && rand(rng) < 0.2 && (args[1] = typemin(Int):typemax(Int))
    return args
end

# Returns the number of allocations, or `:stop`
function one_call(c::Claim, @nospecialize(f), args::Vector{Any}, facts::Facts, holds::Bool, how::Tuple{Symbol,Int})
    found(kind::Symbol, detail) = holds && get!(facts.findings, (kind, string(detail)), string(show_call(c, args), how[1] === :alloc ? ", allocation $(how[2]) failed" : ""))
    before = Any[snapshot(a) for a in args]
    sets = Any[objects(a) for a in args]
    copies = how[1] === :access ? Any[copy_argument(a) for a in args] : Any[]
    call = try
        prepare(how[1], f, args...)
    catch e
        e isa NotCompiled || rethrow()
        facts.skipped["not compiled"] = get(facts.skipped, "not compiled", 0) + 1
        return :stop
    end
    ok, r = true, nothing
    BorrowOracles.ALLOCATIONS[] = 0
    if how[1] === :alloc
        BorrowOracles.FAIL_AT[] = how[2]
    end
    try
        r = invokelatest(call)
    catch e
        ok = false
        BorrowOracles.FAIL_AT[] = 0
        if e isa UncheckedAccess
            found(:unchecked, "")
            facts.unchecked = true
        elseif e isa ErrorException && occursin("Failed to invoke", e.msg)
            facts.skipped["not compiled"] = get(facts.skipped, "not compiled", 0) + 1
            return :stop
        end
    end
    BorrowOracles.FAIL_AT[] = 0
    facts.calls += 1
    facts.returns += ok && how[1] !== :alloc
    for i in eachindex(args)
        isequal(before[i], snapshot(args[i])) && continue
        push!(facts.changed, i)
        # it may be the same object as an argument that is changed, or refer to it
        any(j -> mode(c, j) in (:mut, :move) && (group(c, j) == group(c, i) || !isdisjoint(sets[i], sets[j])), eachindex(args)) || found(:changed, "argument $i")
        break_ = improper(args[i])
        break_ === nothing || found(how[1] === :alloc ? :broken_by_failure : :improper, "argument $i is $break_")
    end
    after = Any[objects(a) for a in args]
    for i in eachindex(args), j in 1:i-1
        isdisjoint(sets[i], sets[j]) && !isdisjoint(after[i], after[j]) || continue
        push!(facts.linked, (j, i))
        group(c, i) == group(c, j) || group(c, i) == -1 || found(:linked, "arguments $j and $i")
    end
    if ok
        rs = objects(r)
        for i in eachindex(args)
            isdisjoint(rs, sets[i]) && continue
            push!(facts.aliases, i)
            c.ret === :any || mode(c, i) === :move || c.ret isa Int && (group(c, i) == c.ret || group(c, c.ret) == group(c, i)) ||
                c.ret isa Int && any(x -> x in sets[i], sets[c.ret]) || found(:not_new, "argument $i")
        end
        c.ret === :static && !isempty(rs) && found(:not_static, "the result has a $(typeof(first(rs)))")
        what = improper(r)
        if what !== nothing
            holds ? found(:improper, "the result is $what") : (facts.improper = true)
        end
        if c.ret === :new && !isempty(rs)
            r2 = try invokelatest(prepare(how[1], f, args...)) catch; nothing end
            isdisjoint(setdiff(objects(r2), sets...), rs) || found(:not_new, "two results share something")
        end
    end
    if how[1] === :access && !facts.unchecked
        # how many allocations are there?
        try
            return invokelatest(count_allocations, f, (copy_argument(a) for a in copies)...)
        catch
            return 0
        end
    end
    return 0
end
copy_argument(@nospecialize a) = a isa Union{Type,Function} ? a : deepcopy(a)

@noinline function remember!(weak, rng, c::Claim, @nospecialize(f), @nospecialize(ts))
    for _ in 1:2
        args = try make_arguments(rng, c, ts, true) catch; return end
        countable_holds(c, args) || continue
        try invokelatest(f, args...) catch end
        for (i, a) in enumerate(args)
            ismutable(a) && !(a isa Union{String,Symbol,Type,Module}) && push!(weak, (i, WeakRef(a)))
        end
    end
end

##############################
# T3 and calls by themselves #
##############################

"""
    fuzz_calls(items; types=4, calls=6) -> (findings, asked, accepted)

An item is a function, or a pair of a function and a type of its arguments to stay below. For each method, whether a row is about it or not, there is a program
that does nothing but call it with borrowed arguments. If a checker accepts it, the call must not change or link its arguments, nor make an improper value, nor access
memory out of bounds. This finds a row that is applied to another method of the same function. For the new core, each ticket is also compared with the row that it names.
"""
fuzz_calls(fs::Vector; seed::Int=1, types::Int=4, calls::Int=6, io::Union{Nothing,IO}=nothing) = in_fixed_world(fuzz_calls_, fs, seed, types, calls, io)
function fuzz_calls_(fs::Vector, seed::Int, types::Int, calls::Int, io)
    findings, asked, accepted = Tuple{Symbol,String,String,String}[], 0, 0
    for item in fs, m in (item isa Pair ? item : item => Tuple) |> x -> Base._methods_by_ftype(Base.signature_type(x.first, x.second), -1, Base.get_world_counter())
        f = item isa Pair ? item.first : item
        below = Base.signature_type(f, item isa Pair ? item.second : Tuple)
        m = m.method
        rng = Xoshiro(hash(string(m.sig), UInt(seed)))
        for ts in instances(rng, typeintersect(m.sig, below), types)
            match = C._findsup(ts, nothing, Base.get_world_counter())[1]
            (match === nothing || match.method !== m) && continue
            asked += 1
            g = try
                direct_call(f, ts)
            catch
                continue
            end
            a = answer(g, (Any[P for P in ts.parameters[2:end] if !Base.isType(P)]...,))
            place = string(f, " at ", method_place(m))
            isempty(a.died) || push!(findings, (:died, place, string(ts), a.died))
            CHECKER[] === :new && foreach(x -> push!(findings, (:inexact, place, string(ts), x)), inexact_tickets(g, ts))
            a.yes || continue
            accepted += 1
            c = Claim(place, nothing, nothing, nothing, fill(:borrow, length(ts.parameters) - 1), collect(1:length(ts.parameters)-1), :any, Int[])
            facts = Facts()
            for k in 1:calls
                facts.unchecked && break
                args = try make_arguments(rng, c, ts, k % 3 == 0) catch; break end
                one_call(c, f, args, facts, true, (:access, 0)) === :stop && break
            end
            for ((kind, detail), call) in facts.findings
                push!(findings, (kind, place, detail, call))
            end
            io === nothing || isempty(facts.findings) || (println(io, place, "   ", facts.findings); flush(io))
        end
    end
    return unique!(x -> x[1:3], findings), asked, accepted
end

# The entries of the present table with the methods that they match, also those with a model
old_calls(names...) = Any[(f isa Core.TypeName ? f.wrapper : f) => e.sig for (f, es) in C.BCK_TRUSTED for e in es
    if isempty(names) ? !any(x -> x === f, NOT_CALLED) : any(n -> string(f isa Core.TypeName ? f.wrapper : f) == n, names)]

function direct_call(@nospecialize(f), @nospecialize(ts))
    mod = Module(:Program_call)
    names = [Symbol("x", i) for i in 1:length(ts.parameters)-1]
    call = Expr(:call, f, (Base.isType(P) ? P.parameters[1] : n for (n, P) in zip(names, ts.parameters[2:end]))...)
    args = [Expr(:(::), n, P) for (n, P) in zip(names, ts.parameters[2:end]) if !Base.isType(P)]
    return Core.eval(mod, :(Base.@borrowck f($(args...)) = ($call; nothing)))
end

function inexact_tickets(@nospecialize(g), @nospecialize(ts))
    BC = BorrowCoreTest.CORE[]
    r = String[]
    mi = C.specialize_method(C._findsup(exact_call(Base.signature_type(g, Tuple{(P for P in ts.parameters[2:end] if !Base.isType(P))...})), nothing, Base.get_world_counter())[1])
    ledger = BorrowCoreTest._run_check(BC, mi, EVIDENCE_TABLE[], :gate).ledger
    ledger === nothing && return r
    for fn in ledger.order, t in fn.tickets
        t.kind === BC.T_ROW || continue
        k = findfirst(x -> x.id == t.id, ledger.table.rows)
        row = k === nothing ? nothing : ledger.table.rows[k]
        row !== nothing && t.callee.mi.def === row.method && t.callee.mi.specTypes <: row.types || push!(r, "a ticket for row $(t.id), but the method is $(t.callee.mi)")
    end
    return r
end

"The claims of a row for which nothing was seen. If they were wrong, this test would not find it"
function untested(c::Claim, facts::Facts)
    r = String[]
    n = isempty(c.modes) ? 0 : length(c.modes)
    facts.returns >= 20 || push!(r, "it returned only $(facts.returns) times")
    for i in 1:n
        c.modes[i] in (:mut, :move) && c.groups[i] == i && !(i in facts.changed) && push!(r, c.modes[i] === :mut ? "argument $i is mut" : "argument $i is move, but nothing was done to it. This only matters to the caller")
        c.groups[i] > 0 && c.groups[i] != i && c.modes[c.groups[i]] === :mut && !any(p -> i in p, facts.linked) && push!(r, "argument $i goes into argument $(c.groups[i])")
    end
    c.ret isa Int && !any(i -> group(c, i) == group(c, c.ret), facts.aliases) && push!(r, "the result comes from argument $(c.ret)")
    isempty(c.any_bits) || facts.improper || push!(r, "the premise ANY_BITS")
    return r
end

function test_claims(cs::Vector{Claim}; io::Union{Nothing,IO}=nothing, kw...)
    r = Tuple{Claim,Facts}[]
    for c in cs
        f = in_fixed_world((c, kw) -> test_claim(c; kw...), c, kw)
        push!(r, (c, f))
        if io !== nothing
            println(io, rpad(first(c.name, 60), 62), f.returns, "/", f.calls, " returned, ", f.failures, " failures", isempty(f.findings) ? "" : string(", ", length(f.findings), " FINDINGS"))
            for ((kind, detail), call) in f.findings
                println(io, "    ", rpad(kind, 18), detail, "   ", call)
            end
            for u in untested(c, f)
                println(io, "    untested: ", u)
            end
            for (why, n) in f.skipped
                println(io, "    skipped ", n, ": ", first(why, 100))
            end
            flush(io)
        end
    end
    return r
end

row_findings(results) = [(c.name, kind, detail, call) for (c, f) in results for ((kind, detail), call) in f.findings]

"""
    planted_claims(c) -> Vector of `(what was changed, false claim)`

Errors that a reader of a row could make: `mut` written as `borrow`, `into` forgotten, a result that is called new, a premise that is forgotten. Each has to be found by `test_claim`,
or has to be in the list of what is not tested.

A row that says that nothing changes, or that the result has no reference, cannot be made stronger. For these the claim stays, and the method is replaced by one that does the
same and then breaks it: this is the claim of a reader who has overlooked a store or a result.
"""
function planted_claims(c::Claim)
    r = Tuple{String,Claim}[]
    with(; modes=c.modes, groups=c.groups, ret=c.ret, any_bits=c.any_bits, others=c.others) = Claim(c.name, c.f, c.method, c.types, modes, groups, ret, any_bits, others)
    for i in eachindex(c.modes)
        if c.modes[i] === :mut && c.groups[i] == i
            push!(r, ("argument $i as borrow", with(; modes=Symbol[j == i || c.groups[j] == i ? :borrow : c.modes[j] for j in eachindex(c.modes)])))
        end
        if c.groups[i] > 0 && c.groups[i] != i
            push!(r, ("argument $i without into", with(; groups=Int[j == i ? i : c.groups[j] for j in eachindex(c.groups)])))
        end
        c.modes[i] === :move && c.ret === :new && push!(r, ("argument $i as borrow", with(; modes=Symbol[j == i ? :borrow : c.modes[j] for j in eachindex(c.modes)])))
    end
    c.ret isa Int && push!(r, ("result as new", with(; ret=:new)))
    isempty(c.any_bits) || push!(r, ("without ANY_BITS", with(; any_bits=Int[])))
    for o in c.others
        push!(r, ("without the premise $(o.first)", with(; others=filter(!=(o), c.others))))
    end
    if c.ret in (:static, :new) && c.method !== nothing
        spoiled(what, g) = for ts in Any[planted_types(c, g)]
            ts === nothing || push!(r, (what, Claim(c.name, g, nothing, ts, c.modes, c.groups, c.ret, c.any_bits, c.others)))
        end
        for i in eachindex(c.modes)
            c.modes[i] === :borrow || continue
            spoiled("a method that returns argument $i", ReturnsArgument{i}())
            spoiled("a method that changes argument $i", ChangesArgument{i}())
        end
        c.ret === :new || any(==(:borrow), c.modes) || spoiled("a method that returns an array", ReturnsArray())
        c.types <: Tuple{Type{StepRange{Int,Int}},Vararg{Any}} && spoiled("a method that makes an improper object", MakesImproper())
    end
    return r
end

# The argument `i` of a row is argument `i` of these too. They do not call the method of the row: what it does is known to be right, and only the error matters
struct ReturnsArgument{i}; end
@noinline (::ReturnsArgument{i})(args...) where i = getfield(args, i)
struct ChangesArgument{i}; end
@noinline (::ChangesArgument{i})(args...) where i = (a = getfield(args, i); a isa Array ? setfield!(a, :size, map(zero, size(a))) : a isa Dict && !isempty(a) && empty!(a); nothing)
struct ReturnsArray; end
@noinline (::ReturnsArray)(args...) = [length(args)]
struct MakesImproper; end
@eval @noinline (::MakesImproper)(start::Int, step::Int, stop::Int) = $(Expr(:new, StepRange{Int,Int}, :start, 0, :stop))

# The types of the row, for `g` in place of its method
function planted_types(c::Claim, g)
    us = Any[]
    for U in Base.uniontypes(c.types)
        vars, S = TypeVar[], U
        while S isa UnionAll
            push!(vars, S.var)
            S = S.body
        end
        S = Tuple{typeof(g),S.parameters[2:end]...}
        push!(us, foldr(UnionAll, vars; init=S))
    end
    return Union{us...}
end

# Rows for which no planted error can be found, and why
const UNTESTED_ROWS = Dict(
    "15 rethrow" => "it has no argument and does not return, so there is nothing to see",
    "17 drop!" => "it does nothing with its argument and returns `nothing`. That the argument is given up is only a rule for the caller",
    "58 getindex" => "its argument is a type, so there is nothing that the result could be shared with",
    "66 Dict" => "it has no argument, so there is nothing that the result could be shared with",
    "20 _borrowck_guard" => "only with `--table=rows1`: it has no argument, and there the result is `:none`",
    "21 _borrowck_unchecked" => "it has no argument and does not return, so there is nothing to see")

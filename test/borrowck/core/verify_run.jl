# Runs the operations of a ledger on small objects, with random choices, and looks for something that a solution promises not to happen.
# It knows what the operations and signatures mean, but not the rules by which verify.jl tests them. If it finds an error in a solution that
# `verify` accepts, then `verify` or its rules are wrong. If it finds none, that shows nothing.

module VerifyRun

mutable struct Obj
    refs::Vector{Obj}
    dead::Bool              # released, or given away
end
Obj() = Obj(Obj[], false)
const Value = Vector{Obj}   # the objects that a variable refers to directly. Empty for a plain value

struct Wrong <: Exception; what::Symbol; end    # an error of the program
struct Stop <: Exception end                    # it takes too long
struct Thrown <: Exception end                  # an exception in the program

# What a caller lent to a function: the objects, and whether they may be changed
struct Lent
    objs::Base.IdSet{Obj}
    mut::Bool
end
mutable struct State
    BC::Module
    L::Any
    steps::Int
    depth::Int
    lent::Vector{Lent}
    roots::Vector{Vector{Int}}
end

function reach(vs)
    seen, todo = Base.IdSet{Obj}(), Obj[]
    foreach(v -> append!(todo, v), vs)
    while !isempty(todo)
        o = pop!(todo)
        o in seen && continue
        push!(seen, o)
        append!(todo, o.refs)
    end
    return seen
end
overlap(a, b) = any(in(b), a)

live(o::Obj) = o.dead ? throw(Wrong(:dead)) : nothing
function change(st::State, o::Obj)
    live(o)
    any(l -> !l.mut && o in l.objs, st.lent) && throw(Wrong(:read_only))
end
function giveup(st::State, o::Obj)
    live(o)
    any(l -> o in l.objs, st.lent) && throw(Wrong(:not_owned))
    o.dead = true
end

# Call function `f` with these values. Returns a value, or throws `Thrown`
function call(st::State, f::Int, args::Vector{Value})
    BC, c = st.BC, st.L.cfns[f]
    length(args) == length(c.params) || throw(Wrong(:arguments))
    all(i -> c.params[i] != 0 || isempty(args[i]), eachindex(args)) || throw(Wrong(:arguments))
    gs = [g for g in eachindex(c.group) if c.group[g] == g]
    of(g) = reach(Value[args[i] for i in eachindex(args) if c.group[i] == g])
    mode(g) = c.mode[g]
    before = Dict(g => of(g) for g in gs)
    for g in gs, h in gs
        g < h && !(mode(g) === mode(h) === BC.MODE_B) && overlap(before[g], before[h]) && throw(Wrong(:aliased))
    end
    for g in gs
        foreach(live, before[g])
        # it cannot be given away if somebody else lent it, nor changed
        mode(g) === BC.MODE_V && any(l -> overlap(l.objs, before[g]), st.lent) && throw(Wrong(:not_owned))
    end
    n = length(st.lent)
    for g in gs
        mode(g) === BC.MODE_V || push!(st.lent, Lent(before[g], mode(g) === BC.MODE_M))
    end
    (st.depth += 1) > 8 && throw(Stop())
    result = try
        c.status === :trusted ? trusted(st, c, args) : body(st, f, c, args)
    catch e
        e isa Thrown ? nothing : rethrow()
    end
    st.depth -= 1
    resize!(st.lent, n)
    # what the signature promises to the caller
    after = Dict(g => of(g) for g in gs)
    for g in gs, h in gs
        g < h && any(o -> o in after[h] && !(o in before[g] && o in before[h]), after[g]) && throw(Wrong(:linked))
    end
    r = result === nothing ? reach(Value[]) : reach(Value[result])
    foreach(live, r)
    if c.ret == BC.RET_NONE
        isempty(r) || throw(Wrong(:result))
    elseif c.ret == BC.RET_NEW
        any(g -> mode(g) !== BC.MODE_V && overlap(after[g], r), gs) && throw(Wrong(:result))
    else
        any(g -> any(o -> o in r && !(o in after[c.ret]), after[g]), gs) && throw(Wrong(:result))
    end
    for g in gs
        mode(g) === BC.MODE_V || continue
        # the callee may have given it to anybody
        for o in union(before[g], after[g])
            o in r || (o.dead = true)
        end
    end
    result === nothing && throw(Thrown())
    return result
end

# Anything that fits to the signature
function trusted(st::State, c, args::Vector{Value})
    BC = st.BC
    gs = [g for g in eachindex(c.group) if c.group[g] == g]
    objs(g) = collect(Obj, reach(Value[args[i] for i in eachindex(args) if c.group[i] == g]))
    for _ in 1:rand(0:3)
        isempty(gs) && break
        g = rand(gs)
        os = objs(g)
        isempty(os) && continue
        o = rand(os)
        if c.mode[g] === BC.MODE_B
            live(o)
        else
            change(st, o)
            rand(Bool) && push!(o.refs, rand(Bool) ? rand(os) : Obj())
            rand() < 0.2 && empty!(o.refs)
        end
    end
    rand() < 0.1 && throw(Thrown())
    c.ret == BC.RET_NONE && return Obj[]
    from = c.ret == BC.RET_NEW ? reduce(vcat, Vector{Obj}[objs(g) for g in gs if c.mode[g] === BC.MODE_V]; init=Obj[]) : objs(c.ret)
    isempty(from) && return Obj[Obj()]
    rand(Bool) && return Obj[rand(from)]
    return Obj[Obj(Obj[rand(from)], false)]
end

function body(st::State, f::Int, c, args::Vector{Value})
    BC, root = st.BC, st.roots[f]
    vars = Union{Nothing,Value}[nothing for _ in c.vars]
    lent = Set(root[v] for (v, m) in zip(c.params, c.mode) if v != 0 && m === BC.MODE_B)
    for (v, a) in zip(c.params, args)
        v == 0 || (vars[v] = a)
    end
    function get(v::Int)
        v == 0 && return Obj[]
        x = vars[v]
        x === nothing && throw(Wrong(:undefined))
        foreach(live, x)
        return x
    end
    k = 1
    while true
        b = c.blocks[k]
        # what is said to be usable is defined, was not given up, and refers to nothing in another region
        vs = collect(Int, b.usable)
        any(v -> vars[v] === nothing, vs) && throw(Wrong(:undefined))
        rs = [reach(Value[vars[v]]) for v in vs]
        any(r -> any(o -> o.dead, r), rs) && throw(Wrong(:dead))
        for i in eachindex(vs), j in 1:(i - 1)
            root[vs[i]] == root[vs[j]] || (root[vs[i]] in lent && root[vs[j]] in lent) || !overlap(rs[i], rs[j]) || throw(Wrong(:regions))
        end
        thrown = false
        for op in b.ops
            (st.steps -= 1) < 0 && throw(Stop())
            rand() < 0.05 && (thrown = true; break)
            xs = Value[get(v) for v in op.args]
            all = reduce(vcat, xs; init=Obj[])
            r = nothing
            if op.kind === BC.OP_ALLOC
                r = Obj[Obj(filter(_ -> rand(Bool), all), false)]
            elseif op.kind === BC.OP_COPY
                r = isempty(all) ? all : unique!(Obj[rand(all) for _ in 1:rand(1:2)])
            elseif op.kind === BC.OP_LOAD
                os = collect(Obj, reach(xs))
                foreach(live, os)
                r = isempty(os) ? Obj[] : Obj[rand(os)]
            elseif op.kind === BC.OP_STORE
                os = collect(Obj, reach(xs[1:1]))
                if !isempty(os)
                    o = rand(os)
                    change(st, o)
                    rand(Bool) && empty!(o.refs)
                    isempty(xs[2]) || push!(o.refs, rand(xs[2]))
                end
            elseif op.kind === BC.OP_WRITE
                foreach(o -> change(st, o), all)
            elseif op.kind === BC.OP_RELEASE
                foreach(o -> giveup(st, o), reach(xs))
            elseif op.kind === BC.OP_CALL
                try
                    r = call(st, op.fn, xs)
                catch e
                    e isa Thrown || rethrow()
                    thrown = true
                    break
                end
            end
            rand() < 0.05 && (thrown = true; break)
            op.dst == 0 || (vars[op.dst] = something(r))
        end
        if thrown || b.term === BC.TERM_THROW
            b.handler == 0 && throw(Thrown())
            k = b.handler
        elseif b.term === BC.TERM_RET
            return get(b.retv)
        else
            k = rand(b.succs)
        end
        (st.steps -= 1) < 0 && throw(Stop())
    end
end

# Objects for the arguments of the entry point that satisfy its signature
function arguments(BC::Module, c)
    pools = Dict{Int,Vector{Obj}}()
    old = nothing
    for g in eachindex(c.group)
        c.group[g] == g || continue
        if c.mode[g] === BC.MODE_B && old !== nothing && rand(Bool)
            pools[g] = old
            continue
        end
        os = Obj[Obj() for _ in 1:3]
        for o in os, p in os
            rand() < 0.4 && push!(o.refs, p)
        end
        pools[g] = os
        c.mode[g] === BC.MODE_B && (old = os)
    end
    return Value[g == 0 ? Obj[] : Obj[rand(pools[g])] for g in c.group]
end

"""
    find_error(BC, L, runs) -> Union{Nothing,Symbol}

Run the first function of `L` up to `runs` times. `L` has to have the right form (rules S).
"""
function find_error(BC::Module, L, runs::Int)
    roots = Vector{Int}[Int[BC.region(c, v) for v in eachindex(c.vars)] for c in L.cfns]
    for _ in 1:runs
        try
            call(State(BC, L, 60, 0, Lent[], roots), 1, arguments(BC, L.cfns[1]))
        catch e
            e isa Wrong && return e.what
            e isa Stop || e isa Thrown || rethrow()
        end
    end
    return nothing
end

end # module VerifyRun

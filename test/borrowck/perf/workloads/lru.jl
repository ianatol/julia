const ABOUT = "a cache of computed blocks with a limited number of entries: a miss replaces the oldest one"
const EXPECT = "none for the program as it is: the checker does not know when an entry leaves the dictionary"
const SIZES = [:medium => ((8, 100), (2_000, 2_000_000))]

mutable struct Entry
    const block::Vector{Float64}
    used::Int
end
mutable struct Cache
    const entries::Dict{Int,Entry}
    const queue::Vector{Int}   # ring of keys in the order in which they came
    const capacity::Int
    position::Int
    misses::Int
end

@borrowck function compute(key::Int)
    return [Float64(key + i) for i in 1:500]
end

@own c=:mut function lookup!(c::Cache, key::Int, now::Int)
    if !haskey(c.entries, key)
        c.misses += 1
        c.position = c.position % c.capacity + 1
        old = c.queue[c.position]
        old == 0 || delete!(c.entries, old)
        c.queue[c.position] = key
        c.entries[key] = Entry(compute(key), now)
    end
    e = c.entries[key]
    e.used = now
    return e.block[now%500+1]
end

@borrowck function run(capacity::Int, requests::Int)
    c = Cache(Dict{Int,Entry}(), zeros(Int, capacity), capacity, 0, 0)
    total = 0.0
    s = UInt64(1)
    for t in 1:requests
        s = lcg(s)
        u = unit(s)
        key = 1 + floor(Int, 10 * capacity * u * u)
        total += lookup!(c, key, t)
    end
    return total + c.misses
end

function lookup_released!(c, key, now)
    if !haskey(c.entries, key)
        c.misses += 1
        c.position = c.position % c.capacity + 1
        old = c.queue[c.position]
        old == 0 || release!(pop!(c.entries, old).block)
        c.queue[c.position] = key
        c.entries[key] = Entry(compute(key), now)
    end
    e = c.entries[key]
    e.used = now
    return e.block[now%500+1]
end
function released(capacity, requests)
    c = Cache(Dict{Int,Entry}(), zeros(Int, capacity), capacity, 0, 0)
    total = 0.0
    s = UInt64(1)
    for t in 1:requests
        s = lcg(s)
        u = unit(s)
        key = 1 + floor(Int, 10 * capacity * u * u)
        total += lookup_released!(c, key, t)
    end
    return total + c.misses
end

function inplace(capacity, requests) # the entry that is replaced gives its memory to the new one
    c = Cache(Dict{Int,Entry}(), zeros(Int, capacity), capacity, 0, 0)
    total = 0.0
    s = UInt64(1)
    for t in 1:requests
        s = lcg(s)
        u = unit(s)
        key = 1 + floor(Int, 10 * capacity * u * u)
        if !haskey(c.entries, key)
            c.misses += 1
            c.position = c.position % c.capacity + 1
            old = c.queue[c.position]
            if old == 0
                e = Entry(Vector{Float64}(undef, 500), t)
            else
                e = pop!(c.entries, old)
            end
            for i in 1:500; e.block[i] = key + i; end
            c.queue[c.position] = key
            c.entries[key] = e
        end
        e = c.entries[key]
        e.used = t
        total += e.block[t%500+1]
    end
    return total + c.misses
end

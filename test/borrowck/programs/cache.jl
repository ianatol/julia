# entry: main(100)
# bench: main(100000)
# result: (8, 25, 75)
# about: A cache with a bounded size: a dictionary into a doubly linked list, least recently used entries go first.

mutable struct Entry
    const key::String
    value::Vector{Int}
    newer::Union{Nothing,Entry}
    older::Union{Nothing,Entry}
end
mutable struct Cache
    const index::Dict{String,Entry}
    const capacity::Int
    newest::Union{Nothing,Entry}
    oldest::Union{Nothing,Entry}
    hits::Int
    misses::Int
end
@borrowck Cache(capacity::Int) = Cache(Dict{String,Entry}(), capacity, nothing, nothing, 0, 0)

@own c=into(e) function unlink!(c::Cache, e::Entry)
    newer, older = e.newer, e.older
    newer === nothing ? (c.newest = older) : (newer.older = older)
    older === nothing ? (c.oldest = newer) : (older.newer = newer)
    e.newer = nothing
    e.older = nothing
    return nothing
end
@own c=into(e) function link!(c::Cache, e::Entry)
    first = c.newest
    e.older = first
    first === nothing ? (c.oldest = e) : (first.newer = e)
    c.newest = e
    return nothing
end

# The result refers to the cache, so it cannot be kept while the cache changes hands
@own c=:mut ret=:c function lookup!(compute, c::Cache, key::String)
    e = get(c.index, key, nothing)
    if e !== nothing
        c.hits += 1
        unlink!(c, e)
        link!(c, e)
        return e.value
    end
    c.misses += 1
    if length(c.index) >= c.capacity
        old = c.oldest
        if old !== nothing
            unlink!(c, old)
            delete!(c.index, old.key)
        end
    end
    e = Entry(key, compute(key), nothing, nothing)
    c.index[key] = e
    link!(c, e)
    return e.value
end

@borrowck expensive(key::String) = [Int(c) for c in key for _ in 1:100]

@borrowck function main(n::Int)
    c = Cache(8)
    total = 0
    for i in 1:n
        key = i % 4 == 0 ? "favourite" : string("key", i)
        v = lookup!(expensive, c, key)
        total += length(v)
    end
    total > 0 || error("nothing was computed")
    return (length(c.index), c.hits + 1, c.misses - 1)
end

#= mutant value_outlives_cache
rule: use_after_move
at: length(kept)
why: The value belongs to the cache, and somebody else has it.

-    total > 0 || error("nothing was computed")
+    kept = lookup!(expensive, c, "favourite")
+    result = (length(c.index), c.hits + 1, c.misses - 1)
+    ch = Channel{Cache}(1)
+    put!(ch, c)
+    length(kept) > 0 || error("nothing was computed")
-    return (length(c.index), c.hits + 1, c.misses - 1)
+    return result
=#

#= mutant evicted_entry_given_away
rule: not_owned
at: put!(bin, old)
why: Entries refer to each other, so a single one cannot be given to another task.

-            delete!(c.index, old.key)
+            delete!(c.index, old.key)
+            bin = Channel{Entry}(1)
+            put!(bin, old)
=#

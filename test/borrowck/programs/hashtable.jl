# entry: main(50)
# bench: main(20000)
# result: (3, 50, 17)
# about: Word count with a hash table that is written by hand: open addressing, growth, and a top list.

mutable struct Table
    keys::Vector{String}
    counts::Vector{Int}
    used::Int
end
@borrowck Table(capacity::Int) = Table(fill("", capacity), zeros(Int, capacity), 0)

@borrowck function slot(t::Table, key::String)
    n = length(t.keys)
    i = Int(hash(key) % UInt(n)) + 1
    while t.counts[i] != 0 && t.keys[i] != key
        i = i == n ? 1 : i + 1
    end
    return i
end

@own t=:mut function grow!(t::Table)
    keys, counts = t.keys, t.counts
    n = 2 * length(keys)
    t.keys = fill("", n)
    t.counts = zeros(Int, n)
    for (key, count) in zip(keys, counts)
        count == 0 && continue
        i = slot(t, key)
        t.keys[i] = key
        t.counts[i] = count
    end
    return nothing
end

@own t=:mut function increment!(t::Table, key::String)
    2 * (t.used + 1) > length(t.keys) && grow!(t)
    i = slot(t, key)
    if t.counts[i] == 0
        t.keys[i] = key
        t.used += 1
    end
    t.counts[i] += 1
    return nothing
end

@borrowck count_of(t::Table, key::String) = t.counts[slot(t, key)]

@borrowck function top(t::Table, n::Int)
    entries = Tuple{Int,String}[]
    for i in eachindex(t.keys)
        t.counts[i] > 0 && push!(entries, (-t.counts[i], t.keys[i]))
    end
    sort!(entries)
    return [key for (_, key) in entries[1:min(n, length(entries))]]
end

@borrowck function words(n::Int)
    base = split("the quick brown fox jumps over the lazy dog and the cat")
    out = String[]
    for i in 1:n
        push!(out, String(base[mod1(i * i, length(base))]))
        i % 10 == 0 && push!(out, string("rare", i))
    end
    return out
end

@borrowck function main(n::Int)
    t = Table(4)
    text = join(words(n), " ")
    total = 0
    for w in eachsplit(text, ' ')
        increment!(t, String(w))
        total += 1
    end
    best = top(t, 3)
    length(best) == 3 || error("not enough words")
    sum(t.counts) == total || error("lost some words")
    return (count_of(t, "quick") + count_of(t, "missing") + length(best), n, count_of(t, "the"))
end

#= mutant wrong_slot
rule: bounds
at: @inbounds
demo: any(i -> (try slot(Table(1), string("a", i)) > 1 catch; true end), 1:100)
why: The slot can be one behind the end of the table.

-    i = Int(hash(key) % UInt(n)) + 1
-    while t.counts[i] != 0 && t.keys[i] != key
+    i = Int(hash(key) % UInt(n)) + 2
+    while @inbounds(t.counts[i]) != 0 && t.keys[i] != key
=#

#= mutant concurrent_count
rule: use_after_move
at: isodd(total) && increment!(t, String(w))
demo: any(_ -> (try main(3000); false catch; true end), 1:100)
why: Two tasks count half of the words each, in the same table.

-    for w in eachsplit(text, ' ')
-        increment!(t, String(w))
-        total += 1
-    end
+    task = Threads.@spawn begin
+        i = 0
+        for w in eachsplit(text, ' ')
+            iseven(i) && increment!(t, String(w))
+            i += 1
+        end
+    end
+    for w in eachsplit(text, ' ')
+        isodd(total) && increment!(t, String(w))
+        total += 1
+    end
+    wait(task)
=#

const ABOUT = "count words and group their positions with dictionaries that are filled from empty"
const EXPECT = "little: strings, small vectors; tables that grow get no hint"
const SIZES = [:medium => ((50, 2), (20_000, 250))]

@borrowck function text(n::Int, seed::UInt64)
    words = String[]
    s = seed
    for _ in 1:n
        s = lcg(s)
        push!(words, string("w", (s >> 33) % 4000))
    end
    return words
end

@borrowck function count_words(words::Vector{String})
    counts = Dict{String,Int}()
    for w in words
        counts[w] = get(counts, w, 0) + 1
    end
    return counts
end

@borrowck function positions(words::Vector{String})
    d = Dict{String,Vector{Int}}()
    for i in eachindex(words)
        push!(get!(() -> Int[], d, words[i]), i)
    end
    return d
end

@borrowck function run(n::Int, rounds::Int)
    total = 0
    seed = UInt64(1)
    for _ in 1:rounds
        seed = lcg(seed)
        words = text(n, seed)
        counts = count_words(words)
        total += maximum(values(counts))
        total += maximum(length, values(positions(words)))
    end
    return total
end

# The tables are three buffers each, of which two hold plain data
function release_table!(slots, vals)
    a = Vector{UInt8}(undef, 0); setfield!(a, :ref, memoryref(slots)); release!(a)
    if vals isa Memory{Int}
        b = Vector{Int}(undef, 0); setfield!(b, :ref, memoryref(vals)); release!(b)
    end
end
function released(n, rounds)
    total = 0
    seed = UInt64(1)
    for _ in 1:rounds
        seed = lcg(seed)
        words = text(n, seed)
        counts = Dict{String,Int}()
        for w in words
            slots, vals = counts.slots, counts.vals
            counts[w] = get(counts, w, 0) + 1
            counts.slots === slots || release_table!(slots, vals)
        end
        total += maximum(values(counts))
        release_table!(counts.slots, counts.vals)
        d = Dict{String,Vector{Int}}()
        for i in eachindex(words)
            slots = d.slots
            push!(get!(() -> Int[], d, words[i]), i)
            d.slots === slots || release_table!(slots, nothing)
        end
        total += maximum(length, values(d))
        release_table!(d.slots, nothing)
    end
    return total
end

function inplace(n, rounds) # tables are reused, positions are only counted
    total = 0
    seed = UInt64(1)
    words = String[]
    counts = Dict{String,Int}()
    for _ in 1:rounds
        seed = lcg(seed)
        empty!(words); empty!(counts)
        s = seed
        for _ in 1:n
            s = lcg(s)
            push!(words, string("w", (s >> 33) % 4000))
        end
        for w in words
            counts[w] = get(counts, w, 0) + 1
        end
        total += 2 * maximum(values(counts))
    end
    return total
end

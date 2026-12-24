const ABOUT = "queries on a large index of small objects; every query makes temporary vectors"
const EXPECT = "large gain: each collection that is avoided could have marked the index"
const SIZES = [:medium => ((1, 100, 10), (1, 3_000_000, 100_000)), :static => ((0, 100, 10), (0, 3_000_000, 100_000))]

mutable struct Record
    const key::Int
    value::Float64
    next::Union{Nothing,Record}
end

@borrowck function build(n::Int)
    index = Vector{Record}()
    for i in 1:n
        r = Record(i, i % 100, nothing)
        push!(index, r)
    end
    return index
end

@borrowck function query(index::Vector{Record}, from::Int, n::Int)
    values = [index[(from + 7i) % length(index) + 1].value for i in 1:n]
    mean = sum(values) / n
    d = values .- mean
    return sqrt(sum(d .* d) / n)
end

# One object is replaced in some of the queries, or in none. Such a store makes the next collection read the whole index
# again (a vector of 3 million references), even if that collection only looks at young objects.
@own index=:mut function update!(index::Vector{Record}, q::Int)
    k = (q * 7919) % length(index) + 1
    index[k] = Record(k, q % 100, nothing)
    return nothing
end

@borrowck function run(every::Int, n::Int, queries::Int)
    index = build(n)
    total = 0.0
    for q in 1:queries
        total += query(index, q * 31, 2_000)
        every > 0 && q % every == 0 && update!(index, q)
    end
    return total
end

function query_released(index, from, n)
    values = [index[(from + 7i) % length(index) + 1].value for i in 1:n]
    mean = sum(values) / n
    d = values .- mean; release!(values)
    t = d .* d; release!(d)
    r = sqrt(sum(t) / n); release!(t)
    return r
end
function released(every, n, queries)
    index = build(n)
    total = 0.0
    for q in 1:queries
        total += query_released(index, q * 31, 2_000)
        every > 0 && q % every == 0 && update!(index, q)
    end
    return total
end

function inplace(every, n, queries)
    index = build(n)
    total = 0.0
    v = zeros(2_000)
    for q in 1:queries
        for i in 1:2_000
            v[i] = index[(q * 31 + 7i) % length(index) + 1].value
        end
        mean = sum(v) / 2_000
        v .= (v .- mean) .* (v .- mean)
        total += sqrt(sum(v) / 2_000)
        every > 0 && q % every == 0 && update!(index, q)
    end
    return total
end

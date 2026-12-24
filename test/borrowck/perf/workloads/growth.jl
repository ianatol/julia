const ABOUT = "run-length coding: all results are vectors that grow with push!, starting empty"
const EXPECT = "none for the program as it is: the old buffers of growing vectors get no hint"
const SIZES = [:medium => ((100, 3), (50_000, 2_000))]

@borrowck function data(n::Int, seed::UInt64)
    v = UInt8[]
    s = seed
    x = 0x00
    for _ in 1:n
        s = lcg(s)
        s >> 62 == 0 && (x = UInt8((s >> 40) % 256))
        push!(v, x)
    end
    return v
end

@borrowck function encode(v::Vector{UInt8})
    values = UInt8[]
    counts = Int[]
    for x in v
        if !isempty(values) && last(values) == x
            counts[end] += 1
        else
            push!(values, x)
            push!(counts, 1)
        end
    end
    return (values, counts)
end

@borrowck function decode(values::Vector{UInt8}, counts::Vector{Int})
    v = UInt8[]
    for i in eachindex(values)
        for _ in 1:counts[i]
            push!(v, values[i])
        end
    end
    return v
end

@borrowck function run(n::Int, rounds::Int)
    total = 0
    seed = UInt64(1)
    for _ in 1:rounds
        seed = lcg(seed)
        v = data(n, seed)
        values, counts = encode(v)
        w = decode(values, counts)
        w == v || error("wrong")
        total += length(values)
    end
    return total
end

function data_released(n, seed)
    v = UInt8[]
    s = seed
    x = 0x00
    for _ in 1:n
        s = lcg(s)
        s >> 62 == 0 && (x = UInt8((s >> 40) % 256))
        push_release!(v, x)
    end
    return v
end
function released(n, rounds)
    total = 0
    seed = UInt64(1)
    for _ in 1:rounds
        seed = lcg(seed)
        v = data_released(n, seed)
        values = UInt8[]
        counts = Int[]
        for x in v
            if !isempty(values) && last(values) == x
                counts[end] += 1
            else
                push_release!(values, x)
                push_release!(counts, 1)
            end
        end
        w = UInt8[]
        for i in eachindex(values), _ in 1:counts[i]
            push_release!(w, values[i])
        end
        w == v || error("wrong")
        total += length(values)
        release!(v, values, counts, w)
    end
    return total
end

function inplace(n, rounds)
    v, values, counts, w = UInt8[], UInt8[], Int[], UInt8[]
    total = 0
    seed = UInt64(1)
    for _ in 1:rounds
        seed = lcg(seed)
        empty!(v); empty!(values); empty!(counts); empty!(w)
        s = seed
        x = 0x00
        for _ in 1:n
            s = lcg(s)
            s >> 62 == 0 && (x = UInt8((s >> 40) % 256))
            push!(v, x)
        end
        for x in v
            if !isempty(values) && last(values) == x
                counts[end] += 1
            else
                push!(values, x)
                push!(counts, 1)
            end
        end
        for i in eachindex(values), _ in 1:counts[i]
            push!(w, values[i])
        end
        w == v || error("wrong")
        total += length(values)
    end
    return total
end

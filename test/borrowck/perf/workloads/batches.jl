const ABOUT = "statistics of batches of measurements: filter, sort a copy, group, running sums"
const EXPECT = "gain, but the scratch space of the sort is out of reach"
const SIZES = [:medium => ((100, 3), (20_000, 2_500))]

@borrowck function measurements(n::Int, seed::UInt64)
    v = Float64[]
    s = seed
    for _ in 1:n
        s = lcg(s)
        push!(v, unit(s) * 100)
    end
    return v
end

@borrowck function trimmed(v::Vector{Float64})
    s = sort(v)
    n = length(s)
    return s[n÷20+1:n-n÷20]
end

@borrowck function analyse(v::Vector{Float64})
    valid = filter(x -> x > 5.0, v)
    t = trimmed(valid)
    mean = sum(t) / length(t)
    centred = [x - mean for x in t]
    spread = sqrt(sum(abs2, centred) / length(t))
    walk = cumsum(centred)
    above = findall([x > mean for x in valid])
    return mean + spread + maximum(walk) + length(above)
end

@borrowck function run(n::Int, batches::Int)
    total = 0.0
    seed = UInt64(1)
    for b in 1:batches
        seed = lcg(seed)
        total += analyse(measurements(n, seed))
    end
    return total
end

function measurements_released(n, seed)
    v = Float64[]
    s = seed
    for _ in 1:n
        s = lcg(s)
        push_release!(v, unit(s) * 100)
    end
    return v
end
function analyse_released(v)
    valid = filter(x -> x > 5.0, v)
    s = sort(valid)
    n = length(s)
    t = s[n÷20+1:n-n÷20]; release!(s)
    mean = sum(t) / length(t)
    centred = [x - mean for x in t]; release!(t)
    spread = sqrt(sum(abs2, centred) / length(centred))
    walk = cumsum(centred); release!(centred)
    flags = [x > mean for x in valid]; release!(valid)
    above = findall(flags); release!(flags)
    r = mean + spread + maximum(walk) + length(above)
    release!(walk, above)
    return r
end
function released(n, batches)
    total = 0.0
    seed = UInt64(1)
    for b in 1:batches
        seed = lcg(seed)
        v = measurements_released(n, seed)
        total += analyse_released(v)
        release!(v)
    end
    return total
end

function inplace(n, batches)
    v, valid, scratch, t = Float64[], Float64[], Float64[], Float64[]
    total = 0.0
    seed = UInt64(1)
    for b in 1:batches
        seed = lcg(seed)
        empty!(v); empty!(valid)
        s = seed
        for _ in 1:n
            s = lcg(s)
            push!(v, unit(s) * 100)
        end
        for x in v
            x > 5.0 && push!(valid, x)
        end
        resize!(t, length(valid)); copyto!(t, valid)
        sort!(t) # its scratch space is not reused
        k = length(t)
        w = view(t, k÷20+1:k-k÷20)
        mean = sum(w) / length(w)
        spread, walk, top = 0.0, 0.0, -Inf
        for x in w
            spread += abs2(x - mean)
            walk += x - mean
            top = max(top, walk)
        end
        total += mean + sqrt(spread / length(w)) + top + count(>(mean), valid)
    end
    return total
end

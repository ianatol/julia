const ABOUT = "4 tasks simulate independent paths with vectorised steps; a collection stops all of them"
const EXPECT = "gain, larger than with one thread"
const SIZES = [:medium => ((100, 3), (5_000, 30_000))]

@borrowck function noise(n::Int, seed::UInt64)
    v = zeros(n)
    s = seed
    for i in 1:n
        s = lcg(s)
        v[i] = unit(s) - 0.5
    end
    return v
end

@borrowck function simulate(n::Int, steps::Int, seed::Int)
    x = zeros(n)
    s = UInt64(seed)
    for t in 1:steps
        s = lcg(s)
        drift = -0.01 .* x
        x = x .+ drift .+ noise(n, s)
    end
    return sum(abs.(x)) / n
end

@borrowck function run(n::Int, steps::Int)
    tasks = [Threads.@spawn(simulate(n, steps, i)) for i in 1:4]
    total = 0.0
    for t in tasks
        total += fetch(t)::Float64
    end
    return total
end

function simulate_released(n, steps, seed)
    x = zeros(n)
    s = UInt64(seed)
    for t in 1:steps
        s = lcg(s)
        drift = -0.01 .* x
        e = noise(n, s)
        x1 = x .+ drift .+ e
        release!(x, drift, e)
        x = x1
    end
    a = abs.(x)
    r = sum(a) / n
    release!(x, a)
    return r
end
released(n, steps) = sum(fetch.([Threads.@spawn(simulate_released(n, steps, i)) for i in 1:4]))

function simulate_inplace(n, steps, seed)
    x = zeros(n)
    s = UInt64(seed)
    for t in 1:steps
        s = lcg(s)
        r = s
        for i in 1:n
            r = lcg(r)
            x[i] = x[i] + (-0.01 * x[i]) + (unit(r) - 0.5)
        end
    end
    x .= abs.(x)
    return sum(x) / n
end
inplace(n, steps) = sum(fetch.([Threads.@spawn(simulate_inplace(n, steps, i)) for i in 1:4]))

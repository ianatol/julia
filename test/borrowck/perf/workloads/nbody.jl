const ABOUT = "gravitation of a few bodies, with a small Vector for each position, velocity and force"
const EXPECT = "none: vectors of 24 bytes come from pools"
const SIZES = [:medium => ((5, 10), (5, 600_000))]

@borrowck function acceleration(q::Vector{Vector{Float64}}, m::Vector{Float64}, i::Int)
    a = [0.0, 0.0, 0.0]
    for j in eachindex(q)
        j == i && continue
        d = q[j] - q[i]
        r2 = sum(d .* d) + 1e-3
        a = a + (m[j] / (r2 * sqrt(r2))) * d
    end
    return a
end

@borrowck function run(n::Int, steps::Int)
    q = [[cos(6.0i / n), sin(6.0i / n), 0.1i] for i in 1:n]
    v = [[-sin(6.0i / n), cos(6.0i / n), 0.0] for i in 1:n]
    m = [1.0 / i for i in 1:n]
    dt = 1e-3
    for _ in 1:steps
        for i in 1:n
            v[i] = v[i] + dt * acceleration(q, m, i)
        end
        for i in 1:n
            q[i] = q[i] + dt * v[i]
        end
    end
    return sum(x -> x[1] + x[2] + x[3], q)
end

released(n, steps) = run(n, steps) # nothing is large enough

function inplace(n, steps) # with tuples, which need no memory
    q = [(cos(6.0i / n), sin(6.0i / n), 0.1i) for i in 1:n]
    v = [(-sin(6.0i / n), cos(6.0i / n), 0.0) for i in 1:n]
    m = [1.0 / i for i in 1:n]
    dt = 1e-3
    for _ in 1:steps
        for i in 1:n
            a = (0.0, 0.0, 0.0)
            for j in 1:n
                j == i && continue
                d = q[j] .- q[i]
                r2 = sum(d .* d) + 1e-3
                a = a .+ (m[j] / (r2 * sqrt(r2))) .* d
            end
            v[i] = v[i] .+ dt .* a
        end
        for i in 1:n
            q[i] = q[i] .+ dt .* v[i]
        end
    end
    return sum(x -> x[1] + x[2] + x[3], q)
end

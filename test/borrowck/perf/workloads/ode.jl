const ABOUT = "vectorised RK4 for the heat equation; every step allocates 8 vectors"
const EXPECT = "gain for vectors above 2 kB, none for short ones"
const SIZES = [:medium => ((100, 10), (10_000, 15_000)), :short => ((100, 10), (100, 1_200_000)), :long => ((100, 10), (1_000_000, 60))]

@borrowck function rhs(u::Vector{Float64}, a::Float64)
    n = length(u)
    du = zeros(n)
    for i in 2:n-1
        du[i] = a * (u[i-1] - 2u[i] + u[i+1])
    end
    return du
end

@borrowck function rk4(u::Vector{Float64}, a::Float64, dt::Float64)
    k1 = rhs(u, a)
    k2 = rhs(u .+ dt / 2 .* k1, a)
    k3 = rhs(u .+ dt / 2 .* k2, a)
    k4 = rhs(u .+ dt .* k3, a)
    return u .+ dt / 6 .* (k1 .+ 2 .* k2 .+ 2 .* k3 .+ k4)
end

@borrowck function start(n::Int)
    return [sin(pi * (i - 1) / (n - 1)) for i in 1:n]
end

@borrowck function run(n::Int, steps::Int)
    u = start(n)
    for _ in 1:steps
        u = rk4(u, 0.1, 0.5)
    end
    return sum(u)
end

function rk4_released(u, a, dt)
    k1 = rhs(u, a)
    t = u .+ dt / 2 .* k1; k2 = rhs(t, a); release!(t)
    t = u .+ dt / 2 .* k2; k3 = rhs(t, a); release!(t)
    t = u .+ dt .* k3; k4 = rhs(t, a); release!(t)
    r = u .+ dt / 6 .* (k1 .+ 2 .* k2 .+ 2 .* k3 .+ k4)
    release!(k1, k2, k3, k4)
    return r
end
function released(n, steps)
    u = start(n)
    for _ in 1:steps
        v = rk4_released(u, 0.1, 0.5)
        release!(u)
        u = v
    end
    s = sum(u)
    release!(u)
    return s
end

function rhs!(du, u, a)
    n = length(u)
    length(du) == n || throw(DimensionMismatch("lengths differ"))
    du[1] = du[n] = 0.0
    for i in 2:n-1
        du[i] = a * (u[i-1] - 2u[i] + u[i+1])
    end
end
function inplace(n, steps)
    u = start(n)
    k1, k2, k3, k4, t = (similar(u) for _ in 1:5)
    a, dt = 0.1, 0.5
    for _ in 1:steps
        rhs!(k1, u, a)
        t .= u .+ dt / 2 .* k1; rhs!(k2, t, a)
        t .= u .+ dt / 2 .* k2; rhs!(k3, t, a)
        t .= u .+ dt .* k3; rhs!(k4, t, a)
        u .+= dt / 6 .* (k1 .+ 2 .* k2 .+ 2 .* k3 .+ k4)
    end
    return sum(u)
end

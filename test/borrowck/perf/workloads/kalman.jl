using LinearAlgebra
const ABOUT = "Kalman filter with 6 states, as in the textbook, with LinearAlgebra on small matrices"
const EXPECT = "none: matrices of 288 bytes come from pools"
const SIZES = [:medium => ((10,), (500_000,))]

const DT = 0.1
@borrowck model() = ([i == j ? 1.0 : (j == i + 3 ? DT : 0.0) for i in 1:6, j in 1:6], [i == j ? 1.0 : 0.0 for i in 1:3, j in 1:6])

@rejected "LinearAlgebra has no signatures" @borrowck function filter_track(F::Matrix{Float64}, H::Matrix{Float64}, steps::Int)
    x = zeros(6)
    P = Matrix(1.0I, 6, 6)
    Q = 0.01 * Matrix(1.0I, 6, 6)
    R = 0.5 * Matrix(1.0I, 3, 3)
    total = 0.0
    for t in 1:steps
        x = F * x
        P = F * P * F' + Q
        z = [sin(0.01t), cos(0.01t), 0.001 * (t % 100)]
        y = z - H * x
        S = H * P * H' + R
        K = P * H' * inv(S)
        x = x + K * y
        P = P - K * H * P
        total += x[1]
    end
    return total
end

@rejected "as `filter_track` is" @borrowck run(steps::Int) = filter_track(model()..., steps)
released(steps) = run(steps) # nothing is large enough

function inplace(steps)
    F, H = model()
    x, x1 = zeros(6), zeros(6)
    P, Q, R = Matrix(1.0I, 6, 6), 0.01 * Matrix(1.0I, 6, 6), 0.5 * Matrix(1.0I, 3, 3)
    T, z, y, S, PH, K, KH = zeros(6, 6), zeros(3), zeros(3), zeros(3, 3), zeros(6, 3), zeros(6, 3), zeros(6, 6)
    HP = zeros(3, 6)
    total = 0.0
    for t in 1:steps
        mul!(x1, F, x)
        mul!(T, F, P); mul!(P, T, F'); P .+= Q
        z[1] = sin(0.01t); z[2] = cos(0.01t); z[3] = 0.001 * (t % 100)
        mul!(y, H, x1); y .= z .- y
        mul!(HP, H, P); mul!(S, HP, H'); S .+= R
        mul!(PH, P, H'); copyto!(K, PH); mul!(K, PH, inv(S)) # `inv` allocates a little
        copyto!(x, x1); mul!(x, K, y, 1.0, 1.0)
        mul!(KH, K, H); mul!(T, KH, P); P .-= T
        total += x[1]
    end
    return total
end

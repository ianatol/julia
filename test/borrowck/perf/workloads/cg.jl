const ABOUT = "conjugate gradients for a Poisson problem, with an operator that returns a new vector"
const EXPECT = "gain"
const SIZES = [:medium => ((10, 5), (100, 14_000)), :long => ((10, 5), (600, 300))]

@borrowck function poisson(x::Vector{Float64}, n::Int)
    y = zeros(length(x))
    for j in 1:n, i in 1:n
        k = (j - 1) * n + i
        s = 4x[k]
        i > 1 && (s -= x[k-1])
        i < n && (s -= x[k+1])
        j > 1 && (s -= x[k-n])
        j < n && (s -= x[k+n])
        y[k] = s
    end
    return y
end

@own b=into(a) dotp(a::Vector{Float64}, b::Vector{Float64}) = sum(a .* b)

@borrowck function cg(b::Vector{Float64}, n::Int, iterations::Int)
    x = zeros(length(b))
    r = copy(b)
    p = copy(b)
    rr = dotp(r, r)
    for it in 1:iterations
        Ap = poisson(p, n)
        alpha = rr / dotp(p, Ap)
        x = x + alpha * p
        r = r - alpha * Ap
        new = dotp(r, r)
        if new < 1e-20 # start again, so that the amount of work is fixed
            x = zeros(length(b))
            r = copy(b)
            p = copy(b)
            new = dotp(r, r)
        else
            p = r + (new / rr) * p
        end
        rr = new
    end
    return x
end

@borrowck function run(n::Int, iterations::Int)
    b = [1.0 / (1 + i % 7) for i in 1:n*n]
    x = cg(b, n, iterations)
    return sum(x)
end

dotp_released(a, b) = (t = a .* b; s = sum(t); release!(t); s)
function released(n, iterations)
    b = [1.0 / (1 + i % 7) for i in 1:n*n]
    x = zeros(length(b))
    r = copy(b)
    p = copy(b)
    rr = dotp_released(r, r)
    for it in 1:iterations
        Ap = poisson(p, n)
        alpha = rr / dotp_released(p, Ap)
        t = alpha * p; x1 = x + t; release!(t, x); x = x1
        t = alpha * Ap; r1 = r - t; release!(t, r, Ap); r = r1
        new = dotp_released(r, r)
        if new < 1e-20
            release!(x, r, p)
            x = zeros(length(b))
            r = copy(b)
            p = copy(b)
            new = dotp_released(r, r)
        else
            t = (new / rr) * p; p1 = r + t; release!(t, p); p = p1
        end
        rr = new
    end
    s = sum(x)
    release!(b, x, r, p)
    return s
end

function poisson!(y, x, n)
    length(x) == length(y) == n * n || throw(DimensionMismatch("lengths differ"))
    for j in 1:n, i in 1:n
        k = (j - 1) * n + i
        s = 4x[k]
        i > 1 && (s -= x[k-1])
        i < n && (s -= x[k+1])
        j > 1 && (s -= x[k-n])
        j < n && (s -= x[k+n])
        y[k] = s
    end
end
function dotp_inplace(a, b, t)
    t .= a .* b # the same rounding as in the other variants
    return sum(t)
end
function inplace(n, iterations)
    b = [1.0 / (1 + i % 7) for i in 1:n*n]
    x = zeros(length(b))
    r = copy(b)
    p = copy(b)
    Ap, t = similar(b), similar(b)
    rr = dotp_inplace(r, r, t)
    for it in 1:iterations
        poisson!(Ap, p, n)
        alpha = rr / dotp_inplace(p, Ap, t)
        x .+= alpha .* p
        r .-= alpha .* Ap
        new = dotp_inplace(r, r, t)
        if new < 1e-20
            fill!(x, 0.0); r .= b; p .= b
            new = dotp_inplace(r, r, t)
        else
            p .= r .+ (new / rr) .* p
        end
        rr = new
    end
    return sum(x)
end

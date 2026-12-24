const ABOUT = "matrix exponentials by scaling and squaring, with helpers that return matrices"
const EXPECT = "small gain: the products cost more than the matrices"
const SIZES = [:medium => ((4, 3), (32, 8_000)), :large => ((4, 3), (300, 15))]

@borrowck function multiply(A::Matrix{Float64}, B::Matrix{Float64})
    m, n = size(A, 1), size(B, 2)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("inner dimensions differ"))
    C = zeros(m, n)
    for j in 1:n, k in 1:size(A, 2)
        b = B[k, j]
        for i in 1:m
            C[i, j] += A[i, k] * b
        end
    end
    return C
end

@borrowck eye(n::Int) = [i == j ? 1.0 : 0.0 for i in 1:n, j in 1:n]

@borrowck function expm(A::Matrix{Float64})
    B = A / 16.0
    S = eye(size(A, 1))
    term = eye(size(A, 1))
    for k in 1:8
        term = multiply(term, B) / k
        S = S + term
    end
    for _ in 1:4
        S = multiply(S, S)
    end
    return S
end

@borrowck generator(n::Int, c::Int) = [i == j ? -1.0 : (abs(i - j) == 1 ? 0.4 : 0.1 * ((i + j + c) % 3) / n) for i in 1:n, j in 1:n]

@borrowck function run(n::Int, count::Int)
    total = 0.0
    for c in 1:count
        total += sum(expm(generator(n, c)))
    end
    return total
end

function expm_released(A)
    B = A / 16.0
    S = eye(size(A, 1))
    term = eye(size(A, 1))
    for k in 1:8
        t = multiply(term, B); release!(term)
        term = t / k; release!(t)
        S1 = S + term; release!(S); S = S1
    end
    release!(B, term)
    for _ in 1:4
        S1 = multiply(S, S); release!(S); S = S1
    end
    return S
end
function released(n, count)
    total = 0.0
    for c in 1:count
        G = generator(n, c)
        E = expm_released(G); release!(G)
        total += sum(E); release!(E)
    end
    return total
end

function multiply!(C, A, B)
    m, n = size(A, 1), size(B, 2)
    size(A, 2) == size(B, 1) && size(C) == (m, n) || throw(DimensionMismatch("sizes differ"))
    fill!(C, 0.0)
    for j in 1:n, k in 1:size(A, 2)
        b = B[k, j]
        for i in 1:m
            C[i, j] += A[i, k] * b
        end
    end
end
function identity!(A)
    fill!(A, 0.0)
    for i in axes(A, 1); A[i, i] = 1.0; end
end
function inplace(n, count)
    total = 0.0
    A, S, term, t = (zeros(n, n) for _ in 1:4)
    for c in 1:count
        for j in 1:n, i in 1:n
            A[i, j] = (i == j ? -1.0 : (abs(i - j) == 1 ? 0.4 : 0.1 * ((i + j + c) % 3) / n)) / 16.0
        end
        identity!(S); identity!(term)
        for k in 1:8
            multiply!(t, term, A)
            term .= t ./ k
            S .+= term
        end
        for _ in 1:4
            multiply!(t, S, S)
            S, t = t, S
        end
        total += sum(S)
    end
    return total
end

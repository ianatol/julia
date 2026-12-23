# entry: main(20)
# bench: main(150)
# result: 286744.0
# about: Dense linear algebra: matrix product with a transposed copy, powers by repeated squaring, and a solver.

@borrowck function transposed(A::Matrix{Float64})
    m, n = size(A)
    B = Matrix{Float64}(undef, n, m)
    for j in 1:n, i in 1:m
        B[j, i] = A[i, j]
    end
    return B
end

@own C=:mut function multiply!(C::Matrix{Float64}, A::Matrix{Float64}, B::Matrix{Float64})
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("inner dimensions differ"))
    size(C) == (size(A, 1), size(B, 2)) || throw(DimensionMismatch("the result has the wrong size"))
    At = transposed(A)
    for j in axes(B, 2), i in axes(A, 1)
        s = 0.0
        for k in axes(At, 1)
            s += At[k, i] * B[k, j]
        end
        C[i, j] = s
    end
    return nothing
end

@borrowck function multiply(A::Matrix{Float64}, B::Matrix{Float64})
    C = zeros(size(A, 1), size(B, 2))
    multiply!(C, A, B)
    return C
end

@borrowck function power(A::Matrix{Float64}, k::Int)
    n = size(A, 1)
    R = [i == j ? 1.0 : 0.0 for i in 1:n, j in 1:n]
    base = copy(A)
    while k > 0
        if isodd(k)
            R = multiply(R, base)
        end
        base = multiply(base, base)
        k >>= 1
    end
    return R
end

# Gaussian elimination with partial pivoting. Overwrites both arguments.
@own A=:mut b=:mut function solve!(A::Matrix{Float64}, b::Vector{Float64})
    n = length(b)
    for c in 1:n
        p = c
        for r in c+1:n
            abs(A[r, c]) > abs(A[p, c]) && (p = r)
        end
        A[p, c] == 0 && error("the matrix is singular")
        if p != c
            for k in 1:n
                A[c, k], A[p, k] = A[p, k], A[c, k]
            end
            b[c], b[p] = b[p], b[c]
        end
        for r in c+1:n
            f = A[r, c] / A[c, c]
            for k in c:n
                A[r, k] -= f * A[c, k]
            end
            b[r] -= f * b[c]
        end
    end
    for r in n:-1:1
        s = b[r]
        for k in r+1:n
            s -= A[r, k] * b[k]
        end
        b[r] = s / A[r, r]
    end
    return nothing
end

@borrowck function main(n::Int)
    A = [i == j ? 3.0 : (abs(i - j) == 1 ? 1.0 : 0.0) for i in 1:n, j in 1:n]
    P = power(A, 5)
    x = [Float64(i) for i in 1:n]
    b = [sum(P[i, j] * x[j] for j in 1:n) for i in 1:n]
    solve!(P, b)
    err = maximum(abs(b[i] - x[i]) for i in 1:n)
    err < 1e-3 || error("the solution is wrong by ", err)
    Q = power(A, 6)
    return round(sum(Q))
end

#= mutant in_place
rule: aliased_arguments
at: multiply!(base, base, base)
demo: (try main(20) != 286744.0 catch; true end)
why: The result overwrites an operand while it is still read.

-        base = multiply(base, base)
+        multiply!(base, base, base)
=#

#= mutant off_by_one
rule: bounds
at: @inbounds
demo: (C = zeros(1, 1); A = fill(1.0, 1, 1); any(_ -> (GC.gc(false); multiply!(C, A, A); C[1] != 1.0), 1:1000))
why: Reads behind the end of the array.

-            s += At[k, i] * B[k, j]
+            s += @inbounds At[k + 1, i] * B[k, j]
=#

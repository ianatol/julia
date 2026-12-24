const ABOUT = "game of life with two boards that are reused: hardly any garbage"
const EXPECT = "none: nothing to free. Shows the cost of hints, if any"
const SIZES = [:medium => ((8, 2), (1024, 4_000))]

@own new=:mut function step!(new::Matrix{UInt8}, old::Matrix{UInt8})
    n = size(old, 1)
    size(new) == size(old) == (n, n) || throw(DimensionMismatch("boards"))
    for j in 2:n-1, i in 2:n-1
        s = old[i-1, j-1] + old[i, j-1] + old[i+1, j-1] + old[i-1, j] + old[i+1, j] + old[i-1, j+1] + old[i, j+1] + old[i+1, j+1]
        new[i, j] = s == 3 || (s == 2 && old[i, j] == 0x01) ? 0x01 : 0x00
    end
    return nothing
end

@borrowck function run(n::Int, steps::Int)
    a = zeros(UInt8, n, n)
    b = zeros(UInt8, n, n)
    s = UInt64(1)
    for i in eachindex(a)
        s = lcg(s)
        a[i] = UInt8(s >> 63)
    end
    for _ in 1:steps÷2
        step!(b, a)
        step!(a, b)
    end
    return sum(a)
end
released(n, steps) = run(n, steps)
inplace(n, steps) = run(n, steps)

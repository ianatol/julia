const ABOUT = "power spectrum of a signal by sliding windows, with a textbook recursive FFT on array slices"
const EXPECT = "small gain: most of the garbage is in short arrays at the bottom of the recursion"
const SIZES = [:medium => ((256, 2_000), (4096, 1_500_000))]

@borrowck function fft(x::Vector{ComplexF64})
    n = length(x)
    n == 1 && return copy(x)
    even = fft(x[1:2:n])
    odd = fft(x[2:2:n])
    t = [cispi(-2 * (k - 1) / n) * odd[k] for k in 1:n÷2]
    return vcat(even .+ t, even .- t)
end

@borrowck function hann(n::Int)
    return [0.5 - 0.5 * cospi(2 * (i - 1) / n) for i in 1:n]
end

@borrowck function signal(n::Int)
    return [sin(0.05 * i) + 0.5 * sin(0.21 * i) for i in 1:n]
end

@borrowck function run(w::Int, n::Int)
    x = signal(n)
    window = hann(w)
    power = zeros(w)
    for s in 1:w÷2:n-w+1
        segment = x[s:s+w-1] .* window
        spectrum = fft(ComplexF64.(segment))
        power = power .+ abs2.(spectrum)
    end
    return sum(power)
end

function fft_released(x)
    n = length(x)
    n == 1 && return copy(x)
    a = x[1:2:n]; even = fft_released(a); release!(a)
    a = x[2:2:n]; odd = fft_released(a); release!(a)
    t = [cispi(-2 * (k - 1) / n) * odd[k] for k in 1:n÷2]
    p, q = even .+ t, even .- t
    release!(even, odd, t)
    r = vcat(p, q)
    release!(p, q)
    return r
end
function released(w, n)
    x = signal(n)
    window = hann(w)
    power = zeros(w)
    for s in 1:w÷2:n-w+1
        t = x[s:s+w-1]
        segment = t .* window; release!(t)
        c = ComplexF64.(segment); release!(segment)
        spectrum = fft_released(c); release!(c)
        t = abs2.(spectrum); release!(spectrum)
        p = power .+ t; release!(t, power)
        power = p
    end
    s = sum(power)
    release!(x, window, power)
    return s
end

# iterative, in place
function fft!(x, twiddle)
    n = length(x)
    j = 1
    for i in 1:n-1
        i < j && ((x[i], x[j]) = (x[j], x[i]))
        m = n >> 1
        while m >= 1 && j > m
            j -= m
            m >>= 1
        end
        j += m
    end
    len = 2
    while len <= n
        half, step = len ÷ 2, n ÷ len
        for s in 1:len:n, k in 0:half-1
            t = twiddle[k*step+1] * x[s+k+half]
            x[s+k+half] = x[s+k] - t
            x[s+k] += t
        end
        len *= 2
    end
end
function inplace(w, n)
    x = signal(n)
    window = hann(w)
    power = zeros(w)
    twiddle = [cispi(-2 * k / w) for k in 0:w÷2-1]
    c = Vector{ComplexF64}(undef, w)
    for s in 1:w÷2:n-w+1
        c .= view(x, s:s+w-1) .* window
        fft!(c, twiddle)
        power .+= abs2.(c)
    end
    return sum(power)
end

# entry: main()
# verdict: no_violations
# hint: smooth out
# why: `smooth` only reads the borrowed array and owns `out`. The buffer of `out` is dead after `sum`, so a hint goes
#      there. `main` still uses `v` after the call.

@own v=:borrow function smooth(v::Vector{Float64}, k::Int)
    out = zeros(length(v))
    for i in eachindex(v)
        s = 0.0
        for j in max(1, i - k):min(length(v), i + k)
            s += v[j]
        end
        out[i] = s
    end
    return sum(out)
end

@borrowck function main()
    v = [1.0, 2.0, 3.0]
    return smooth(v, 1) + v[1]
end

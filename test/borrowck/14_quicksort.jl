# entry: main()
# verdict: no_violations
# why: Recursion needs no more than the signature. The array is lent on, and never given away.

@own v=:mut function quicksort!(v::Vector{Int}, lo::Int, hi::Int)
    lo < hi || return nothing
    pivot = v[hi]
    i = lo
    for j in lo:(hi - 1)
        if v[j] < pivot
            v[i], v[j] = v[j], v[i]
            i += 1
        end
    end
    v[i], v[hi] = v[hi], v[i]
    quicksort!(v, lo, i - 1)
    quicksort!(v, i + 1, hi)
    return nothing
end

@borrowck function main()
    v = [3, 1, 2]
    quicksort!(v, 1, 3)
    return v[1]
end

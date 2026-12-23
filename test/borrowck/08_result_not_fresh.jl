# entry: main()
# verdict: rejected
# rule: signature
# at: return a
# why: Without a `ret`, the signature promises a fresh result, but the result may be the argument. If this were accepted,
#      `main` could give `a` to a task while it still uses `v`.

@own a=:borrow function larger(a::Vector{Int}, n::Int)
    if length(a) >= n
        return a
    end
    return zeros(Int, n)
end

@borrowck function main()
    v = [1, 2, 3]
    a = larger(v, 2)
    t = Threads.@spawn begin
        a[1] = 5
        nothing
    end
    x = v[1]
    wait(t)
    return x
end

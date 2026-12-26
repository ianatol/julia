# entry: main()
# verdict: no_violations
# hint: main m
# no-hint: squares out
# why: The result of `window` borrows from `v`, as declared, and is used only while `m` is alive. `squares` returns an
#      array that shares its buffer with `out`, so there is no hint in it. `main` can release the buffer after `second`.

struct Window
    data::Vector{Int}
    lo::Int
end

@own data=:borrow ret=:data window(data::Vector{Int}, lo::Int) = Window(data, lo)

@own w=:borrow second(w::Window) = w.data[w.lo + 1]

@own ret=:fresh function squares(n::Int)
    out = Vector{Int}(undef, n)
    for i in 1:n
        out[i] = i * i
    end
    return reshape(out, n)
end

@borrowck function main()
    m = squares(1000)
    w = window(m, 3)
    return second(w)
end

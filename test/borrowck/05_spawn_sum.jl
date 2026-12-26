# entry: main()
# verdict: no_violations
# hint: main v
# no-hint: main a
# why: Each task gets an array of its own, and hands back a plain number. `v` is dead once both parts are copied. `a` was
#      moved to a task, so `main` may not release it.

@own v=:borrow function part(v::Vector{Int}, lo::Int, hi::Int)
    w = Vector{Int}(undef, hi - lo + 1)
    for i in lo:hi
        w[i - lo + 1] = v[i]
    end
    return w
end

@borrowck function main()
    v = collect(1:1000)
    a = part(v, 1, 500)
    b = part(v, 501, 1000)
    ta = Threads.@spawn sum(a)
    tb = Threads.@spawn sum(b)
    return fetch(ta) + fetch(tb)
end

# entry: main()
# verdict: no_violations
# why: `Locked` owns the array, and hands it out to one task at a time. The functions get it as a `:mut` borrow, and
#      return nothing that refers to it.

@borrowck function add(l::Locked{Vector{Int}}, n::Int)
    for i in 1:n
        with_lock(l) do v
            push!(v, i)
            nothing
        end
    end
    return nothing
end

@borrowck function main()
    l = Locked(Int[])
    a = Threads.@spawn add(l, 100)
    b = Threads.@spawn add(l, 100)
    wait(a)
    wait(b)
    return with_lock(length, l)
end

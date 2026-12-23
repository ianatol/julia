# entry: main()
# verdict: rejected
# rule: use_after_move
# at: push!(v, 2)
# why: The task owns what it captured. `push!` in two tasks at once races on the size and on the buffer of `v`.

@borrowck function main()
    v = [1]
    t = Threads.@spawn begin
        push!(v, 1)
        nothing
    end
    push!(v, 2)
    wait(t)
    return 0
end

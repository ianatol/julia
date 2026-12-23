# entry: main()
# verdict: rejected
# rule: use_after_move
# at: length(v)
# why: The exception may come after `v` was handed to the task, so the handler must not use it.

@own v=:move function start(v::Vector{Int}, n::Int)
    t = Threads.@spawn begin
        push!(v, 1)
        nothing
    end
    n > 0 && throw(ArgumentError("too late"))
    wait(t)
    return 0
end

@borrowck function main()
    v = [1, 2, 3]
    try
        return start(v, 1)
    catch
        return length(v)
    end
end

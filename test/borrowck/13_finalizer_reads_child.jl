# entry: main()
# verdict: rejected
# rule: finalizer
# at: push!(l.lines, 0)
# why: `keep` still uses the array when the collector finds the `Log` unreachable. The finalizer then runs at any
#      allocation, possibly in the middle of the `push!` in `main`.

mutable struct Log
    lines::Vector{Int}
end

function flush_log(l::Log)
    push!(l.lines, 0)
    return nothing
end

@borrowck function main()
    keep = Int[]
    l = Log(keep)
    finalizer(flush_log, l)
    for i in 1:1000
        push!(keep, i)
    end
    return length(keep)
end

# entry: main()
# verdict: rejected
# rule: dangling_pointer
# at: unsafe_load(p)
# why: `push!` may replace the buffer of `v`. `GC.@preserve v` keeps the array alive, but not its old buffer.

@borrowck function main()
    v = collect(1:1000)
    GC.@preserve v begin
        p = checked_pointer(v, 1)
        push!(v, 1)
        return unsafe_load(p)
    end
end

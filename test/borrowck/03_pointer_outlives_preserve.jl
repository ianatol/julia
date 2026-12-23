# entry: main()
# verdict: rejected
# rule: dangling_pointer
# at: unsafe_load(p)
# why: The region that kept the buffer alive is over. The collector may take `v`, which is not used again.

@borrowck function main()
    v = fill(7, 1000)
    p = GC.@preserve v checked_pointer(v, 1)
    GC.gc()
    return unsafe_load(p)
end

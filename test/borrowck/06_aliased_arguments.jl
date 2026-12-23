# entry: main()
# verdict: rejected
# rule: aliased_arguments
# at: append_all!(v, v)
# why: `append_all!` was checked under the assumption that a `:mut` argument is distinct from the others: it holds a
#      pointer into `src` while it grows `dst`.

@own dst=:mut src=:borrow function append_all!(dst::Vector{Int}, src::Vector{Int})
    GC.@preserve src begin
        p = checked_pointer(src, 1)
        for i in 1:length(src)
            push!(dst, src[i])
        end
        return unsafe_load(p)
    end
end

@borrowck function main()
    v = collect(1:1000)
    return append_all!(v, v)
end

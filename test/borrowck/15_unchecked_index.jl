# entry: main()
# verdict: rejected
# rule: bounds
# at: v[i]
# why: Nothing shows that `i` is a valid index. Without `@inbounds`, this is accepted, and throws.

@own v=:borrow pick(v::Vector{Int}, i::Int) = @inbounds v[i]

@borrowck function main()
    v = [1, 2, 3]
    return pick(v, 10^6)
end

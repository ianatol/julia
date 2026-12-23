# entry: main()
# verdict: rejected
# rule: shared_state
# at: push!(SEEN, n)
# why: Any task can reach a global, and `Vector` is neither immutable nor synchronized. `const SEEN = Locked(Int[])`
#      would be accepted.

const SEEN = Int[]

@borrowck function note(n::Int)
    push!(SEEN, n)
    return length(SEEN)
end

@borrowck main() = note(1)

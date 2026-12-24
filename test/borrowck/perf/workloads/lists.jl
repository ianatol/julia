const ABOUT = "linked lists as in functional programs: map, filter and reverse make new lists"
const EXPECT = "none: small objects get no hint"
const SIZES = [:medium => ((10, 3), (1_000, 40_000))]

struct Cons
    head::Int
    tail::Union{Nothing,Cons}
end

@borrowck function range_list(n::Int)
    l = nothing
    for i in n:-1:1
        l = Cons(i, l)
    end
    return l
end
@borrowck function reversed(l::Union{Nothing,Cons})
    r = nothing
    while l !== nothing
        r = Cons(l.head, r)
        l = l.tail
    end
    return r
end
@borrowck function squares(l::Union{Nothing,Cons})
    r = nothing
    while l !== nothing
        r = Cons(l.head * l.head, r)
        l = l.tail
    end
    return reversed(r)
end
@borrowck function odds(l::Union{Nothing,Cons})
    r = nothing
    while l !== nothing
        isodd(l.head) && (r = Cons(l.head, r))
        l = l.tail
    end
    return reversed(r)
end
@borrowck function total(l::Union{Nothing,Cons})
    s = 0
    while l !== nothing
        s += l.head
        l = l.tail
    end
    return s
end

@borrowck function run(n::Int, rounds::Int)
    s = 0
    for _ in 1:rounds
        s += total(odds(squares(range_list(n))))
    end
    return s
end

released(n, rounds) = run(n, rounds) # nothing is large enough

function inplace(n, rounds) # with vectors that are reused
    a, b = Int[], Int[]
    s = 0
    for _ in 1:rounds
        empty!(a); empty!(b)
        for i in 1:n; push!(a, i); end
        for i in 1:n; a[i] = a[i] * a[i]; end
        for x in a; isodd(x) && push!(b, x); end
        s += sum(b)
    end
    return s
end

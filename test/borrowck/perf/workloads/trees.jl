const ABOUT = "binary trees: build and walk many short-lived trees while a large one stays alive"
const EXPECT = "none: small objects get no hint"
const SIZES = [:medium => ((4,), (20,))]

struct Tree
    left::Union{Nothing,Tree}
    right::Union{Nothing,Tree}
end

@rejected "constant folding makes a literal of the leaf" @borrowck function build(d::Int)
    return d == 0 ? Tree(nothing, nothing) : Tree(build(d - 1), build(d - 1))
end
@borrowck function check(t::Tree)
    l, r = t.left, t.right
    return l === nothing || r === nothing ? 1 : 1 + check(l) + check(r)
end

@rejected "as `build` is" @borrowck function run(depth::Int)
    keep = build(depth)
    total = 0
    for d in 4:4:depth
        for _ in 1:1<<(depth - d + 4)
            total += check(build(d))
        end
    end
    return total + check(keep)
end

released(depth) = run(depth) # nothing is large enough

# nodes in one array, used as a stack
function build!(l, r, top, d)
    if d == 0
        top += 1
        l[top] = r[top] = 0
        return top
    end
    a = build!(l, r, top, d - 1)
    b = build!(l, r, a, d - 1)
    l[b+1] = a; r[b+1] = b
    return b + 1
end
check(l, r, i) = l[i] == 0 ? 1 : 1 + check(l, r, l[i]) + check(l, r, r[i])
function inplace(depth)
    n = 2^(depth + 1)
    kl, kr, l, r = (zeros(Int32, n) for _ in 1:4)
    keep = build!(kl, kr, 0, depth)
    total = 0
    for d in 4:4:depth
        for _ in 1:1<<(depth - d + 4)
            total += check(l, r, build!(l, r, 0, d))
        end
    end
    return total + check(kl, kr, keep)
end

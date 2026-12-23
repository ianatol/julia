# entry: main(100)
# bench: main(20000)
# result: (100, 50, 1275)
# about: A binary search tree with insertion, deletion and in-order traversal, and a doubly linked queue.

mutable struct Node
    key::Int
    left::Union{Nothing,Node}
    right::Union{Nothing,Node}
end
mutable struct Tree
    root::Union{Nothing,Node}
    size::Int
end
@borrowck Tree() = Tree(nothing, 0)

@own t=:mut function insert!(t::Tree, key::Int)
    new = Node(key, nothing, nothing)
    n = t.root
    if n === nothing
        t.root = new
        t.size += 1
        return true
    end
    while true
        key == n.key && return false
        next = key < n.key ? n.left : n.right
        if next === nothing
            if key < n.key
                n.left = new
            else
                n.right = new
            end
            t.size += 1
            return true
        end
        n = next
    end
end

@own n=:mut ret=:n function without(n::Union{Nothing,Node}, key::Int)
    n === nothing && return nothing
    if key < n.key
        n.left = without(n.left, key)
        return n
    elseif key > n.key
        n.right = without(n.right, key)
        return n
    end
    l, r = n.left, n.right
    l === nothing && return r
    r === nothing && return l
    m = r
    while true
        next = m.left
        next === nothing && break
        m = next
    end
    n.key = m.key
    n.right = without(r, m.key)
    return n
end
@own t=:mut function delete!(t::Tree, key::Int)
    t.root = without(t.root, key)
    t.size -= 1
    return nothing
end

@own f=:mut function visit(f, n::Union{Nothing,Node})
    n === nothing && return nothing
    visit(f, n.left)
    f(n.key)
    visit(f, n.right)
    return nothing
end

@own t=:move function sorted_keys(t::Tree)
    out = Int[]
    visit(k -> push!(out, k), t.root)
    return out
end

mutable struct Link
    const value::Int
    prev::Union{Nothing,Link}
    next::Union{Nothing,Link}
end
mutable struct Queue
    first::Union{Nothing,Link}
    last::Union{Nothing,Link}
end
@own q=:mut function enqueue!(q::Queue, x::Int)
    l = Link(x, q.last, nothing)
    old = q.last
    if old === nothing
        q.first = l
    else
        old.next = l
    end
    q.last = l
    return nothing
end
@own q=:mut function dequeue!(q::Queue)
    l = q.first
    l === nothing && throw(ArgumentError("the queue is empty"))
    q.first = l.next
    next = l.next
    if next === nothing
        q.last = nothing
    else
        next.prev = nothing
    end
    return l.value
end

@borrowck function main(n::Int)
    t = Tree()
    for i in 1:n
        insert!(t, mod(i * 7919, 1000003))
    end
    size = t.size
    for i in 1:n÷2
        delete!(t, mod(2i * 7919, 1000003))
    end
    q = Queue(nothing, nothing)
    for i in 1:50
        enqueue!(q, i)
    end
    s = 0
    while q.first !== nothing
        s += dequeue!(q)
    end
    keys = sorted_keys(t)
    issorted(keys) || error("not sorted")
    return (size, length(keys), s)
end

#= mutant given_away
rule: use_after_move
at: delete!(t,
why: The tree belongs to whoever takes it out of the channel, and this task still changes it.

-    size = t.size
+    size = t.size
+    ch = Channel{Tree}(1)
+    put!(ch, t)
=#

#= mutant after_consumption
rule: use_after_move
at: return (t.size
why: `sorted_keys` takes the tree. That it leaves it intact today is not part of its signature.

-    return (size, length(keys), s)
+    return (t.size, length(keys), s)
=#

#= mutant lost_node
rule: signature
at: return n
why: The result is a part of the tree, and the signature does not say so.

-@own n=:mut ret=:n function without(n::Union{Nothing,Node}, key::Int)
+@own n=:mut function without(n::Union{Nothing,Node}, key::Int)
=#

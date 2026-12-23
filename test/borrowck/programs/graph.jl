# entry: main(30)
# bench: main(400)
# result: (900, 58, 1682)
# about: A weighted graph with adjacency lists: breadth-first search, shortest paths with a binary heap.

struct Edge
    to::Int
    weight::Int
end
struct Graph
    edges::Vector{Vector{Edge}}
end
@borrowck Graph(n::Int) = Graph([Edge[] for _ in 1:n])
@own g=:mut function connect!(g::Graph, a::Int, b::Int, w::Int)
    push!(g.edges[a], Edge(b, w))
    push!(g.edges[b], Edge(a, w))
    return nothing
end

@borrowck function grid(n::Int)
    g = Graph(n * n)
    at(i, j) = (i - 1) * n + j
    for i in 1:n, j in 1:n
        i < n && connect!(g, at(i, j), at(i + 1, j), 1 + (i * j) % 3)
        j < n && connect!(g, at(i, j), at(i, j + 1), 28 + (i + j) % 3)
    end
    return g
end

@borrowck function distances(g::Graph, start::Int)
    dist = fill(-1, length(g.edges))
    dist[start] = 0
    queue = [start]
    while !isempty(queue)
        v = popfirst!(queue)
        for e in g.edges[v]
            if dist[e.to] < 0
                dist[e.to] = dist[v] + 1
                push!(queue, e.to)
            end
        end
    end
    return dist
end

@own heap=:mut function heap_push!(heap::Vector{Tuple{Int,Int}}, x::Tuple{Int,Int})
    push!(heap, x)
    i = length(heap)
    while i > 1 && heap[i] < heap[i÷2]
        heap[i], heap[i÷2] = heap[i÷2], heap[i]
        i ÷= 2
    end
    return nothing
end
@own heap=:mut function heap_pop!(heap::Vector{Tuple{Int,Int}})
    top = heap[1]
    last = pop!(heap)
    if !isempty(heap)
        heap[1] = last
        i = 1
        while true
            c = 2i
            c > length(heap) && break
            c < length(heap) && heap[c+1] < heap[c] && (c += 1)
            heap[i] <= heap[c] && break
            heap[i], heap[c] = heap[c], heap[i]
            i = c
        end
    end
    return top
end

@borrowck function shortest(g::Graph, start::Int)
    dist = fill(typemax(Int), length(g.edges))
    dist[start] = 0
    heap = [(0, start)]
    while !isempty(heap)
        d, v = heap_pop!(heap)
        d > dist[v] && continue
        for (; to, weight) in g.edges[v]
            if d + weight < dist[to]
                dist[to] = d + weight
                heap_push!(heap, (d + weight, to))
            end
        end
    end
    return dist
end

@borrowck function main(n::Int)
    g = grid(n)
    hops = distances(g, 1)
    d = shortest(g, 1)
    return (length(d), hops[end], sum(length, g.edges) ÷ 2 - 58)
end

#= mutant queue_by_reference
rule: dangling_pointer
at: unsafe_load(p)
why: `push!` in the loop may replace the buffer of the queue, and the pointer still leads to the old one.

-        v = popfirst!(queue)
-        for e in g.edges[v]
-            if dist[e.to] < 0
-                dist[e.to] = dist[v] + 1
-                push!(queue, e.to)
-            end
-        end
+        v = queue[1]
+        GC.@preserve queue begin
+            p = Base.checked_pointer(queue, 1)
+            for e in g.edges[v]
+                if dist[e.to] < 0
+                    push!(queue, e.to)
+                    queue[1] = v + 0
+                    dist[e.to] = dist[unsafe_load(p)] + 1
+                end
+            end
+        end
+        popfirst!(queue)
=#

#= mutant heap_overrun
rule: bounds
at: @inbounds
demo: (h = [(i, i) for i in 1:128]; try [heap_pop!(h) for _ in 1:128] != [(i, i) for i in 1:128] catch; true end)
why: The check that there is a right child was forgotten.

-            c < length(heap) && heap[c+1] < heap[c] && (c += 1)
+            @inbounds(heap[c+1]) < heap[c] && (c += 1)
=#

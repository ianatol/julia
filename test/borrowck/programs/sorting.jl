# entry: main(500)
# bench: main(300000)
# result: true
# about: Merge sort, heap sort and quicksort, written by hand, against each other and against Base.

@own v=:mut buffer=:mut function merge!(v::Vector{Int}, buffer::Vector{Int}, lo::Int, mid::Int, hi::Int)
    copyto!(buffer, lo, v, lo, hi - lo + 1)
    i, j = lo, mid + 1
    for k in lo:hi
        if j > hi || (i <= mid && buffer[i] <= buffer[j])
            v[k] = buffer[i]
            i += 1
        else
            v[k] = buffer[j]
            j += 1
        end
    end
    return nothing
end
@own v=:mut buffer=:mut function merge_sort!(v::Vector{Int}, buffer::Vector{Int}, lo::Int, hi::Int)
    lo >= hi && return nothing
    mid = (lo + hi) >>> 1
    merge_sort!(v, buffer, lo, mid)
    merge_sort!(v, buffer, mid + 1, hi)
    merge!(v, buffer, lo, mid, hi)
    return nothing
end
@borrowck function merge_sorted(v::Vector{Int})
    out = copy(v)
    buffer = similar(v)
    merge_sort!(out, buffer, 1, length(out))
    return out
end

@own v=:mut function sift_down!(v::Vector{Int}, i::Int, n::Int)
    while 2i <= n
        c = 2i
        c < n && v[c+1] > v[c] && (c += 1)
        v[i] >= v[c] && return nothing
        v[i], v[c] = v[c], v[i]
        i = c
    end
    return nothing
end
@own v=:mut ret=:v function heap_sort!(v::Vector{Int})
    n = length(v)
    for i in n÷2:-1:1
        sift_down!(v, i, n)
    end
    for last in n:-1:2
        v[1], v[last] = v[last], v[1]
        sift_down!(v, 1, last - 1)
    end
    return v
end

@own v=:mut ret=:v function quick_sort!(v::Vector{T}, lt, lo::Int=1, hi::Int=length(v)) where {T}
    while lo < hi
        pivot = v[(lo+hi)>>>1]
        i, j = lo, hi
        while i <= j
            while lt(v[i], pivot); i += 1; end
            while lt(pivot, v[j]); j -= 1; end
            if i <= j
                v[i], v[j] = v[j], v[i]
                i += 1
                j -= 1
            end
        end
        quick_sort!(v, lt, lo, j)
        lo = i
    end
    return v
end

struct Person
    name::String
    age::Int
end

@borrowck function main(n::Int)
    v = Vector{Int}(undef, n)
    x = 12345
    for i in eachindex(v)
        x = mod(x * 1103515245 + 12345, 2^31)
        v[i] = x % 1000
    end
    a = merge_sorted(v)
    b = heap_sort!(copy(v))
    c = quick_sort!(copy(v), <)
    d = sort(v)
    people = [Person(string("p", x), x) for x in v[1:min(n, 100)]]
    quick_sort!(people, (p, q) -> p.age < q.age)
    return a == b && b == c && c == d && people[1].age <= people[end].age && issorted(a)
end

#= mutant runs_off_the_end
rule: bounds
at: @inbounds
demo: (try quick_sort!(fill(5, 300), <=); true catch e; !(e isa BoundsError) end)
why: With `<=` as comparison the scan does not stop at the pivot, and leaves the array.

-            while lt(v[i], pivot); i += 1; end
-            while lt(pivot, v[j]); j -= 1; end
-            if i <= j
-                v[i], v[j] = v[j], v[i]
+            while lt(@inbounds(v[i]), pivot); i += 1; end
+            while lt(pivot, @inbounds(v[j])); j -= 1; end
+            if i <= j
+                @inbounds v[i], v[j] = v[j], v[i]
=#

#= mutant same_buffer
rule: aliased_arguments
at: merge_sort!(out, out
demo: merge_sorted([3, 1, 2, 5, 4, 9, 8, 7]) != [1, 2, 3, 4, 5, 7, 8, 9]
why: The scratch buffer is the array itself.

-    merge_sort!(out, buffer, 1, length(out))
+    merge_sort!(out, out, 1, length(out))
=#

#= mutant pointer_by_iteration
rule: dangling_pointer
at: unsafe_load(p)
demo: any(_ -> main(500) !== true, 1:200)
why: `push!` may replace the buffer that the pointer leads to.

-    d = sort(v)
+    d = sort(v)
+    GC.@preserve d begin
+        p = Base.checked_pointer(d, 1)
+        smallest = d[1]
+        for k in 1:1000
+            push!(d, 1000)
+        end
+        d[1] = -1
+        unsafe_load(p) == -1 || return smallest
+    end
+    resize!(d, n)
+    d[1] = c[1]
=#

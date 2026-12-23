# entry: main(1000)
# bench: main(3000000)
# result: 333833500
# about: A parallel map-reduce. Each task owns its part of the data and gives back its result.

@borrowck function chunk(v::Vector{Int}, i::Int, n::Int)
    len = cld(length(v), n)
    lo = (i - 1) * len + 1
    return v[lo:min(i * len, length(v))]
end

@own part=:move function work(part::Vector{Int})
    for i in eachindex(part)
        part[i] = part[i] * part[i]
    end
    return sum(part)
end

@borrowck function parallel_sum(v::Vector{Int}, ntasks::Int)
    tasks = Task[]
    for i in 1:ntasks
        part = chunk(v, i, ntasks)
        push!(tasks, Threads.@spawn work(part))
    end
    total = 0
    for t in tasks
        total += fetch(t)::Int
    end
    return total
end

# The tasks build arrays, which the caller owns after `fetch`
@borrowck function parallel_squares(n::Int, ntasks::Int)
    len = cld(n, ntasks)
    tasks = [Threads.@spawn([k * k for k in (i-1)*len+1:min(i * len, n)]) for i in 1:ntasks]
    out = Int[]
    for t in tasks
        append!(out, fetch(t)::Vector{Int})
    end
    return out
end

@borrowck function main(n::Int)
    v = collect(1:n)
    a = parallel_sum(v, 8)
    push!(v, 0)
    b = parallel_squares(n, 4)
    a == sum(b) || error("the results differ")
    return a
end

#= mutant shared_array
rule: use_after_move
at: Threads.@spawn work(v)
demo: (try main(1000) != 333833500 catch; true end)
why: All tasks square the elements of the same array.

-        push!(tasks, Threads.@spawn work(part))
+        push!(tasks, Threads.@spawn work(v))
=#

#= mutant shared_total
rule: use_after_move
at: total
demo: any(_ -> (try main(1000) != 333833500 catch; true end), 1:100)
why: The tasks change the same variable without synchronization.

-    tasks = Task[]
-    for i in 1:ntasks
-        part = chunk(v, i, ntasks)
-        push!(tasks, Threads.@spawn work(part))
-    end
-    total = 0
+    tasks = Task[]
+    total = 0
+    for i in 1:ntasks
+        part = chunk(v, i, ntasks)
+        push!(tasks, Threads.@spawn (total += work(part); 0))
+    end
=#

#= mutant part_kept
rule: use_after_move
at: part[1]
why: The part belongs to the task already.

-        push!(tasks, Threads.@spawn work(part))
+        push!(tasks, Threads.@spawn work(part))
+        part[1] = 0
=#

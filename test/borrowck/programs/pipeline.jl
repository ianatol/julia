# entry: main(40)
# bench: main(3000)
# result: (40, 20500)
# about: Producer, worker pool and consumer, connected by channels. Buffers are handed over, not copied, and recycled.

struct Job
    id::Int
    data::Vector{Float64}
end
struct Finished
    id::Int
    data::Vector{Float64}
    total::Float64
end

@borrowck function produce(jobs::Channel{Job}, recycled::Channel{Vector{Float64}}, n::Int)
    for id in 1:n
        data = isready(recycled) ? take!(recycled) : Vector{Float64}(undef, 1000)
        fill!(data, id / 1000)
        put!(jobs, Job(id, data))
    end
    close(jobs)
    return nothing
end

@borrowck function process(jobs::Channel{Job}, results::Channel{Finished})
    for job in jobs
        data = job.data
        for i in eachindex(data)
            data[i] = data[i] * 25
        end
        put!(results, Finished(job.id, data, sum(data)))
    end
    return nothing
end

@borrowck function main(n::Int)
    jobs = Channel{Job}(4)
    results = Channel{Finished}(4)
    recycled = Channel{Vector{Float64}}(n)
    producer = Threads.@spawn produce(jobs, recycled, n)
    workers = [Threads.@spawn(process(jobs, results)) for _ in 1:3]
    total = 0.0
    seen = Set{Int}()
    for _ in 1:n
        r = take!(results)
        r.id in seen && error("job ", r.id, " was done twice")
        push!(seen, r.id)
        total += r.total
        put!(recycled, r.data)
    end
    wait(producer)
    for w in workers
        wait(w)
    end
    close(results)
    return (length(seen), round(Int, total))
end

#= mutant buffer_reused
rule: use_after_move
at: fill!(data
demo: main(40) != (40, 20500)
why: The producer fills the buffer again while a worker still reads it.

-    for id in 1:n
-        data = isready(recycled) ? take!(recycled) : Vector{Float64}(undef, 1000)
+    data = Vector{Float64}(undef, 1000)
+    for id in 1:n
=#

#= mutant touched_after_put
rule: use_after_move
at: data[1] = 0
why: The consumer owns the buffer, and may have recycled it.

-        put!(results, Finished(job.id, data, sum(data)))
+        put!(results, Finished(job.id, data, sum(data)))
+        data[1] = 0
=#

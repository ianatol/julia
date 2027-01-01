# This file is a part of Julia. License is MIT: https://julialang.org/license

using Test

function run_gctest(file)
    let cmd = `$(Base.julia_cmd()) --depwarn=error --rr-detach --startup-file=no $file`
        @testset for test_nthreads in (1, 2, 4)
            @testset for test_nithreads in (0, 1)
                @testset for concurrent_sweep in (0, 1)
                    new_env = copy(ENV)
                    new_env["JULIA_NUM_THREADS"] = "$test_nthreads,$test_nithreads"
                    new_env["JULIA_NUM_GC_THREADS"] = "$(test_nthreads),$(concurrent_sweep)"
                    @test success(run(pipeline(setenv(cmd, new_env), stdout = stdout, stderr = stderr)))
                end
            end
        end
    end
end

function run_nonzero_page_utilization_test()
    GC.gc()
    page_utilization = Base.gc_page_utilization_data()
    # at least one of the pools should have nonzero page_utilization
    @test any(page_utilization .> 0)
end

function run_pg_size_test()
    page_size = @ccall jl_get_pg_size()::UInt64
    # supported page sizes: 4KB and 16KB
    @test page_size == (1 << 12) || page_size == (1 << 14)
end

function issue_54275_alloc_string()
    String(UInt8['a' for i in 1:10000000])
end

function issue_54275_test()
    GC.gc(true)
    baseline = Base.gc_live_bytes()
    live_bytes_has_grown_too_much = false
    for _ in 1:10
        issue_54275_alloc_string()
        GC.gc(true)
        if Base.gc_live_bytes() - baseline > 1_000_000
            live_bytes_has_grown_too_much = true
            break
        end
    end
    @test !live_bytes_has_grown_too_much
end

function full_sweep_reasons_test()
    GC.gc()
    reasons = Base.full_sweep_reasons()
    @test reasons[:FULL_SWEEP_REASON_FORCED_FULL_SWEEP] >= 1
    @test keys(reasons) == Set(Base.FULL_SWEEP_REASONS)
end

# run with `JULIA_TEST_FAILFAST=1 GC_STRESS=1 make test-revise-gc` for a more-exhaustive test config
function run_gc_aba_sweep_crash_oracle()
    stress = get(ENV, "GC_STRESS", "") == "1"
    smoke_nthreads = Sys.WORD_SIZE == 32 ? min(max(Sys.CPU_THREADS, 2), 4) : min(max(Sys.CPU_THREADS, 2), 8)
    smoke_ngcthreads = Sys.WORD_SIZE == 32 ? 1 : min(max(Sys.CPU_THREADS ÷ 2, 1), 4)
    smoke_iters = Sys.WORD_SIZE == 32 ? 10_000 : 50_000
    nthreads = parse(Int, get(ENV, "JULIA_GC_ABA_SWEEP_THREADS",
        string(stress ? min(max(4 * Sys.CPU_THREADS, 8), 64) : smoke_nthreads)))
    ngcthreads = parse(Int, get(ENV, "JULIA_GC_ABA_SWEEP_GCTHREADS",
        string(stress ? min(max(Sys.CPU_THREADS, 2), 8) : smoke_ngcthreads)))
    iters = something(tryparse(Int, get(ENV, "JULIA_GC_ABA_SWEEP_ITERS", "")),
        stress ? 24_000_000 : smoke_iters)
    heap_hint = get(ENV, "JULIA_GC_ABA_HEAP_HINT", "32M")
    timeout_s = something(tryparse(Float64, get(ENV, "JULIA_GC_ABA_SWEEP_TIMEOUT", "")),
        stress ? 300.0 : 60.0)
    attempts = something(tryparse(Int, get(ENV, "JULIA_GC_ABA_SWEEP_ATTEMPTS", "")),
        stress ? 20 : 1)
    seed = 0x9e3779b9

    prog = """
        sizefor(t) = (4, 6, 8, 12, 16, 24, 32, 48)[(t & 7) + 1]

        @noinline function hammer(seed, iters, wsize)
            r = seed
            acc = 0
            a = Vector{Int}(undef, wsize)
            b = Vector{Int}(undef, wsize)
            for i in 1:iters
                r = xor(r, r << 13); r = xor(r, r >> 7); r = xor(r, r << 17)
                c = Vector{Int}(undef, wsize)
                @inbounds c[1] = i
                @inbounds c[wsize] = r
                acc += @inbounds a[1] + b[wsize]
                a = b
                b = c
            end
            return acc
        end

        function main()
            tasks = Vector{Task}(undef, Threads.nthreads())
            s = 0
            for t in 1:Threads.nthreads()
                tasks[t] = Threads.@spawn hammer(reinterpret(Int, UInt($(seed))) * t + 1, $iters, sizefor(t))
            end
            for t in tasks
                s += fetch(t)
            end
            println("GC_ABA_DONE iterations=$iters checksum=\$(s)")
            return s
        end

        main()
        exit(0)
    """

    cmd = `$(Base.julia_cmd()) --depwarn=error --startup-file=no -t $nthreads --gcthreads=$ngcthreads,1 --heap-size-hint=$heap_hint -e $prog`
    rerun_cmd = "JULIA_GC_ABA_SWEEP_THREADS=$nthreads JULIA_GC_ABA_SWEEP_GCTHREADS=$ngcthreads JULIA_GC_ABA_SWEEP_ITERS=$iters JULIA_GC_ABA_HEAP_HINT=$heap_hint JULIA_GC_ABA_SWEEP_TIMEOUT=$timeout_s JULIA_GC_ABA_SWEEP_ATTEMPTS=$attempts make test-revise-gc"

    function run_with_timeout(cmd, timeout_s)
        output_file = tempname()
        proc = open(output_file, "w") do output
            run(pipeline(ignorestatus(cmd); stdout=output, stderr=output), wait=false)
        end
        deadline = time() + timeout_s
        timed_out = false
        while !process_exited(proc)
            if time() >= deadline
                timed_out = true
                kill(proc)
                break
            end
            sleep(0.1)
        end
        wait(proc)
        output = read(output_file, String)
        rm(output_file; force=true)
        return (; ok=!timed_out && success(proc), timed_out, output)
    end

    result = nothing
    attempt = 0
    for i in 1:attempts
        attempt = i
        result = run_with_timeout(cmd, timeout_s)
        result.ok || break
    end
    done_match = match(r"GC_ABA_DONE iterations=(\d+)", result.output)
    iterations_before_failure = done_match === nothing ? "unknown (configured iters=$iters)" : done_match.captures[1]
    cpu_model = isempty(Sys.cpu_info()) ? "unknown" : Sys.cpu_info()[1].model
    kernel = try readchomp(`uname -srvm`) catch; "$(Sys.KERNEL) $(Sys.MACHINE)" end
    runtime_versions = "julia=$(VERSION) git=$(Base.GIT_VERSION_INFO.commit_short)"
    library_versions = "llvm=$(isdefined(Base, :libllvm_version) ? Base.libllvm_version : "unknown")"
    scheduler_settings = "julia_threads=$nthreads gc_threads=$ngcthreads,1 cpu_threads=$(Sys.CPU_THREADS)"
    gc_settings = "heap_size_hint=$heap_hint gcthreads=$ngcthreads,1"
    timing_thresholds = "timeout_s=$timeout_s attempts=$attempts"
    input_size = "iters=$iters size_classes=(4,6,8,12,16,24,32,48)"

    if !result.ok
        @error "GC concurrent sweep reuse crash oracle failed" cmd rerun_cmd nthreads ngcthreads attempt attempts cpu_model gpu_model="unknown" kernel runtime_versions library_versions gc_settings scheduler_settings timing_thresholds input_size random_seed=string(seed, base=16) iterations_before_failure timed_out=result.timed_out output=result.output
    end
    @test result.ok
end

# !!! note:
#     Since we run our tests on 32bit OS as well we confine ourselves
#     to parameters that allocate about 512MB of objects. Max RSS is lower
#     than that.
@testset "GC threads" begin
    run_gctest("gc/binarytree.jl")
    run_gctest("gc/linkedlist.jl")
    run_gctest("gc/objarray.jl")
    run_gctest("gc/chunks.jl")
    run_gctest("gc/old_array_chunks.jl")
    run_gctest("gc/copyto.jl")
end

@testset "errno survives allocation" begin
    # The threads contend for the allocator's locks, and `:static` keeps each task on its
    # thread (errno is per-thread) between setting errno and reading it back.
    prog = """
        Threads.@threads :static for _ in 1:Threads.nthreads()
            keep = Vector{Vector{UInt8}}(undef, 2000) # keeps the allocations from being optimized out
            for i in eachindex(keep)
                Libc.errno(0xc0ffee)
                keep[i] = Vector{UInt8}(undef, 1024)
                Libc.errno() == 0xc0ffee || exit(1)
            end
        end
        """
    cmd = `$(Base.julia_cmd()) --depwarn=error --startup-file=no -t16 -e $prog`
    @test success(cmd)
end

# GC and backtrace() must handle finalizer-list frames while finalizers run.
# Counters are atomic because finalizers may run on different threads.
const FIN_CFUNC_RAN = Threads.Atomic{Int}(0)
const FIN_JULIA_RAN = Threads.Atomic{Int}(0)
const FIN_NESTED_RAN = Threads.Atomic{Int}(0)
const FIN_BACKTRACE_FRAMES = Threads.Atomic{Int}(0)

fin_cfunc_callback(::Ptr{Cvoid}) = (Threads.atomic_add!(FIN_CFUNC_RAN, 1); nothing)
const FIN_CFUNC_PTR = @cfunction(fin_cfunc_callback, Cvoid, (Ptr{Cvoid},))

fin_julia_callback(@nospecialize(_)) = (Threads.atomic_add!(FIN_JULIA_RAN, 1); nothing)
fin_nested_callback(@nospecialize(_)) = (Threads.atomic_add!(FIN_NESTED_RAN, 1); nothing)
fin_collect_callback(@nospecialize(_)) = (GC.gc(true); nothing)
fin_backtrace_callback(@nospecialize(_)) = (FIN_BACKTRACE_FRAMES[] = length(backtrace()); nothing)

# Not inlined, so that the objects are unreachable once this returns.
@noinline function register_finalizer_batch(n)
    for i in 1:n
        # mix @cfunction finalizers, which are tagged in the list, with untagged Julia ones
        finalizer(isodd(i) ? FIN_CFUNC_PTR : fin_julia_callback, Ref(i))
    end
    finalizer(fin_collect_callback, Ref(0))
    finalizer(fin_backtrace_callback, Ref(0))
    nested = Ref(0)
    finalizer(fin_nested_callback, nested)
    finalizer(_ -> finalize(nested), Ref(0))
    nothing
end

@testset "collection during finalization" begin
    n = 200
    FIN_CFUNC_RAN[] = 0
    FIN_JULIA_RAN[] = 0
    FIN_NESTED_RAN[] = 0
    FIN_BACKTRACE_FRAMES[] = 0
    register_finalizer_batch(n)
    GC.gc(true)
    GC.gc(true)
    GC.gc(true)
    @test FIN_CFUNC_RAN[] == count(isodd, 1:n)
    @test FIN_JULIA_RAN[] == count(iseven, 1:n)
    # finalize() called from a finalizer runs a nested batch
    @test FIN_NESTED_RAN[] == 1
    # stack walking works while a finalizer-list frame is installed
    @test FIN_BACKTRACE_FRAMES[] > 0
end

# Quick collections must see stores into old WeakRefs, whether the new value
# dies young or survives.
mutable struct WeakRefBox
    x::Int
end
@noinline function old_weakrefs(n)
    vals = [WeakRefBox(i) for i in 1:n]
    wrs = [WeakRef(v) for v in vals]
    GC.gc(true); GC.gc(false); GC.gc(false)
    return vals, wrs
end
@noinline store_young_weakref!(wr) = (wr.value = WeakRefBox(-1); nothing)
@noinline function store_young_weakrefs!(held, wrs)
    for wr in wrs
        v = WeakRefBox(0)
        push!(held, v)
        wr.value = v
    end
end
@noinline weakrefs_hold(wrs, vals) = all(i -> wrs[i].value === vals[i], eachindex(wrs, vals))
@noinline weakrefs_cleared(wrs) = all(wr -> wr.value === nothing, wrs)

function weakref_generations_test()
    vals, wrs = old_weakrefs(100)
    foreach(store_young_weakref!, wrs)
    GC.gc(false)
    @test weakrefs_cleared(wrs)

    vals, wrs = old_weakrefs(100)
    held = WeakRefBox[]
    store_young_weakrefs!(held, wrs)
    for _ in 1:4
        GC.gc(false)
        @test weakrefs_hold(wrs, held)
    end
    empty!(held)
    GC.gc(true); GC.gc(true)
    @test weakrefs_cleared(wrs)
end

#FIXME: Issue #57103 disabling tests for MMTk, since
# they rely on information that is specific to the stock GC.
@static if Base.USING_STOCK_GC
@testset "GC page metrics" begin
    run_nonzero_page_utilization_test()
    run_pg_size_test()
end

@testset "issue-54275" begin
    issue_54275_test()
end

@testset "Full GC reasons" begin
    full_sweep_reasons_test()
end

@testset "WeakRef generations" begin
    weakref_generations_test()
end

@testset "GC concurrent sweep reuse stress smoke" begin
    run_gc_aba_sweep_crash_oracle()
end

@testset "GC Always Full" begin
    prog = "using Test;\n
        for _ in 1:10; GC.gc(); end;\n
        reasons = Base.full_sweep_reasons();\n
        @test reasons[:FULL_SWEEP_REASON_SWEEP_ALWAYS_FULL] >= 10;"
    cmd = `$(Base.julia_cmd()) --depwarn=error --startup-file=no --gc-sweep-always-full -e $prog`
    @test success(cmd)
end
end

# The only pointer of an element is more than a batch of the array scan into it on 32-bit.
struct FarPointerElem
    pad::NTuple{8000,Int32}
    p::Any
end
@testset "old array of elements with a far pointer" begin
    a = Vector{FarPointerElem}(undef, 4)
    GC.gc(true); GC.gc(true); GC.gc(true)
    @test length(a) == 4
end

@testset "Base.GC docstrings" begin
    @test isempty(Docs.undocumented_names(GC))
end

#testset doesn't work here because this needs to run in top level
#Check that we ensure objects in toplevel exprs are rooted
global dims54422 = [] # allocate the Binding
GC.gc(); GC.gc(); # force the binding to be old
GC.enable(false); # prevent new objects from being old
@eval begin
    Base.Experimental.@force_compile # use the compiler
    dims54422 = $([])
    nothing
end
GC.enable(true); GC.gc(false) # incremental collection
@test typeof(dims54422) == Vector{Any}
@test isempty(dims54422)

@testset "buffers from libc malloc" begin
    # `jl_readuntil` reads a line longer than its inline buffer into a libc-malloc'd buffer that
    # the GC takes over as a `Memory`
    line = repeat("JuliaLang is a GitHub organization.", 100)
    mktemp() do path, io
        write(io, line, "\n")
        close(io)
        @test readline(path) == line
    end
    # `unsafe_wrap` with `own=true`, also when empty or of zero-size elements
    let a = unsafe_wrap(Array, Ptr{Float64}(Libc.malloc(16)), 0; own=true),
        b = unsafe_wrap(Array, Ptr{Nothing}(Libc.malloc(16)), 3; own=true),
        c = unsafe_wrap(Array, Ptr{UInt8}(Libc.malloc(4000)), 4000; own=true)
        @test isempty(a)
        @test length(b) == 3
        fill!(c, UInt8('a'))
        @test String(c) == "a"^4000
    end
    GC.gc()
    # C libraries use `jl_malloc` etc. as allocator hooks, and may already hold memory from libc
    let p = Libc.malloc(16)
        unsafe_store!(Ptr{Int}(p), 42)
        p = ccall(:jl_realloc, Ptr{Cvoid}, (Ptr{Cvoid}, Csize_t), p, 4096)
        @test unsafe_load(Ptr{Int}(p)) == 42
        ccall(:jl_free, Cvoid, (Ptr{Cvoid},), p)
        p = ccall(:jl_malloc, Ptr{Cvoid}, (Csize_t,), 16)
        @test p != C_NULL
        Libc.free(p)
    end
end

@testset "jl_gc_release_memory" begin
    # The hint that the data of a `Memory` is dead. The borrow checker inserts it.
    release(m) = @ccall jl_gc_release_memory(m::Any)::Cint
    # Is the data gone? The compiler assumes that `m.ptr` is never null.
    released(m) = GC.@preserve m unsafe_load(Ptr{Ptr{Cvoid}}(pointer_from_objref(m)), 2) == C_NULL
    function freed(m)
        n = length(m)
        ok = release(m) == 1
        return ok && released(m) && length(m) == n && release(m) == 0
    end
    ignored(m) = release(m) == 0 && !released(m)
    if Base.USING_STOCK_GC
        @test freed(Memory{Int}(undef, 1000))
        @test freed(Memory{Float32}(undef, 10^6)) # starts past its allocation
        @test freed(AtomicMemory{Int}(undef, 1000))
        @test freed(fill!(Memory{Union{Int,Nothing}}(undef, 1000), nothing))
        # Buffers with references, also one that was in the remembered set. Marking finds the `Memory` without its data.
        let ms = Any[fill!(Memory{Any}(undef, 1000), nothing), fill!(Memory{Tuple{Int,Any}}(undef, 1000), (1, 2)),
                     fill!(Memory{String}(undef, 1000), "")]
            GC.gc(); GC.gc()
            ms[1][7] = Ref(1); ms[2][7] = (1, Ref(2)); ms[3][7] = string(3)
            for m in ms
                @test (freed(m), typeof(m)) == (true, typeof(m))
            end
            GC.gc(false); GC.gc()
            @test all(released, ms)
        end
        let ms = [Memory{Int}(undef, 1000) for _ in 1:20], old = Memory{Int}(undef, 10^5)
            @test freed(ms[10]) && freed(ms[20]) && freed(ms[1])
            GC.gc(); GC.gc()
            @test freed(old)
            GC.gc(false); GC.gc()
            @test length(old) == 10^5 && !any(released, ms[2:9])
        end
        # on both sides of the size from which the data may start later than its allocation
        for n in (2^18 - 65, 2^18 - 64, 2^18 - 63, 2^18, 2^18 + 1), _ in 1:70
            a, b = Memory{UInt8}(undef, n), Memory{UInt8}(undef, n)
            fill!(a, 0x01); fill!(b, 0x02)
            freed(a) && all(==(0x02), b) && freed(b) || error("size $n") # `a` is not the last entry of the list
        end
        # by another thread, which has no entry for it
        let ms = [Memory{Int}(undef, 1000) for _ in 1:200]
            foreach(m -> fill!(m, 7), ms)
            before = Base.gc_num().freecall
            @test all(fetch, [Threads.@spawn(freed(ms[i])) for i in 1:2:200])
            @test Base.gc_num().freecall - before >= 100
            GC.gc()
            @test all(i -> all(==(7), ms[i]), 2:2:200)
            GC.gc(false); GC.gc()
            @test all(released, ms[1:2:200]) && !any(released, ms[2:2:200])
        end
        let m = Memory{Int}(undef, 10^7) # large enough to be unmapped
            Libc.errno(77)
            r, e = release(m), Libc.errno()
            @test (r, e) == (1, 77)
        end
        # each buffer is subtracted from the heap size, so nothing is left to collect
        loop(k) = for _ in 1:k; release(Memory{Int}(undef, 10^5)); end
        loop(1)
        pauses = Base.gc_num().pause
        loop(10^4) # 8 GB
        @test Base.gc_num().pause - pauses < 100
    end
    @test ignored(Memory{Int}(undef, 0))
    @test ignored(Memory{UInt8}(undef, 100))
    @test ignored(Base.StringMemory(5000))
    @test ignored(unsafe_wrap(Memory{Int}, Ptr{Int}(Libc.malloc(8000)), 1000; own=true))

    # with the debugging switch, data stays and is overwritten, and a second release of a cell is reported
    if Base.USING_STOCK_GC
        code = """
            release(m) = @ccall jl_gc_release_memory(m::Any)::Cint
            let m = Memory{UInt8}(undef, 5000), p = pointer(m)
                r = release(m)
                print((r, unsafe_load(p), unsafe_load(p, 5000), release(m)))
            end
            """
        cmd = addenv(`$(Base.julia_cmd()) --startup-file=no -e $code`, "JULIA_GC_POISON_RELEASED" => "1")
        err = IOBuffer()
        @test readchomp(pipeline(cmd; stderr=err)) == "(1, 0xdb, 0xdb, 0)"
        @test isempty(take!(err))
        code = "free(m) = @ccall jl_gc_free_inline_memory(m::Any)::Cint; twice(m) = (free(m), free(m)); print(twice(Memory{UInt8}(undef, 1000)))"
        cmd = addenv(`$(Base.julia_cmd()) --startup-file=no -e $code`, "JULIA_GC_POISON_RELEASED" => "1")
        @test readchomp(pipeline(cmd; stderr=err)) == "(1, 0)"
        @test occursin("released twice", String(take!(err)))
    end
end

@testset "jl_gc_free_inline_memory" begin
    # Here the header is freed as well, so the object must not be used at all after that.
    free(m) = @ccall jl_gc_free_inline_memory(m::Any)::Cint
    if Base.USING_STOCK_GC
        # the next object of that size gets the cell
        function reused(n)
            k = 0
            for i in 1:1000
                m = Memory{Int}(undef, n)
                p = pointer(m)
                free(m) == 1 || error("not freed")
                m2 = Memory{Int}(undef, n)
                k += pointer(m2) == p
                fill!(m2, i)
                all(==(i), m2) || error("wrong contents")
            end
            return k
        end
        reused(100)
        @test reused(100) >= 990
        # not a second time, and the two objects after it get different cells
        function twice(n)
            m = Memory{Int}(undef, n)
            r = free(m), free(m)
            a, b = Memory{Int}(undef, n), Memory{Int}(undef, n)
            return r..., pointer(a) != pointer(b)
        end
        @test twice(100) === (Cint(1), Cint(0), true)
        # among others that stay, with collections
        function mixed(k)
            keep = Any[]
            for i in 1:k
                n = 60 + i % 180
                a, b = fill!(Memory{Int}(undef, n), i), fill!(Memory{Int}(undef, n), -i)
                i % 1000 == 0 && GC.gc(i % 3000 != 0)
                i % 5 == 0 && push!(keep, b => i)
                free(a)
            end
            return all(((b, i),) -> length(b) == 60 + i % 180 && all(==(-i), b), keep)
        end
        @test mixed(20000)
        @test all(fetch, [Threads.@spawn(mixed(5000)) for _ in 1:4])
        # A stale root may find a buffer of the runtime in the cell, here the exception stacks of tasks. This must not hide from
        # the sweep that their pages are in use.
        @test success(pipeline(`$(Base.julia_cmd()) --startup-file=no -e '
            free(m) = @ccall jl_gc_free_inline_memory(m::Any)::Cint
            @noinline deep(n) = n == 0 ? error("x") : deep(n - 1) + 1
            function run(n, depth, first)
                stale = Any[Memory{UInt8}(undef, n) for _ in 1:300]
                foreach(free, stale)
                ev, good = Threads.Event(), Ref(0)
                tasks = Any[Task(() -> try deep(depth) catch; wait(ev); good[] += length(current_exceptions()) == 1; end) for _ in 1:300]
                foreach(t -> (schedule(t); yield()), tasks)
                far = foldl((x, _) -> Any[x], 1:100; init = Any[tasks])
                global hold = first ? Any[stale, far] : Any[far, stale]
                GC.gc(false)
                junk = [fill!(Memory{UInt8}(undef, n), 0xaa) for _ in 1:1200]
                GC.gc()
                notify(ev)
                foreach(wait, tasks)
                good[] == 300 && length(junk) == 1200 || exit(1)
            end
            for depth in (100, 200), first in (true, false)
                run(8depth + 48, depth, first)
            end'`; stderr))
        old = Memory{Int}(undef, 100)
        GC.gc()
        @test free(old) == 0 && length(old) == 100
    end
    @test free(Memory{Int}(undef, 0)) == 0
    @test free(Memory{Int}(undef, 1000)) == 0
    @test free(fill!(Memory{Any}(undef, 100), nothing)) == 0
    @test free(Base.StringMemory(800)) == 0
end

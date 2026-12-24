# This file is a part of Julia. License is MIT: https://julialang.org/license

# Loads the workloads in `workloads/`. Each file is ordinary Julia code with borrow checker annotations. On a Julia
# without the borrow checker the annotations are defined as macros that do nothing, so it runs the same code.
#
# A workload defines
#
#   run(size...)        written as most people would write it. Hints only matter here
#   released(size...)   the same algorithm, with `release!` by hand wherever a buffer from `malloc` dies: what a perfect
#                       placement of the hints that exist today could do. The rest of the garbage has no such function
#   inplace(size...)    what an expert writes today: buffers are reused, or not needed
#   SIZES               `:size => (warm-up arguments, arguments)`; the first is the default
#   ABOUT, EXPECT       what it stands for, and what was expected of early frees before anything was measured
#
# All variants return the same value, up to rounding.

const STOCK = !isdefined(Base, Symbol("@borrowck"))
const HAS_RELEASE = !STOCK && (Libc.Libdl.dlsym(Libc.Libdl.dlopen("libjulia-internal"), :jl_gc_release_memory; throw_error=false) !== nothing)

# Release the block of an array by hand. Nothing checks this: only for code that was read carefully.
@inline function release!(a::Array)
    m = getfield(a, :ref).mem
    if HAS_RELEASE && sizeof(m) > 2000
        ccall(:jl_gc_release_memory, Cint, (Any,), m)
    end
    return nothing
end
@inline release!(a::Array, b::Array...) = (release!(a); release!(b...))

# Release the old buffer after an array grew
@inline function push_release!(v::Vector, x)
    old = getfield(v, :ref).mem
    push!(v, x)
    if HAS_RELEASE && getfield(v, :ref).mem !== old && sizeof(old) > 2000
        ccall(:jl_gc_release_memory, Cint, (Any,), old)
    end
    return v
end

# `PERF_PLAIN` leaves the annotations out on a Julia that has them, to see what they cost
if STOCK || haskey(ENV, "PERF_PLAIN")
    macro borrowck(ex) esc(ex) end
    macro own(args...) esc(args[end]) end
else
    using Base: @own, @borrowck
end

# An annotation that the checker rejects at present, although the function is safe. Such a function would throw a
# `BorrowCheckError`, so it stays without annotation, unless `PERF_REJECTED` is set.
macro rejected(why::String, ex)
    haskey(ENV, "PERF_REJECTED") && return esc(ex)
    while ex isa Expr && ex.head === :macrocall
        ex = ex.args[end]
    end
    return esc(ex)
end

# The same numbers in each version of Julia
@borrowck @inline lcg(s::UInt64) = s * 0x5851f42d4c957f2d + 0x14057b7ef767814f
@borrowck @inline unit(s::UInt64) = (s >> 11) * 0x1p-53

const WORKLOAD_DIR = joinpath(@__DIR__, "workloads")
workload_names() = [f[1:end-3] for f in readdir(WORKLOAD_DIR) if endswith(f, ".jl")]

function load_workload(name)
    mod = Module(Symbol(:perf_, name))
    for f in (Symbol("@borrowck"), Symbol("@own"), Symbol("@rejected"), :release!, :push_release!, :lcg, :unit)
        Core.eval(mod, :(const $f = $(getglobal(@__MODULE__, f))))
    end
    Base.include(mod, joinpath(WORKLOAD_DIR, name * ".jl"))
    return mod
end

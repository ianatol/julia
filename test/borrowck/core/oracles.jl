# Oracles that need no change in C. They run a program, or a function of Base, in a way in which a mistake shows. They find mistakes, and support no verdict.
#
# O-fresh-code  `fresh_call(f, args...)` compiles `f` and everything that it reaches again, from the source. What Julia's image contains was compiled with
#               `@inbounds`, so without this `--check-bounds=yes` finds nothing in Base
# O-access      `fresh_call(f, args...; mode=:access)`: the same, and each access of memory is compared with the length of the memory, also behind `@inbounds` and
#               where the source says `false`. An access that is out of bounds throws `UncheckedAccess`. It needs no option of the process
# O-throw       `with_failure(k, f, args...)`: the allocation with the number `k` throws an `OutOfMemoryError`
# O-value       `improper(x)`: what is wrong with a value or with anything that it refers to
# O-method      `ran_methods(world)`: the methods defined after `world` that have compiled code. See `alone` in jobs.jl
#
# Each has a test in evidence.jl in which it has to fail.

module BorrowOracles

export fresh_call, with_failure, count_allocations, improper, ran_methods, UncheckedAccess, NotCompiled

const C = Base.Compiler
using Core: CodeInfo, CodeInstance, MethodInstance, SSAValue

################
# O-fresh-code #
################

# `:plain`: the code as it is. `:access` and `:alloc`: see above
struct FreshInterp <: C.AbstractInterpreter
    native::C.NativeInterpreter
    mode::Symbol
    codes::IdDict{CodeInstance,CodeInfo}
end
const CODES = IdDict{Symbol,IdDict{CodeInstance,CodeInfo}}(m => IdDict{CodeInstance,CodeInfo}() for m in (:plain, :access, :alloc))
FreshInterp(mode::Symbol, world::UInt=Base.get_world_counter()) = FreshInterp(C.NativeInterpreter(world), mode, CODES[mode])
C.InferenceParams(o::FreshInterp) = C.InferenceParams(o.native)
C.OptimizationParams(o::FreshInterp) = C.OptimizationParams(o.native)
C.get_inference_world(o::FreshInterp) = C.get_inference_world(o.native)
C.get_inference_cache(o::FreshInterp) = C.get_inference_cache(o.native)
C.cache_owner(o::FreshInterp) = (:borrowck_fresh, o.mode)
C.codegen_cache(o::FreshInterp) = o.codes
# a call that is evaluated by inference would run the code of the image
C.concrete_eval_eligible(::FreshInterp, @nospecialize(f), ::C.MethodCallResult, ::C.ArgInfo, ::C.AbsIntState) = :none
function C.InferenceState(result::C.InferenceResult, cache_mode::UInt8, o::FreshInterp)
    src = C.retrieve_code_info(result.linfo, C.get_inference_world(o))
    src === nothing && return nothing
    src = copy(src)
    src.code = copy(src.code)
    o.mode === :access && watch_accesses!(src)
    o.mode === :alloc && watch_allocations!(src)
    return C.InferenceState(result, src, cache_mode, o)
end

# Things that the instrumented code calls. They stand in the code as values
struct UncheckedAccess <: Exception
    index::Int
    length::Int
end
Base.showerror(io::IO, e::UncheckedAccess) = print(io, "UncheckedAccess: element ", e.index, " of a memory of length ", e.length)
function check_ref(ref::Core.GenericMemoryRef)
    i, n = Core.memoryrefoffset(ref), length(ref.mem)
    1 <= i <= n || throw(UncheckedAccess(i, n))
    return nothing
end
checked_get(ref, order, check) = (check_ref(ref); Core.memoryrefget(ref, order, check))
checked_set!(ref, x, order, check) = (check_ref(ref); Core.memoryrefset!(ref, x, order, check))
const ACCESS = IdDict{Any,Any}(Core.memoryrefget => checked_get, Core.memoryrefset! => checked_set!)

# The called function of a call in lowered code, if it is a constant
value_of(src::CodeInfo, @nospecialize x) = value_of(x isa SSAValue ? src.code[x.id] : x)
value_of(@nospecialize x) = x isa GlobalRef && isdefined(x.mod, x.name) && isconst(x.mod, x.name) ? getglobal(x.mod, x.name) : x isa QuoteNode ? x.value : x
function watch_accesses!(src::CodeInfo)
    for (i, s) in enumerate(src.code)
        call = Meta.isexpr(s, :(=)) ? s.args[2] : s
        Meta.isexpr(call, :call) || continue
        g = get(ACCESS, value_of(src, call.args[1]), nothing)
        g === nothing && continue
        call = Expr(:call, g, call.args[2:end]...)
        src.code[i] = Meta.isexpr(s, :(=)) ? Expr(:(=), s.args[1], call) : call
    end
end

const ALLOCATIONS, FAIL_AT = Ref(0), Ref(0)     # counts only if `FAIL_AT[]` is not 0
@noinline function before_allocation(@nospecialize T)
    FAIL_AT[] == 0 && return nothing
    T isa Type && !(T isa DataType && ismutabletype(T)) && return nothing     # what is not mutable may never be allocated
    ALLOCATIONS[] += 1
    ALLOCATIONS[] == FAIL_AT[] && throw(OutOfMemoryError())
    return nothing
end
function watch_allocations!(src::CodeInfo)
    at = Pair{Int,Any}[]    # before which statement, and the type of the new object, or `nothing`
    for (i, s) in enumerate(src.code)
        s = Meta.isexpr(s, :(=)) ? s.args[2] : s
        if Meta.isexpr(s, (:new, :splatnew))
            push!(at, i => s.args[1])
        elseif Meta.isexpr(s, :call) && value_of(src, s.args[1]) === Core.memorynew
            push!(at, i => nothing)
        elseif Meta.isexpr(s, :foreigncall) && allocates_in_c(s.args[1])
            push!(at, i => nothing)
        end
    end
    isempty(at) || insert_before!(src, at)
    return nothing
end
allocates_in_c(@nospecialize name) = (n = string(name); any(x -> occursin(x, n), ("jl_alloc_", "jl_string_to_genericmemory", "jl_genericmemory_copy_slice", "jl_genericmemory_to_string", "jl_pchar_to_string", "jl_cstr_to_string")))

# Put a call of `before_allocation` before some statements of lowered code, and renumber everything that refers to statements
function insert_before!(src::CodeInfo, at::Vector{Pair{Int,Any}})
    n = length(src.code)
    added = zeros(Int, n + 1)
    for (i, _) in at
        added[i] += 1
    end
    newpos = Vector{Int}(undef, n + 1)      # of the statement itself
    jump = Vector{Int}(undef, n + 1)        # a jump to it has to run what was added too
    k = 0
    for i in 1:n+1
        jump[i] = k + 1
        newpos[i] = k += added[i] + 1
    end
    old = src.code
    code, flags = Any[], UInt32[]
    fix(@nospecialize x) = x isa SSAValue ? SSAValue(newpos[x.id]) :
        x isa Core.GotoNode ? Core.GotoNode(jump[x.label]) :
        x isa Core.GotoIfNot ? Core.GotoIfNot(fix(x.cond), jump[x.dest]) :
        x isa Core.ReturnNode ? (isdefined(x, :val) ? Core.ReturnNode(fix(x.val)) : x) :
        x isa Core.EnterNode ? (isdefined(x, :scope) ? Core.EnterNode(x.catch_dest == 0 ? 0 : jump[x.catch_dest], fix(x.scope)) :
                                Core.EnterNode(x.catch_dest == 0 ? 0 : jump[x.catch_dest])) :
        x isa Expr ? Expr(x.head, Any[fix(a) for a in x.args]...) : x
    k = 1
    for i in 1:n
        while k <= length(at) && at[k].first == i
            push!(code, Expr(:call, before_allocation, fix(at[k].second)))
            push!(flags, 0)
            k += 1
        end
        push!(code, fix(old[i]))
        push!(flags, src.ssaflags[i])
    end
    src.code = code
    src.ssaflags = flags
    src.ssavaluetypes = length(code)
    lines = C.DebugInfoStream(zeros(Int32, 3length(code)))     # there are no lines
    lines.def = Symbol("code with counted allocations")
    src.debuginfo = Core.DebugInfo(lines, length(code))
    return nothing
end

const WRAPPERS = IdDict{Any,Any}()

"""
    fresh_call(f, args...; mode=:plain)

Call `f` after everything that inference can reach was compiled again. `invokelatest`, `finalizer` and calls that inference does not resolve still run the code of the image.
Throws `NotCompiled` if this is not possible.
"""
fresh_call(@nospecialize(f), @nospecialize(args...); mode::Symbol=:plain) = invokelatest(prepare(mode, f, args...))

struct NotCompiled <: Exception
    what::Any
end
Base.showerror(io::IO, e::NotCompiled) = print(io, "there is no new code for ", e.what)

"The compiled call, as a function without arguments"
function prepare(mode::Symbol, @nospecialize(f), @nospecialize(args...))
    if f isa Type || any(a -> a isa Type, args)
        # a type as an argument has to be a constant of the code that is compiled
        g = get!(WRAPPERS, Base.signature_type(f, Tuple{Any[Core.Typeof(a) for a in args]...})) do
            names = Any[gensym() for _ in args]
            Core.eval(@__MODULE__, Expr(:->, Expr(:tuple, (n for (n, a) in zip(names, args) if !(a isa Type))...),
                Expr(:call, f, (a isa Type ? a : n for (n, a) in zip(names, args))...)))
        end
        return invokelatest(prepare_, g, Any[a for a in args if !(a isa Type)], mode)
    end
    return invokelatest(prepare_, f, Any[args...], mode)
end
function prepare_(@nospecialize(f), args::Vector{Any}, mode::Symbol)
    mi = Base.method_instance(f, Tuple{Any[typeof(a) for a in args]...})
    mi === nothing && throw(NotCompiled(Base.signature_type(f, Tuple{Any[typeof(a) for a in args]...})))
    ci = C.typeinf_ext_toplevel(FreshInterp(mode), mi, C.SOURCE_MODE_ABI)
    ci isa CodeInstance || throw(NotCompiled(mi))
    return () -> Core.invoke(f, ci, args...)
end

###########
# O-throw #
###########

"The number of allocations that the source of `f(args...)` and of everything below it has. What C code allocates for itself is not counted"
function count_allocations(@nospecialize(f), @nospecialize(args...))
    with_failure(typemax(Int), f, args...)
    return ALLOCATIONS[]
end

"Call `f`, and let the allocation number `k` fail. Returns `(threw, result or exception)`"
function with_failure(k::Int, @nospecialize(f), @nospecialize(args...))
    call = prepare(:alloc, f, args...)
    try
        ALLOCATIONS[] = 0
        FAIL_AT[] = k
        r = invokelatest(call)
        return (false, r)
    catch e
        return (true, e)
    finally
        FAIL_AT[] = 0
    end
end
###########
# O-value #
###########

"""
    improper(x) -> Union{Nothing,String}

Looks at `x` and at everything that can be reached from it, and returns what breaks an invariant on which Base or the compiler relies, or `nothing`.
"""
function improper(@nospecialize x)
    seen = Base.IdSet{Any}()
    todo = Any[x]
    while !isempty(todo)
        what = improper1(pop!(todo), seen, todo)
        what === nothing || return what
    end
    return nothing
end

const Skipped = Union{Type,Module,Symbol,Method,MethodInstance,CodeInstance,Core.TypeName,Task,Core.TypeVar,Core.SimpleVector}
function improper1(@nospecialize(x), seen, todo)
    x isa Skipped && return nothing
    if ismutable(x) && !(x isa String)
        x in seen && return nothing
        push!(seen, x)
    end
    T = typeof(x)
    x isa String && return ncodeunits(x) < 0 ? "a String with a negative size" : nothing
    if x isa GenericMemory
        length(x) >= 0 || return "a $T with a negative length"
        return improper_elements(x, eachindex(x), todo)
    end
    if x isa Array
        ref, size = getfield(x, :ref), getfield(x, :size)
        all(>=(0), size) || return "an array with the size $size"
        n = prod(big, size; init=big(1))
        n == length(x) || return "an array whose size $size overflows"
        n == 0 && return nothing
        i = Core.memoryrefoffset(ref)
        1 <= i && i + n - 1 <= length(ref.mem) || return "an array of the size $size that does not fit into its memory"
        # what the memory has before and after the array may never have been written
        return improper_elements(ref.mem, i:i+Int(n)-1, todo)
    end
    if x isa Dict
        what = invariant(x)
        what === nothing || return what
        filled = Int[i for i in 1:length(x.slots) if Base.isslotfilled(x, i)]
        what = improper_elements(x.keys, filled, todo)
        return what === nothing ? improper_elements(x.vals, filled, todo) : what
    end
    what = invariant(x)
    what === nothing || return what
    if isbits(x)
        r = Ref{T}(x)
        return sizeof(T) == 0 ? nothing : GC.@preserve r improper_bits(T, Ptr{UInt8}(Base.unsafe_convert(Ptr{T}, r)))
    end
    for i in 1:nfields(x)
        isdefined(x, i) && push!(todo, getfield(x, i))
    end
    return nothing
end

function improper_elements(mem::GenericMemory, at, todo)
    E = eltype(mem)
    if isbitstype(E)
        has_invariant(E) && GC.@preserve mem for i in at
            what = improper_bits(E, Ptr{UInt8}(pointer(mem)) + (i - 1) * Base.elsize(typeof(mem)))
            what === nothing || return "element $i of a $(typeof(mem)) is $what"
        end
    elseif !(E isa Union && Base.isbitsunion(E))
        for i in at
            isassigned(mem, i) && push!(todo, mem[i])
        end
    end
    return nothing
end

const Ranges = Union{UnitRange,StepRange,Base.OneTo}
has_invariant(@nospecialize T) = T === Bool || T <: Ranges || (T isa DataType && any(has_invariant, fieldtypes(T)))
# A value of a type without references, that lies at `p`
function improper_bits(@nospecialize(T), p::Ptr{UInt8})
    if T === Bool
        b = unsafe_load(p)
        return b <= 0x01 ? nothing : "a Bool with the byte $b"
    end
    T isa DataType && !isprimitivetype(T) || return nothing
    if T <: Ranges
        what = invariant(unsafe_load(Ptr{T}(p)))
        what === nothing || return what
    end
    for i in 1:fieldcount(T)
        F = fieldtype(T, i)
        F isa DataType && isconcretetype(F) || continue
        what = improper_bits(F, p + fieldoffset(T, i))
        what === nothing || return what
    end
    return nothing
end

invariant(@nospecialize x) = nothing
invariant(r::Base.OneTo) = r.stop >= 0 ? nothing : "OneTo($(r.stop))"
invariant(r::UnitRange{<:Integer}) = r.stop == Base.unitrange_last(r.start, r.stop) ? nothing : "a UnitRange from $(r.start) to $(r.stop)"
function invariant(r::StepRange{<:Integer})
    r.step == 0 && return "a StepRange with the step 0"
    r.stop == Base.steprange_last(r.start, r.step, r.stop) ? nothing : "a StepRange from $(r.start) by $(r.step) to $(r.stop)"
end
invariant(s::SubString) = s.offset >= 0 && s.ncodeunits >= 0 && s.offset + s.ncodeunits <= ncodeunits(s.string) ? nothing : "a SubString outside of its string"
function invariant(b::BitArray)
    n = prod(big, size(b); init=big(1))
    n >= 0 && n == length(b) && length(b.chunks) == Base.num_bit_chunks(Int(n)) || return "a BitArray whose size does not agree"
    n % 64 == 0 || b.chunks[end] & ~Base._msk_end(Int(n)) == 0 ? nothing : "a BitArray with bits behind its end"
end
function invariant(v::SubArray)
    all(>=(0), size(v)) || return "a view with the size $(size(v))"
    return isempty(v) || checkbounds(Bool, parent(v), parentindices(v)...) ? nothing : "a view outside of its parent"
end
invariant(io::IOBuffer) = 0 <= io.size <= length(io.data) && 1 <= io.ptr ? nothing : "an IOBuffer of the size $(io.size) in $(length(io.data)) bytes"
invariant(s::Set) = invariant(s.dict)
function invariant(d::Dict)
    n = length(d.slots)
    length(d.keys) == length(d.vals) == n && (n == 0 || ispow2(n)) || return "a Dict with $n slots, $(length(d.keys)) keys and $(length(d.vals)) values"
    filled = count(i -> Base.isslotfilled(d, i), 1:n)
    filled == d.count || return "a Dict with the count $(d.count) and $filled entries"
    count(i -> Base.isslotmissing(d, i), 1:n) == d.ndel || return "a Dict with a wrong number of deleted entries"
    n == 0 || filled < n || return "a Dict without an empty slot"
    return nothing
end

# The statements of the compiler, five lists for the same positions
function invariant(s::C.InstructionStream)
    n = length(s.stmt)
    length(s.type) == length(s.info) == length(s.flag) == n && length(s.line) == 3n ? nothing :
        "an InstructionStream with $n statements, $(length(s.type)) types, $(length(s.info)) infos, $(length(s.flag)) flags and $(length(s.line)) numbers of lines"
end

############
# O-method #
############

"""
    ran_methods(world::UInt) -> Vector{Method}

The methods that were defined after `world` and have compiled code. Calls that were inlined do not show, so the process needs `--inline=no`. A function that inference evaluated shows.
"""
function ran_methods(world::UInt)
    r = Method[]
    Base.visit(Core.methodtable) do m
        if m isa Method && m.primary_world > world && any(has_code, Base.specializations(m))
            push!(r, m)
        end
        true
    end
    return r
end
function has_code(mi)
    mi isa MethodInstance && isdefined(mi, :cache) || return false
    constant = unsafe_load(cglobal(:jl_fptr_const_return_addr, Ptr{Cvoid}))     # the result is known, and nothing runs
    ci = mi.cache
    while true
        code = @atomic :acquire ci.invoke
        ci.owner === nothing && code != C_NULL && code != constant && return true
        isdefined(ci, :next) || return false
        ci = ci.next
    end
end

end # module BorrowOracles

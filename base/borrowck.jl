# This file is a part of Julia. License is MIT: https://julialang.org/license

# The user-facing side of the borrow checker: signatures, markers, library types, the table of trusted functions, and
# `check_program`. All of this is experimental. The analysis is in Compiler/src/ssair/borrowck.jl, and the rules in
# doc/src/devdocs/borrowck.md.

"""
    BorrowCheckError(rule::Symbol, msg::String, func::String, file::String, line::Int)

A violation of the rules of the borrow checker. It is thrown by a method that was defined with [`@borrowck`](@ref) or
[`@own`](@ref) and violates them, instead of running its body, and by [`@check_program`](@ref).

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
struct BorrowCheckError <: Exception
    rule::Symbol
    msg::String
    func::String
    file::String
    line::Int
end

function showerror(io::IO, e::BorrowCheckError)
    print(io, "BorrowCheckError: ", e.msg, " [", e.rule, "]")
    print(io, "\n  in `", e.func, "` at ", e.file, ":", e.line)
    src = _borrowck_source_line(e.file, e.line)
    src === nothing || print(io, "\n    ", lpad(string(e.line), 4), " | ", src)
    nothing
end

function _borrowck_source_line(file::String, line::Int)
    (line > 0 && isfile(file)) || return nothing
    for (i, l) in enumerate(eachline(file))
        i == line && return String(strip(l))
    end
    return nothing
end

function _borrowck_error(rule::Symbol, msg::String, mi, line::Int)
    m = mi isa Core.MethodInstance ? mi.def : nothing
    m isa Method || return BorrowCheckError(rule, msg, "?", "?", line)
    return BorrowCheckError(rule, msg, string(m.name), string(m.file), line)
end

##############
# Signatures #
##############

_borrowck_guard() = compilerbarrier(:type, true)::Bool # inference knows this function, see `Compiler.BCK_GUARD`
@noinline _borrowck_unchecked() = throw(BorrowCheckError(:unchecked, "the method was not checked", "?", "?", 0))

"""
    @own [arg=mode ...] [ret=origin] function f(args...) ... end
    @own trusted=:reason [arg=mode ...] [ret=origin] function f(args...) ... end

Define a method with an ownership signature. The borrow checker looks for violations of it in the body, and callers rely on
it.

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

Each `arg=mode` says what the method does with the objects that can be reached from an argument:

- `:borrow`: it only reads them. This is the default.
- `:mut`: it may change them.
- `:move`: it takes them. The caller must not use them afterwards.
- `into(other)`: it may store the argument in the argument `other`, or the other way around.

`ret` says where the result comes from: `:fresh` (new and owned by the caller, the default), `:static` (immutable), or
the name of the argument that it may refer to. `self` names the called object of a closure or functor. Modes of arguments
that hold no references have no effect.

If the body violates the rules, then a call of the method throws a [`BorrowCheckError`](@ref). With `trusted`, the body
is not checked at all, and the signature is taken for granted. The reason appears in the report of
[`check_program`](@ref). A trusted method has to be memory safe for all arguments that satisfy its signature.

# Examples
```jldoctest
julia> @own v=:mut function add_twice!(v::Vector{Int}, x::Int)
           push!(v, x)
           push!(v, x)
           return nothing
       end;

julia> v = [1]; add_twice!(v, 5); v
3-element Vector{Int64}:
 1
 5
 5
```
"""
macro own(args...)
    isempty(args) && throw(ArgumentError("@own: expected a method definition"))
    parts = Any[]
    trusted = false
    for a in args[1:end-1]
        isexpr(a, :(=), 2) && a.args[1] isa Symbol || throw(ArgumentError("@own: expected `argument=mode`, got `$a`"))
        name, mode = a.args
        mode isa QuoteNode && (mode = mode.value)
        if isexpr(mode, :call, 2) && mode.args[1] === :into && mode.args[2] isa Symbol
            mode = Symbol("into ", mode.args[2])
        elseif name === :trusted
            trusted = true
            mode isa Union{Symbol,String} || throw(ArgumentError("@own: `trusted` needs a reason"))
            mode = Symbol(mode)
        end
        mode isa Symbol || throw(ArgumentError("@own: unknown mode `$mode` for `$name`"))
        push!(parts, name, mode)
    end
    return esc(_borrowck_definition(__module__, __source__, args[end], parts, !trusted, "@own"))
end

"""
    @borrowck function f(args...) ... end

Define a method that is checked by the borrow checker, with the default signature: all arguments are borrowed, and the
result is fresh. This is [`@own`](@ref) without any `arg=mode`. If the method violates the rules, then a call of it throws
a [`BorrowCheckError`](@ref).

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

The rules are, in short:

- After [`move`](@ref) or [`drop!`](@ref), or after a value was given to a task, a channel, or a `:move` argument, neither
  it nor anything that may be linked with it can be used.
- Borrowed arguments are not changed, unless they are `:mut`, and not given away.
- A `:mut` argument is distinct from the other arguments.
- Raw pointers are only used within `GC.@preserve`, and until their object is changed.
- Globals are constant, and immutable or synchronized.

[`check_program`](@ref) looks for violations in a whole program.

# Examples
```jldoctest
julia> @borrowck function f()
           v = [1, 2, 3]
           w = move(v)
           return length(v) + length(w)
       end;

julia> try f() catch e; e.rule end
:use_after_move
```
"""
macro borrowck(ex)
    return esc(_borrowck_definition(__module__, __source__, ex, Any[], true, "@borrowck"))
end

function _borrowck_definition(mod::Module, source::LineNumberNode, @nospecialize(ex), parts::Vector{Any}, checked::Bool, what::String)
    while true
        if isexpr(ex, :escape) && length(ex.args) == 1
            ex = ex.args[1]
        elseif isexpr(ex, :macrocall)
            ex = macroexpand(mod, ex; recursive=false)
        elseif isexpr(ex, :block) && count(a -> !(a isa LineNumberNode), ex.args) == 1
            ex = ex.args[findfirst(a -> !(a isa LineNumberNode), ex.args)]
        else
            break
        end
    end
    is_function_def(ex) && length(ex.args) == 2 || throw(ArgumentError("$what: expected a method definition"))
    body = ex.args[end]
    block = Expr(:block, source, Expr(:meta, :own, parts...))
    if checked
        # Inference must not conclude that the method cannot throw, or callers would lose their handlers.
        # The compiler replaces the body after inference if it is rejected.
        push!(block.args, :($(GlobalRef(Base, :_borrowck_guard))() || $(GlobalRef(Base, :_borrowck_unchecked))()))
    else
        # A call without effects would be removed before the checker sees it, and with it what the signature says
        push!(block.args, Expr(:call, GlobalRef(Core, :donotdelete)))
    end
    push!(block.args, body)
    return Expr(ex.head, ex.args[1:end-1]..., block)
end

###########
# Markers #
###########

# These are recognized by identity in the compiler, so they must remain calls.

"""
    move(x)

Return `x`, giving up `x` itself: in a method that is checked by the borrow checker, neither `x` nor anything that may be
linked with it can be used afterwards, only the result.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).

See also [`@borrowck`](@ref), [`drop!`](@ref).
"""
@noinline move(x) = (donotdelete(x); x)

"""
    drop!(x)

End the life of `x`, and of everything that may be linked with it. In a method that is checked by the borrow checker, `x`
has to be owned by the method, and cannot be used afterwards. For [`Owned`](@ref) memory, this frees it. For other objects,
nothing happens at run time.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
@noinline drop!(x) = (donotdelete(x); nothing)

"""
    borrow(x)

Return `x`. This documents that `x` is only read through the result.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
@noinline borrow(x) = (donotdelete(x); x)

"""
    borrow_mut(x)

Return `x`, as an exclusive borrow. [`check_program`](@ref) warns if `x` is used otherwise while the result is still
needed. This does not matter for memory safety.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
@noinline borrow_mut(x) = (donotdelete(x); x)

#################
# Library types #
#################

"""
    Owned{T}(n)

Memory for `n` elements of a plain-data type `T` that is not managed by the garbage collector. Every access is checked, and
throws if the memory was freed already. [`drop!`](@ref) frees it. In a method that is checked by the borrow checker, this is
not needed: the memory is freed after the last use. Otherwise a finalizer does it.

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

# Examples
```jldoctest
julia> o = Base.Owned{Int}(3); fill!(o, 7); o[2] = 1; sum(o[i] for i in 1:3)
15

julia> drop!(o); o[1]
ERROR: ArgumentError: the memory was freed
[...]
```
"""
mutable struct Owned{T}
    ptr::Ptr{T}
    len::Int
    global function _new_owned(::Type{T}, n::Int) where {T}
        isbitstype(T) || throw(ArgumentError("Owned{$T}: the element type has to be plain data"))
        n >= 0 || throw(ArgumentError("Owned: the length has to be >= 0"))
        nb = Core.checked_dims(max(sizeof(T), 1), n)
        p = Libc.malloc(max(nb, 1) % UInt)
        p == C_NULL && throw(OutOfMemoryError())
        return finalizer(_free_owned, new{T}(p, n))
    end
end

function _free_owned(o::Owned)
    p = o.ptr
    o.ptr = C_NULL
    o.len = 0
    Libc.free(p)
    return nothing
end

@own trusted=:allocates_and_registers_the_finalizer function Owned{T}(n::Integer) where {T}
    return _new_owned(T, Int(n))
end
@own trusted=:reads_the_length length(o::Owned) = o.len
@own trusted=:computes_a_range eachindex(o::Owned) = OneTo(length(o))
@own trusted=:checked_access function getindex(o::Owned{T}, i::Int) where {T}
    GC.@preserve o begin
        p = o.ptr
        p == C_NULL && throw(ArgumentError("the memory was freed"))
        1 <= i <= o.len || throw(BoundsError(o, i))
        return unsafe_load(p, i)
    end
end
@own trusted=:checked_access o=:mut ret=:o function setindex!(o::Owned{T}, x::T, i::Int) where {T}
    GC.@preserve o begin
        p = o.ptr
        p == C_NULL && throw(ArgumentError("the memory was freed"))
        1 <= i <= o.len || throw(BoundsError(o, i))
        unsafe_store!(p, x, i)
    end
    return o
end
@own o=:mut ret=:o function fill!(o::Owned{T}, x::T) where {T}
    for i in 1:length(o)
        o[i] = x
    end
    return o
end
show(io::IO, o::Owned{T}) where {T} = print(io, "Owned{", T, "}(", o.ptr == C_NULL ? "freed" : o.len, ")")

# The caller owns the region, so nobody can use the memory
@noinline drop!(o::Owned) = finalize(o)

"""
    Locked(x)

Give `x` to a new lock. It can only be reached through [`with_lock`](@ref), so tasks can share a `Locked`.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
mutable struct Locked{T}
    const lock::ReentrantLock
    const value::T
    Locked(x) = new{typeof(x)}(ReentrantLock(), x)
end
show(io::IO, l::Locked{T}) where {T} = print(io, "Locked{", T, "}(...)")

"""
    with_lock(f, l::Locked)

Call `f` with the value in `l` while the lock is held, and return its result. `f` must not keep the value, or return
anything that refers to it. This throws if the task holds the lock already.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).

# Examples
```jldoctest
julia> using Base: Locked, with_lock

julia> l = Locked(Int[]);

julia> with_lock(l) do v
           push!(v, 5)
           nothing
       end

julia> with_lock(length, l)
1
```
"""
function with_lock(f, l::Locked)
    lk = l.lock
    (@atomic :monotonic lk.locked_by) === current_task() &&
        throw(ConcurrencyViolationError("with_lock: the task holds this lock already"))
    lock(lk)
    try
        return f(l.value)
    finally
        unlock(lk)
    end
end

"""
    checked_pointer(a::Array, n::Int)

The same as `pointer(a)`, but throw if `a` has fewer than `n` elements. If `n` is a literal, then the borrow checker knows
that `n` elements can be accessed.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
function checked_pointer(a::Array, n::Int)
    0 <= n <= length(a) || throw(BoundsError(a, n))
    return pointer(a)
end

####################
# Hints            #
####################

# The compiler inserts calls of these where it has concluded that an object is dead. `id` is the number of the hint in the
# certificate. The extra operand of the foreign call is a root of a constant, which has no effect; it keeps the number.
# `_release_hint` is for arrays that were allocated by the method or a callee, and `_release_large_hint` for those in fields.
# Memory of at most 2000 bytes is in one cell of a pool with its header. That is freed for more than 500 bytes, below which it does not pay off.
for f in (:_release_hint, :_release_large_hint)
    release(size) = quote
        if slt_int(2000, $size)
            $(Expr(:foreigncall, QuoteNode(:jl_gc_release_memory), Cint, Core.svec(Any), 0, QuoteNode(:ccall), :m, :m, :id))
        elseif $(f === :_release_hint) && slt_int(500, $size)
            $(Expr(:foreigncall, QuoteNode(:jl_gc_free_inline_memory), Cint, Core.svec(Any), 0, QuoteNode(:ccall), :m, :m, :id))
        end
    end
    @eval function $f(id::Int, m::Memory)
        @inline
        size = Core.sizeof(m)
        $(release(:size))
        return nothing
    end
    @eval function $f(id::Int, a::Array)
        @inline
        m = getfield(getfield(a, :ref), :mem)
        size = Core.sizeof(m)
        $(release(:size))
        return nothing
    end
    # Look at the size of the array, and load its buffer only if that is large. Otherwise LLVM keeps the header of a small array that
    # it could have removed. Only builtin functions can be used here, since no other call is inlined.
    for (N, len) in ((1, :(getfield(getfield(a, :size), 1))), (2, :(mul_int(getfield(getfield(a, :size), 1), getfield(getfield(a, :size), 2)))))
        @eval function $f(id::Int, a::Array{T,$N}) where {T}
            @inline
            size = mul_int($len, elsize(typeof(a)))
            if slt_int(500, size)
                m = getfield(getfield(a, :ref), :mem)
                $(release(:size))
            end
            return nothing
        end
    end
end
# After a call that may have given the array `a` another buffer than `m`. That `a` is an operand tells the check of the
# optimized code which kind of hint this is.
@eval function _growth_hint(id::Int, m::Memory, a::Array)
    @inline
    # In this order LLVM can remove both for the path on which the array did not grow, if that is inlined.
    if m !== getfield(getfield(a, :ref), :mem) && slt_int(2000, Core.sizeof(m))
        $(Expr(:foreigncall, QuoteNode(:jl_gc_release_memory), Cint, Core.svec(Any), 0, QuoteNode(:ccall), :m, :m, :id, :a))
    end
    return nothing
end
# Unlike `finalize`, this takes constant time. A finalizer that it does not find runs after the object was collected.
@noinline _finalize_hint(id::Int, @nospecialize(x)) = (ccall(:jl_gc_finalize_recent, Cint, (Any,), x); nothing)

##############################
# The table of trusted code  #
##############################

# Models: what functions that take functions do with them, in terms of simpler operations. The checker looks at these
# instead of the real ones, which only differ in how they get to the elements.
_locked_take(l::Locked) = (donotdelete(l); l.value)
_locked_put(l::Locked, x) = (donotdelete(l, x); nothing) # a call that is not removed
function _model_with_lock(f, l)
    x = _locked_take(l)
    local r
    try
        r = f(x)
    catch
        _locked_put(l, x)
        rethrow()
    end
    _locked_put(l, x)
    return r
end
_model_items(xs) = xs
# Tuples of numbers. Inference does not always find the type of its state.
_model_items(xs::Iterators.ProductIterator) = Vector{eltype(xs)}()
_model_add(out, x) = (donotdelete(out, x); nothing) # stores `x` in the new array `out`, which nobody else has yet
function _model_map(f, xs)
    out = Any[]
    for x in _model_items(xs)
        _model_add(out, f(x))
    end
    return out
end
_model_collect(g::Generator) = _model_map(g.f, g.iter)
function _model_foreach(f, xs)
    for x in _model_items(xs)
        f(x)
    end
    return nothing
end
# The tuple has all results
function _model_ntuple(f, n)
    x = f(1)
    for i in 2:n
        x = f(i)
    end
    return (x,)
end
_model_number(x) = (donotdelete(x); nothing)
function _model_sum(f, xs)
    s = 0
    for x in _model_items(xs)
        _model_number(f(x))
    end
    return s
end
_model_sum(g::Generator) = _model_sum(g.f, g.iter)
_model_mapreduce(f, op::Union{typeof(+),typeof(*),typeof(min),typeof(max)}, xs) = _model_sum(f, xs)
_model_next(c::Channel) = isopen(c) ? (take!(c), nothing) : nothing
_model_next(c::Channel, state) = _model_next(c)
# `f` runs while nothing refers to an entry of `d`
function _model_get!(f, d, k)
    haskey(d, k) && return d[k]
    x = f()
    d[k] = x
    return x
end
function _model_test(f, xs)
    n = 0
    for x in _model_items(xs)
        f(x)::Bool && (n += 1)
    end
    return n
end
# `any` and `all` go on if `f` returns `missing`, and the caller sees the error for something else
function _model_anyall(f, xs)
    n = 0
    for x in _model_items(xs)
        f(x) === true && (n += 1)
    end
    return n == 1 ? missing : n == 0
end
_model_anyall(g::Generator) = _model_anyall(g.f, g.iter)
function _model_filter(f, xs::Vector{T}) where {T}
    out = T[]
    for x in _model_items(xs)
        f(x)::Bool && _model_add(out, x)
    end
    return out
end
_model_test(g::Generator) = _model_test(g.f, g.iter)
_model_collect(xs) = _model_map(identity, xs)
# The algorithms count how often a comparison is true, so they stay in the array also if the comparisons are inconsistent
_model_key(x) = (donotdelete(x); nothing)
function _model_sort!(f, xs)
    reverse!(xs)
    for x in _model_items(xs)
        _model_key(f(x))
    end
    return xs
end
_model_sort!(kw::NamedTuple, ::typeof(sort!), xs) = _model_sort!(kw.by, xs)
# Nobody else has the array that `sort` changes
function _model_sorted(f, xs)
    for x in xs
        _model_key(f(x))
    end
    return copy(xs)
end
_model_sorted(kw::NamedTuple, ::typeof(sort), xs) = _model_sorted(kw.by, xs)

const _BNum = Union{Bool,Int8,Int16,Int32,Int64,Int128,UInt8,UInt16,UInt32,UInt64,UInt128,Float16,Float32,Float64,
                    ComplexF32,ComplexF64}
const _BInt = Union{Int8,Int16,Int32,Int64,Int128,UInt8,UInt16,UInt32,UInt64,UInt128}
const _BStr = Union{String,SubString{String}}
const _BKey = Union{_BNum,Char,Symbol,_BStr}
const _BPrint = Union{_BKey,Nothing,VersionNumber}
const _BView = SubArray{T,N,<:Array} where {T,N}
const _BArr = Union{Array{T,N},SubArray{T,N,<:Array}} where {T,N}
const _BRange = Union{UnitRange{Int},StepRange{Int,Int},OneTo{Int}}
const _BSort = Union{_BNum,Char,_BStr,Tuple{Vararg{_BKey}}}
const _BSplit = SplitIterator{<:_BStr,<:Union{_BStr,Char,Fix2{typeof(isequal),Char},typeof(isspace)}}
# What the functions with a model may iterate over. The length of the iterator has to be right, as Base relies on it.
const _BIter0 = Union{Array,SubArray{<:Any,<:Any,<:Array},_BRange,Dict{<:_BKey},Set{<:_BKey},KeySet{<:_BKey,<:Dict},
                      ValueIterator{<:Dict{<:_BKey}},_BStr,_BSplit,Iterators.ProductIterator{<:Tuple{Vararg{_BRange}}}}
_BWrap(I) = Union{I,Generator{<:I},Iterators.Filter{<:Any,<:I},Iterators.Enumerate{<:I},Iterators.Zip{<:Tuple{Vararg{I}}},
                  Iterators.Flatten{<:I}}
const _BIter = _BWrap(_BWrap(_BIter0))
const _BIndex = Union{Int,CartesianIndex}

function _borrowck_table!()
    Compiler.eval(:(empty!(BCK_TRUSTED); empty!(BCK_SPECIAL); empty!(BCK_SYNC); empty!(BCK_FINALIZED); empty!(BCK_GUARDED); empty!(BCK_SHRINK);
                    empty!(BCK_WAITING); empty!(BCK_FIELDS); empty!(BCK_PLAIN_TYPES);
                    empty!(BCK_MAKERS); empty!(BCK_FREE_TYPES); empty!(BCK_TASK_SETUP)))
    T = Compiler.BCK_TRUSTED
    # Tuple of the argument types, without the function, but with the type for a constructor
    function t(f, @nospecialize(sig), modes, @nospecialize(ret), reason::String; model=nothing)
        key = f isa Type ? unwrap_unionall(f).name : f
        push!(get!(() -> Compiler.BckTrusted[], T, key), Compiler.BckTrusted(sig, Any[modes...], ret, reason, model))
        nothing
    end
    b, m = :borrow, :mut
    I = Vararg{_BIndex}

    # arrays, for any element type: no code of the element type is called
    for f in (length, size, axes, isempty, eachindex, firstindex, lastindex, ndims, keys, LinearIndices, CartesianIndices, eltype)
        f isa Type ? t(f, Tuple{Type{f},_BArr}, (b,), :fresh, "reads the size") : t(f, Tuple{_BArr}, (b,), :fresh, "reads the size")
    end
    t(size, Tuple{_BArr,Int}, (b,), :fresh, "reads the size")
    t(axes, Tuple{_BArr,Int}, (b,), :fresh, "reads the size")
    t(lastindex, Tuple{_BArr,Int}, (b,), :fresh, "reads the size")
    t(checkbounds, Tuple{Type{Bool},_BArr,I}, (b,), :fresh, "compares an index with the size")
    t(checkbounds, Tuple{_BArr,I}, (b,), :fresh, "compares an index with the size")
    t(isassigned, Tuple{Array,Vararg{Int}}, (b,), :fresh, "checks the index and reads an element")
    t(getindex, Tuple{_BArr,I}, (b,), 1, "checks the index and reads an element")
    t(getindex, Tuple{Vector,_BRange}, (b,), -1, "checks the range and copies elements")
    t(getindex, Tuple{Array,Union{Colon,Int,_BRange},Union{Colon,Int,_BRange}}, (b,), -1, "checks the ranges and copies elements")
    t(getindex, Tuple{Vector,Union{Vector{Int},Vector{Bool},BitVector}}, (b,), -1, "checks the indices and copies elements")
    t(setindex!, Tuple{_BArr{E},E,I} where E, (m, 1, b), 1, "checks the index and writes an element")
    t(setindex!, Tuple{_BArr{<:_BNum},_BNum,I}, (m, b), 1, "converts a number, checks the index and writes an element")
    t(iterate, Tuple{_BArr}, (b,), 1, "reads the first element, if any")
    t(iterate, Tuple{Array,Int}, (b,), 1, "checks the position and reads an element")
    t(iterate, Tuple{_BView,Tuple{Vararg{Union{Int,OneTo{Int},LinearIndices,CartesianIndices,CartesianIndex}}}}, (b,), 1, "checks the position and reads an element")
    t(first, Tuple{_BArr}, (b,), 1, "reads the first element, with a check")
    t(last, Tuple{_BArr}, (b,), 1, "reads the last element, with a check")
    t(push!, Tuple{Vector{E},Vararg{E}} where E, (m, 1), 1, "grows the array and writes elements")
    t(push!, Tuple{Vector{<:_BNum},_BNum}, (m, b), 1, "converts a number, grows the array and writes it")
    t(pushfirst!, Tuple{Vector{E},Vararg{E}} where E, (m, 1), 1, "grows the array and writes elements")
    t(pop!, Tuple{Vector}, (m,), 1, "throws if the array is empty, or takes the last element")
    t(popfirst!, Tuple{Vector}, (m,), 1, "throws if the array is empty, or takes the first element")
    t(insert!, Tuple{Vector{E},Int,E} where E, (m, b, 1), 1, "checks the index, moves elements and writes one")
    t(deleteat!, Tuple{Vector,Union{Int,UnitRange{Int}}}, (m, b), 1, "checks the index and moves elements")
    t(append!, Tuple{Vector{E},Vector{E}} where E, (m, -1), 1, "grows the array and copies elements")
    t(append!, Tuple{Vector{<:_BNum},Union{Vector{<:_BNum},_BRange}}, (m, b), 1, "grows the array and copies numbers")
    t(resize!, Tuple{Vector,Int}, (m, b), 1, "grows or shrinks the array, throws if the length is negative; any bits are a proper element")
    t(sizehint!, Tuple{Vector,Int}, (m, b), 1, "may reallocate the buffer")
    t(empty!, Tuple{Vector}, (m,), 1, "shrinks the array")
    t(copy, Tuple{Array}, (b,), -1, "copies the elements to a new array")
    t(copyto!, Tuple{Array{E},Array{E}} where E, (m, -1), 1, "checks the lengths and copies elements")
    t(copyto!, Tuple{Array{E},Int,Array{E},Int,Int} where E, (m, b, -1, b, b), 1, "checks the ranges and copies elements")
    t(similar, Tuple{Array}, (b,), :fresh, "allocates an array; any bits are a proper element")
    t(similar, Tuple{Array,Union{Int,Tuple{Vararg{Int}}}}, (b,), :fresh, "allocates an array; any bits are a proper element")
    t(similar, Tuple{Array,Type,Vararg{Int}}, (b,), :fresh, "allocates an array; any bits are a proper element")
    t(fill!, Tuple{_BArr{E},E} where E, (m, 1), 1, "writes all elements")
    t(fill!, Tuple{_BArr{<:_BNum},_BNum}, (m, b), 1, "converts a number and writes all elements")
    t(fill, Tuple{Any,Vararg{Int}}, (b,), 1, "allocates an array and writes all elements")
    t(zeros, Tuple{Vararg{Int}}, (b,), :fresh, "allocates an array of zeros")
    t(zeros, Tuple{Type{<:_BNum},Vararg{Int}}, (b,), :fresh, "allocates an array of zeros")
    t(ones, Tuple{Vararg{Int}}, (b,), :fresh, "allocates an array of ones")
    t(ones, Tuple{Type{<:_BNum},Vararg{Int}}, (b,), :fresh, "allocates an array of ones")
    t(Array, Tuple{Type{<:Array},UndefInitializer,Vararg{Int}}, (b,), :fresh, "allocates an array; any bits are a proper element, and reading an undefined reference throws")
    t(Array, Tuple{Type{Vector{E}}} where E, (b,), :fresh, "allocates an empty array")
    t(Array, Tuple{Type{<:Array{E}},Array{E}} where E, (b,), -1, "copies the elements to a new array")
    t(vect, Tuple{Vararg{E}} where E, (:link,), :link, "allocates an array of its arguments")
    t(vect, Tuple{Vararg{_BNum}}, (b,), :fresh, "converts numbers and allocates an array of them")
    t(getindex, Tuple{Type{E},Vararg{E}} where E, (b, :link), :link, "allocates an array of its arguments")
    t(getindex, Tuple{Type{<:_BNum},Vararg{_BNum}}, (b,), :fresh, "converts numbers and allocates an array of them")
    t(hcat, Tuple{Vararg{Union{_BNum,Vector{<:_BNum}}}}, (b,), :fresh, "allocates an array of numbers")
    t(vcat, Tuple{Vararg{Union{_BNum,Vector{<:_BNum}}}}, (b,), :fresh, "allocates an array of numbers")
    t(hvcat, Tuple{Tuple{Vararg{Int}},Vararg{_BNum}}, (b,), :fresh, "allocates a matrix of numbers")
    t(vcat, Tuple{Vararg{Vector{E}}} where E<:_BStr, (b,), :fresh, "allocates an array of strings")
    t(collect, Tuple{_BRange}, (b,), :fresh, "allocates an array of integers; their number is known not to overflow")
    t(collect, Tuple{Array}, (b,), -1, "copies the elements to a new array")
    t(collect, Tuple{String}, (b,), :fresh, "allocates an array of characters")
    t(reshape, Tuple{Array,Vararg{Union{Int,Colon}}}, (b,), 1, "checks the length; the result shares the buffer")
    t(reshape, Tuple{Array,Tuple{Vararg{Int}}}, (b,), 1, "checks the length; the result shares the buffer")
    t(vec, Tuple{Array}, (b,), 1, "the result shares the buffer")
    t(view, Tuple{_BArr,Vararg{Union{Int,Colon,_BRange}}}, (b,), 1, "checks the ranges; the result refers to the array")
    t(Broadcast.dotview, Tuple{_BArr,Vararg{Union{Int,Colon,_BRange}}}, (b,), 1, "checks the ranges; the result refers to the array")
    t(parent, Tuple{_BView}, (b,), 1, "the array that the view refers to")
    t(reverse!, Tuple{Vector}, (m,), 1, "swaps elements")
    t(reverse, Tuple{Vector}, (b,), -1, "copies the elements to a new array")

    # arrays of numbers
    A = _BArr{<:_BNum}
    for f in (sum, prod, maximum, minimum, extrema, argmax, argmin, issorted, findmax, findmin)
        t(f, Tuple{A}, (b,), :fresh, "reads all numbers")
    end
    t(cumsum, Tuple{Vector{<:_BNum}}, (b,), :fresh, "reads all numbers and allocates an array")
    t(any, Tuple{_BArr{Bool}}, (b,), :fresh, "reads all elements")
    t(all, Tuple{_BArr{Bool}}, (b,), :fresh, "reads all elements")
    t(count, Tuple{_BArr{Bool}}, (b,), :fresh, "reads all elements")
    t(sort!, Tuple{Vector{<:_BSort}}, (m,), 1, "permutes elements; comparison is from Base")
    t(sort, Tuple{Vector{<:_BSort}}, (b,), :fresh, "copies and permutes elements; comparison is from Base")
    t(sortperm, Tuple{Vector{<:_BSort}}, (b,), :fresh, "reads the elements; comparison is from Base")
    let R = @NamedTuple{rev::Bool}
        t(Core.kwcall, Tuple{R,typeof(sort!),Vector{<:_BSort}}, (b, b, m), 3, "permutes elements; comparison is from Base")
        t(Core.kwcall, Tuple{R,typeof(sort),Vector{<:_BSort}}, (b,), :fresh, "copies and permutes elements; comparison is from Base")
    end
    for f in (searchsorted, searchsortedfirst, searchsortedlast)
        t(f, Tuple{Vector{<:_BNum},_BNum}, (b,), :fresh, "compares numbers at positions between the first and the last")
        t(f, Tuple{Vector{<:_BStr},_BStr}, (b,), :fresh, "compares strings at positions between the first and the last")
    end
    t(unique, Tuple{Vector{<:_BKey}}, (b,), :fresh, "copies elements; hashes and comparison are from Base")
    t(in, Tuple{_BKey,_BArr{<:_BKey}}, (b,), :fresh, "compares the elements")
    t(findfirst, Tuple{_BArr{Bool}}, (b,), :fresh, "reads the elements")
    t(findall, Tuple{Vector{Bool}}, (b,), :fresh, "reads the elements and allocates an array")
    t(==, Tuple{_BArr{<:_BKey},_BArr{<:_BKey}}, (b, b), :fresh, "compares the elements")
    t(isequal, Tuple{_BArr{<:_BKey},_BArr{<:_BKey}}, (b, b), :fresh, "compares the elements")
    t(+, Tuple{Array{<:_BNum,N},Array{<:_BNum,N}} where N, (b, b), :fresh, "adds to a new array, after a check of the sizes")
    t(-, Tuple{Array{<:_BNum,N},Array{<:_BNum,N}} where N, (b, b), :fresh, "subtracts to a new array, after a check of the sizes")
    t(*, Tuple{_BNum,Array{<:_BNum}}, (b, b), :fresh, "multiplies to a new array")
    t(*, Tuple{Array{<:_BNum},_BNum}, (b, b), :fresh, "multiplies to a new array")
    t(/, Tuple{Array{<:_BNum},_BNum}, (b, b), :fresh, "divides to a new array")
    t(-, Tuple{Array{<:_BNum}}, (b,), :fresh, "negates to a new array")
    t(zero, Tuple{Array{<:_BNum}}, (b,), :fresh, "allocates an array of zeros")
    t(permutedims, Tuple{Matrix{<:_BNum}}, (b,), :fresh, "copies the elements to a new array")

    # dictionaries and sets: hashing and comparison of the keys is from Base
    D = Dict{<:_BKey}
    t(Dict, Tuple{Type{Dict{K,V}}} where {K<:_BKey,V}, (b,), :fresh, "allocates a table")
    t(Dict, Tuple{Type{Dict},Vararg{Pair{K,V}}} where {K<:_BKey,V}, (:link,), :link, "allocates a table of its arguments")
    t(Dict, Tuple{Type{Dict{K,V}},Vararg{Pair{K,V}}} where {K<:_BKey,V}, (:link,), :link, "allocates a table of its arguments")
    for f in (length, isempty)
        t(f, Tuple{Union{D,Set{<:_BKey}}}, (b,), :fresh, "reads the size")
    end
    t(haskey, Tuple{D,_BKey}, (b, b), :fresh, "looks up a key")
    t(getindex, Tuple{D,_BKey}, (b, b), 1, "looks up a key, throws if there is none")
    t(get, Tuple{Dict{<:_BKey,V},_BKey,Any} where V, (b, b, 1), 1, "looks up a key")
    t(get!, Tuple{Dict{K,V},K,V} where {K<:_BKey,V}, (m, b, 1), 1, "looks up a key, or stores a value")
    t(get!, Tuple{Callable,Dict{K},K} where {K<:_BKey}, (), 1, "", model = _model_get!) # with another first argument, that is the dictionary
    t(setindex!, Tuple{Dict{K,V},V,K} where {K<:_BKey,V}, (m, 1, b), 1, "stores a value")
    t(setindex!, Tuple{Dict{K,<:_BNum},_BNum,K} where {K<:_BKey}, (m, b, b), 1, "converts a number and stores it")
    t(delete!, Tuple{Dict{K},K} where {K<:_BKey}, (m, b), 1, "removes a key")
    t(pop!, Tuple{Dict{K},K} where {K<:_BKey}, (m, b), 1, "removes a key and returns the value")
    t(empty!, Tuple{D}, (m,), 1, "removes all keys")
    t(copy, Tuple{D}, (b,), -1, "copies the table")
    t(iterate, Tuple{Union{D,KeySet{<:_BKey,<:Dict},ValueIterator{<:Dict{<:_BKey}}},Vararg{Int}}, (b,), 1, "finds the next entry, with checks")
    t(length, Tuple{Union{KeySet{<:_BKey,<:Dict},ValueIterator{<:Dict{<:_BKey}}}}, (b,), :fresh, "reads the size")
    t(collect, Tuple{Union{KeySet{<:_BKey,<:Dict},ValueIterator{<:Dict{<:_BKey}}}}, (b,), 1, "copies keys or values to a new array")
    t(Set, Tuple{Type{Set{K}}} where {K<:_BKey}, (b,), :fresh, "allocates a set")
    t(Set, Tuple{Type{Set},Vector{<:_BKey}}, (b,), :fresh, "allocates a set of the elements")
    t(push!, Tuple{Set{K},K} where {K<:_BKey}, (m, b), 1, "adds a key")
    t(delete!, Tuple{Set{K},K} where {K<:_BKey}, (m, b), 1, "removes a key")
    t(in, Tuple{_BKey,Set{<:_BKey}}, (b, b), :fresh, "looks up a key")
    t(iterate, Tuple{Set{<:_BKey},Vararg{Int}}, (b,), 1, "finds the next element, with checks")

    # characters
    for f in (isspace, isletter, isdigit, isnumeric, isuppercase, islowercase, ispunct, isprint, iscntrl, isxdigit, isascii,
              uppercase, lowercase, titlecase)
        t(f, Tuple{Char}, (b,), :fresh, "looks up a property of a character")
    end

    # strings are immutable, so nothing can happen to the arguments
    for f in (length, ncodeunits, isempty, first, last, uppercase, lowercase, uppercasefirst, lowercasefirst, titlecase, strip,
              lstrip, rstrip, chomp, reverse, hash, firstindex, lastindex, eachindex, isascii, isvalid, split, keys)
        t(f, Tuple{_BStr}, (b,), :fresh, "reads a string")
    end
    for f in (==, isless, isequal, cmp, <, >, <=, >=, startswith, endswith, occursin, contains, split, findfirst, findlast, count)
        t(f, Tuple{Union{Char,_BStr},Union{Char,_BStr}}, (b,), :fresh, "reads two strings")
    end
    t(in, Tuple{Char,_BStr}, (b,), :fresh, "searches in a string")
    t(iterate, Tuple{_BSplit,Vararg{Tuple{Int,Int,Int}}}, (b,), :fresh, "searches in a string, from where it stopped")
    t(findnext, Tuple{Union{Char,_BStr},_BStr,Int}, (b,), :fresh, "searches in a string")
    for f in (codeunit, isvalid, nextind, prevind, thisind, first, last, repeat, ^, lpad, rpad)
        t(f, Tuple{_BStr,Int}, (b,), :fresh, "reads a string, with checks")
    end
    t(lpad, Tuple{Union{_BStr,_BInt},Int,Union{Char,_BStr}}, (b,), :fresh, "allocates a string")
    t(rpad, Tuple{Union{_BStr,_BInt},Int,Union{Char,_BStr}}, (b,), :fresh, "allocates a string")
    t(lpad, Tuple{_BInt,Int}, (b,), :fresh, "allocates a string")
    t(rpad, Tuple{_BInt,Int}, (b,), :fresh, "allocates a string")
    t(getindex, Tuple{_BStr,Union{Int,UnitRange{Int}}}, (b,), :fresh, "reads a string, with checks")
    t(iterate, Tuple{_BStr,Vararg{Int}}, (b,), :fresh, "reads a character, with checks")
    t(SubString, Tuple{Type{SubString},_BStr,Vararg{Int}}, (b,), :fresh, "refers to a string, with checks")
    t(String, Tuple{Type{String},Union{_BStr,Symbol}}, (b,), :fresh, "allocates a string")
    t(Symbol, Tuple{Type{Symbol},Vararg{Union{_BStr,Symbol,_BInt}}}, (b,), :fresh, "makes a symbol")
    t(*, Tuple{Union{Char,_BStr},Vararg{Union{Char,_BStr}}}, (b,), :fresh, "allocates a string")
    t(string, Tuple{Vararg{_BPrint}}, (b,), :fresh, "prints values of Base to a string")
    t(repr, Tuple{_BPrint}, (b,), :fresh, "prints a value of Base to a string")
    t(replace, Tuple{_BStr,Vararg{Pair{<:Union{Char,_BStr},<:Union{Char,_BStr}}}}, (b,), :fresh, "allocates a string")
    t(join, Tuple{Vector{<:_BPrint},Vararg{Union{Char,_BStr}}}, (b,), :fresh, "prints values of Base to a string")
    t(parse, Tuple{Type{<:_BNum},_BStr}, (b,), :fresh, "reads a string, throws if it is not a number")
    t(tryparse, Tuple{Type{<:_BNum},_BStr}, (b,), :fresh, "reads a string")
    for f in (print, println)
        t(f, Tuple{Vararg{_BPrint}}, (b,), :fresh, "prints values of Base to `stdout`, which is assumed to be a stream of Julia itself that has a lock")
    end

    # A vector that shares the buffer could change the string later, so all of them are taken
    t(String, Tuple{Type{String},Vector{UInt8}}, (:move,), :fresh, "takes the buffer of the vector, or copies it")
    t(IOBuffer, Tuple{Type{IOBuffer}}, (b,), :fresh, "allocates a buffer")
    t(take!, Tuple{IOBuffer}, (m,), :fresh, "takes the contents, and leaves nothing of them in the buffer; it was not made from an array")
    t(takestring!, Tuple{IOBuffer}, (m,), :fresh, "takes the contents, and leaves nothing of them in the buffer; it was not made from an array")
    for f in (print, println)
        t(f, Tuple{IOBuffer,Vararg{_BPrint}}, (m, b), :fresh, "prints values of Base to a buffer")
    end

    # errors: these allocate an exception and throw it
    t(throw_boundserror, Tuple{_BArr,Any}, (b,), :fresh, "throws")
    t(error, Tuple{Vararg{_BPrint}}, (b,), :fresh, "makes a message of values from Base and throws")
    t(LazyString, Tuple{Type{LazyString},Vararg{_BPrint}}, (b,), :fresh, "allocates")

    # tasks and synchronization
    for f in (Threads.atomic_add!, Threads.atomic_sub!, Threads.atomic_and!, Threads.atomic_or!, Threads.atomic_xor!,
              Threads.atomic_max!, Threads.atomic_min!, Threads.atomic_xchg!)
        t(f, Tuple{Threads.Atomic{E},E} where E<:_BNum, (b, b), :fresh, "atomic")
    end
    t(Threads.atomic_cas!, Tuple{Threads.Atomic{E},E,E} where E<:_BNum, (b, b, b), :fresh, "atomic")
    t(getindex, Tuple{Threads.Atomic{<:_BNum}}, (b,), :fresh, "atomic")
    t(setindex!, Tuple{Threads.Atomic{E},E} where E<:_BNum, (b, b), 1, "atomic")
    t(Threads.Atomic, Tuple{Type{Threads.Atomic{E}},E} where E<:_BNum, (b,), :fresh, "allocates")
    t(Threads.Atomic, Tuple{Type{Threads.Atomic{E}}} where E<:_BNum, (b,), :fresh, "allocates")
    t(Channel, Tuple{Type{<:Channel},Vararg{Int}}, (b,), :fresh, "allocates an empty channel")
    t(ReentrantLock, Tuple{Type{ReentrantLock}}, (b,), :fresh, "allocates a lock")
    t(Threads.Event, Tuple{Type{Threads.Event},Vararg{Bool}}, (b,), :fresh, "allocates an event")
    for f in (close, isopen, isready, isempty)
        t(f, Tuple{Channel}, (b,), :fresh, "synchronized")
    end
    for f in (lock, unlock, islocked, trylock)
        t(f, Tuple{ReentrantLock}, (b,), :fresh, "synchronized; the lock protects nothing that the checker knows of")
    end
    for f in (wait, notify, reset)
        t(f, Tuple{Threads.Event}, (b,), :fresh, "synchronized")
    end
    t(schedule, Tuple{Task}, (m,), 1, "starts a task that the same method created, once")
    t(Threads._spawn_set_thrpool, Tuple{Task,Symbol}, (m, b), :fresh, "sets the thread pool of a task")
    t(istaskdone, Tuple{Task}, (b,), :fresh, "reads the state atomically")
    t(istaskfailed, Tuple{Task}, (b,), :fresh, "reads the state atomically")
    t(istaskstarted, Tuple{Task}, (b,), :fresh, "reads the state atomically")
    for f in (Threads.nthreads, Threads.threadid, yield, time, time_ns, GC.gc)
        t(f, Tuple{}, (), :fresh, "has no arguments, and returns no reference")
    end
    t(GC.gc, Tuple{Bool}, (b,), :fresh, "has no arguments, and returns no reference")
    t(sleep, Tuple{_BNum}, (b,), :fresh, "waits")

    # markers
    t(move, Tuple{Any}, (:move,), 1, "returns its argument")
    t(borrow, Tuple{Any}, (b,), 1, "returns its argument")
    t(borrow_mut, Tuple{Any}, (m,), 1, "returns its argument")

    t(_model_add, Tuple{Any,Any}, (b, 1), :fresh, "stores something in a new array")

    # functions that take functions
    X = _BIter
    G = Generator{<:X}
    t(with_lock, Tuple{Any,Locked}, (), :fresh, "", model = _model_with_lock)
    t(iterate, Tuple{Channel,Vararg{Nothing}}, (), :fresh, "", model = _model_next)
    t(map, Tuple{Any,X}, (), :fresh, "", model = _model_map)
    t(ntuple, Tuple{Any,Int}, (), :fresh, "", model = _model_ntuple)
    t(foreach, Tuple{Any,X}, (), :fresh, "", model = _model_foreach)
    t(collect, Tuple{G}, (), :fresh, "", model = _model_collect)
    t(collect, Tuple{X}, (), :fresh, "", model = _model_collect)
    for f in (sum, prod, maximum, minimum)
        t(f, Tuple{Any,X}, (), :fresh, "", model = _model_sum)
        t(f, Tuple{G}, (), :fresh, "", model = _model_sum)
    end
    t(mapreduce, Tuple{Any,Union{typeof(+),typeof(*),typeof(min),typeof(max)},X}, (), :fresh, "", model = _model_mapreduce)
    for f in (any, all)
        t(f, Tuple{Any,X}, (), :fresh, "", model = _model_anyall)
        t(f, Tuple{G}, (), :fresh, "", model = _model_anyall)
    end
    t(count, Tuple{Any,X}, (), :fresh, "", model = _model_test)
    t(count, Tuple{G}, (), :fresh, "", model = _model_test)
    t(findfirst, Tuple{Any,_BArr}, (), :fresh, "", model = _model_test)
    t(filter, Tuple{Any,Vector}, (), :fresh, "", model = _model_filter)
    for K in (NamedTuple{(:by,)}, NamedTuple{(:by, :rev),<:Tuple{Any,Bool}}, NamedTuple{(:rev, :by),<:Tuple{Bool,Any}})
        t(Core.kwcall, Tuple{K,typeof(sort!),Vector}, (), :fresh, "", model = _model_sort!)
        t(Core.kwcall, Tuple{K,typeof(sort),Vector}, (), :fresh, "", model = _model_sorted)
    end

    # Functions that return something on whose fields functions of Base rely, a range for example, and that are known to make only proper
    # values, for any arguments of these types that are proper. With `counted`, a length is computed of each range in the arguments,
    # and the result is only proper if that does not wrap around.
    function p(f, @nospecialize(sig); counted::Bool=false)
        q = unwrap_unionall(sig)::DataType
        push!(Compiler.BCK_MAKERS, Pair{Any,Bool}(rewrap_unionall(Tuple{f isa Type ? Type{<:f} : typeof(f),q.parameters...}, sig), counted))
        nothing
    end
    # The constructors compute the last element of a range, or replace a negative length by 0. What others compute goes through them.
    R = _BRange
    for S in (Tuple{_BNum,_BNum}, Tuple{_BNum,_BNum,_BNum}, Tuple{Char,Char}, Tuple{Char,Int,Char})
        p(:, S)
    end
    p(UnitRange, Tuple{Int,Int}); p(UnitRange, Tuple{R})
    p(StepRange, Tuple{Int,Int,Int}); p(StepRange, Tuple{R})
    p(OneTo, Tuple{_BInt}); p(oneto, Tuple{_BInt})
    p(range, Tuple{_BNum,_BNum})
    for K in (:length, :stop, :step)
        p(Core.kwcall, Tuple{NamedTuple{(K,),<:Tuple{_BNum}},typeof(range),_BNum})
        K === :stop || p(Core.kwcall, Tuple{NamedTuple{(K,),<:Tuple{_BNum}},typeof(range),_BNum,_BNum})
    end
    p(reverse, Tuple{R}); p(Iterators.reverse, Tuple{R})
    p(intersect, Tuple{R,R})
    p(getindex, Tuple{R,R}) # checks that the second is in the bounds of the first
    # arguments that are taken as sizes or as they are
    p(LinearIndices, Tuple{Tuple{Vararg{Union{Int,OneTo{Int}}}}})
    p(CartesianIndices, Tuple{Tuple{Vararg{Union{Int,OneTo{Int},UnitRange{Int}}}}})
    for f in (axes, eachindex, keys)
        p(f, Tuple{Tuple})
    end
    p(eachindex, Tuple{CartesianIndices{N,<:Tuple{Vararg{OneTo{Int}}}} where N}) # it takes their axes
    for f in (axes, eachindex, keys, pairs, LinearIndices, CartesianIndices)
        p(f, Tuple{R}; counted=true)
    end
    p(axes, Tuple{R,Int}; counted=true)
    # these only wrap their arguments, or return a part of them
    for f in (enumerate, zip, Iterators.product, Iterators.take, Iterators.drop, Iterators.filter, Iterators.takewhile,
              Iterators.dropwhile, Iterators.map, Iterators.flatten, Iterators.repeated, Iterators.cycle, Pair, RefValue)
        p(f, Tuple{Vararg{Any}})
    end
    for f in (first, last, identity, iterate, indexed_iterate)
        p(f, Tuple{Tuple,Vararg{Int}})
    end
    p(getindex, Tuple{Tuple,Int}); p(getindex, Tuple{NamedTuple,Union{Int,Symbol}})
    p(indexed_iterate, Tuple{Pair,Vararg{Int}})
    p(NamedTuple, Tuple{Tuple})
    p(identity, Tuple{Any})
    p(convert, Tuple{Type{T},T} where T)
    p(eachsplit, Tuple{_BStr}); p(eachsplit, Tuple{_BStr,Union{Char,_BStr}})
    p(codeunits, Tuple{_BStr})
    # Types of Base that have no invariant of their own
    for T in (Rational, Fix, ComposedFunction, Returns)
        push!(Compiler.BCK_FREE_TYPES, unwrap_unionall(T).name)
    end

    append!(Compiler.BCK_TASK_SETUP, Any[Threads._spawn_set_thrpool, istaskstarted, istaskdone, istaskfailed])
    Compiler.BCK_GUARD[] = _borrowck_guard
    S = Compiler.BCK_SPECIAL
    for (f, s) in Any[getproperty => :getproperty, setproperty! => :setproperty, rethrow => :rethrow,
                      _borrowck_unchecked => :unchecked, _borrowck_guard => :guard, pointer => :pointer, unsafe_convert => :pointer,
                      pointer_from_objref => :pointer, checked_pointer => :pointer, unsafe_load => :unsafe_load,
                      unsafe_store! => :unsafe_store, finalizer => :finalizer, Task => :Task, fetch => :fetch, wait => :fetch,
                      put! => :send, take! => :recv, _locked_put => :send, _locked_take => :recv, Locked => :newlocked,
                      drop! => :drop, _model_number => :number, _model_key => :key,
                      convert => :cast, reinterpret => :cast, Broadcast.broadcasted => :broadcasted,
                      Broadcast.materialize => :materialize, Broadcast.materialize! => :materialize!]
        S[f] = s
    end
    for T in (Channel, ReentrantLock, Threads.Event, Locked)
        push!(Compiler.BCK_SYNC, unwrap_unionall(T).name)
    end
    push!(Compiler.BCK_FINALIZED, unwrap_unionall(Owned).name)
    for T in (Array, GenericMemory, GenericMemoryRef, SubArray, ReshapedArray, ReinterpretArray, BitArray, Dict, IdDict, SubString, Owned,
              GenericIOBuffer, Locked, LazyString)
        push!(Compiler.BCK_GUARDED, unwrap_unionall(T).name)
    end
    append!(Compiler.BCK_FIELDS, Tuple{Any,Symbol}[(unwrap_unionall(RefValue).name, :x), (Core.Box.name, :contents), (Task.name, :sticky),
                                                   (unwrap_unionall(Threads.Atomic).name, :value)])
    for T in (Complex, Pair, CartesianIndex, Some)
        push!(Compiler.BCK_PLAIN_TYPES, unwrap_unionall(T).name)
    end
    append!(Compiler.BCK_SHRINK, Any[pop!, popfirst!, resize!, empty!, deleteat!])
    append!(Compiler.BCK_WAITING, Any[Task, WaitEntry1, WaitEntry2, WaitEntryN])
    nothing
end

#################
# check_program #
#################

"""
    ProgramReport

The result of [`check_program`](@ref).

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).

- `status`: `:no_violations` if no violations were found and the verified checker accepted the certificate, `:not_verified` if
  no violations were found, but only by the compiler's own checker, or `:rejected` if there are violations, or code that cannot
  be checked. None of these is a guarantee.
- `violations`: a vector of [`BorrowCheckError`](@ref).
- `lints`: likewise, for what has nothing to do with memory safety.
- `trusted`: the functions whose signatures were taken for granted, as tuples of name, argument types and reason.
- `hints`: where objects are cleared before the next collection, as named tuples `(; func, variable, line, finalizer)`.
- `certificate`: the text that the verified checker reads.
"""
struct ProgramReport
    entry::String
    status::Symbol
    violations::Vector{BorrowCheckError}
    lints::Vector{BorrowCheckError}
    trusted::Vector{Tuple{String,Any,String}}
    hints::Vector{@NamedTuple{func::String, variable::String, line::Int, finalizer::Bool}}
    methods::Int
    certificate::String
    verifier::String
end

function show(io::IO, r::ProgramReport)
    print(io, "ProgramReport(", r.entry, ", ", repr(r.status), ")")
end

function show(io::IO, ::MIME"text/plain", r::ProgramReport)
    print(io, r.entry, ": ")
    if r.status === :no_violations
        printstyled(io, "no violations found"; color=:green, bold=true)
        print(io, " (the verified checker accepted the certificate)")
    elseif r.status === :not_verified
        printstyled(io, "not verified"; color=:yellow, bold=true)
        print(io, ": no violations found by the unverified checker")
        isempty(r.verifier) || print(io, "\n  the verified checker says: ", r.verifier)
    elseif all(v -> v.rule === :unsupported, r.violations)
        printstyled(io, "cannot be checked"; color=:red, bold=true)
        print(io, ", ", length(r.violations), length(r.violations) == 1 ? " reason" : " reasons")
    else
        printstyled(io, "violations found"; color=:red, bold=true)
        print(io, ": ", length(r.violations))
    end
    if r.status !== :rejected
        print(io, "\n  The borrow checker is experimental. This is not a guarantee that the program is memory safe.")
    end
    for v in r.violations
        print(io, "\n\n  ")
        print(io, "error[", v.rule, "]: ", v.msg, "\n    --> ", v.file, ":", v.line, " in `", v.func, "`")
        src = _borrowck_source_line(v.file, v.line)
        src === nothing || print(io, "\n    ", lpad(string(v.line), 4), " | ", src)
    end
    for v in r.lints
        print(io, "\n\n  warning[", v.rule, "]: ", v.msg, "\n    --> ", v.file, ":", v.line, " in `", v.func, "`")
    end
    print(io, "\n\n  ", r.methods, " methods were checked.")
    if !isempty(r.hints)
        print(io, "\n  cleared early:")
        for h in r.hints
            print(io, "\n    ", h.variable, " in `", h.func, "`, line ", h.line, h.finalizer ? " (finalizer)" : " (buffer)")
        end
    end
    if r.status !== :rejected
        print(io, "\n  This relies on the compiler, the collector and the runtime, on the translation to the certificate, on the",
                  "\n  caller of the entry point, and on these signatures:")
        for (name, sig, reason) in r.trusted
            print(io, "\n    ", name, _borrowck_sig(sig), ": ", reason)
        end
    end
    nothing
end
_borrowck_sig(@nospecialize sig) = (p = (unwrap_unionall(sig)::DataType).parameters; string("(", join(p[2:end], ", "), ")"))

"""
    check_program(f, types=(); verifier, world) -> ProgramReport

Look for violations of the rules of the borrow checker in the program that starts with a call of `f` with arguments of the
given `types`. That none are found is not a guarantee that the program is memory safe.
Nothing is executed. All code that can be reached from there is checked: methods that were defined with [`@borrowck`](@ref) or
[`@own`](@ref), and closures and methods of Base that they use.

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

`verifier` is the path of the verified checker, which is built in `proof/borrowck`. The default is the environment variable
`JULIA_BORROWCK_VERIFY`. The `status` of the result is only `:no_violations` if it accepts the certificate
of the program.

# Examples
```jldoctest
julia> @borrowck function total(n::Int)
           v = Int[]
           for i in 1:n
               push!(v, i)
           end
           return sum(v)
       end;

julia> check_program(total, (Int,); verifier="").status
:not_verified

julia> @borrowck function twice()
           v = [1, 2]
           t = Threads.@spawn sum(v)
           return sum(v) + fetch(t)
       end;

julia> check_program(twice).violations[1].rule
:use_after_move
```
"""
function check_program(@nospecialize(f), @nospecialize(types = Tuple{}); verifier::AbstractString = get(ENV, "JULIA_BORROWCK_VERIFY", ""),
                       world::UInt = get_world_counter())
    tt = signature_type(f, types)
    match, _ = Compiler._findsup(tt, nothing, world)
    match === nothing && throw(ArgumentError("check_program: no unique method matches $tt"))
    mi = specialize_method(match)
    prog, entry = invoke_in_world(Compiler.bck_world(), Compiler.borrowck_program, mi, world)::Tuple{Compiler.BckProgram,Compiler.BckFn}
    violations = BorrowCheckError[]
    lints = BorrowCheckError[]
    hints = @NamedTuple{func::String, variable::String, line::Int, finalizer::Bool}[]
    n = 0
    for fn in prog.fns
        fn.status === :trusted || (n += 1)
        for v in fn.violations
            e = _borrowck_locate(fn, v)
            # One message is enough for a call of a function from Base that cannot be checked
            if fn.status === :library || fn.status === :model
                any(o -> o.rule === e.rule && o.line == e.line && o.func == e.func && o.file == e.file, violations) && continue
            end
            e in violations || push!(violations, e)
        end
        for v in fn.lints
            push!(lints, _borrowck_locate(fn, v))
        end
        for h in fn.hints
            name = strip(Compiler.bck_varname(prog, fn, h.var), '`')
            push!(hints, (; func = string(fn.mi.def.name), variable = String(name), line = Compiler.bck_line(fn, h.after), finalizer = h.fin))
        end
    end
    certificate = sprint(Compiler.bck_write, prog, entry)
    status = :rejected
    says = ""
    if isempty(violations)
        status = :not_verified
        if !isempty(verifier)
            accepted, says = _borrowck_verify(String(verifier), certificate)
            accepted && (status = :no_violations)
        end
    end
    trusted = unique(Tuple{String,Any,String}[(string(f), sig, reason isa String ? reason : string("does what `Base.", reason, "` does"))
                                              for (f, sig, reason) in prog.trusted])
    keys_ = [(t[1], string(t[2])::String) for t in trusted]
    trusted = trusted[sortperm(keys_)]
    name = string(match.method.name, _borrowck_sig(tt))
    return ProgramReport(name, status, violations, lints, trusted, hints, n, certificate, says)
end

function _borrowck_verify(verifier::String, certificate::String)
    isfile(verifier) || return false, "$verifier does not exist"
    return mktemp() do path, io
        write(io, certificate)
        close(io)
        out = IOBuffer()
        p = run(pipeline(ignorestatus(`$verifier $path`); stdout=out, stderr=out))
        answer = String(strip(String(take!(out))))
        # not only the exit code, so that another program is not taken for the checker
        return success(p) && startswith(answer, string(path, ": PROVEN: ")), answer
    end
end

# Report a violation where the user can do something about it: the call of code from Base, not that code
function _borrowck_locate(fn, v)
    msg = Compiler.bck_message(fn, v)
    idx = v.idx
    inner = fn
    while (fn.status === :library || fn.status === :model) && fn.caller !== nothing
        idx = fn.calleridx
        fn = fn.caller
    end
    if inner !== fn
        m = inner.mi.def
        name = m.name
        if inner.status === :model
            # the name of what was called instead
            stmt = fn.ir.stmts[idx][:stmt]
            if isexpr(stmt, :call)
                f = stmt.args[1]
                f isa GlobalRef && f.name === :kwcall && length(stmt.args) >= 3 && (f = stmt.args[3])
                f isa GlobalRef && (name = f.name)
            end
        end
        msg = string("`", name, "` cannot be used like this, or is not supported: ", msg,
                     inner.status === :model ? "" : string(" (at ", m.file, ":", Compiler.bck_line(inner, v.idx), ")"))
    end
    return _borrowck_error(v.rule, msg, fn.mi, Compiler.bck_line(fn, idx))
end

"""
    write_certificate(path, report::ProgramReport)

Write the certificate of a program to a file, for the verified checker in `proof/borrowck`.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
write_certificate(path::AbstractString, r::ProgramReport) = write(path, r.certificate)

"""
    @check_program f(args...)

Check the program that starts with this call with [`check_program`](@ref), and run it only if no violations are found.
Otherwise throw the first [`BorrowCheckError`](@ref).

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

# Examples
```jldoctest
julia> @borrowck greet(name::String) = println("Hello, ", name);

julia> @check_program greet("Julia")
Hello, Julia
```
"""
macro check_program(ex)
    isexpr(ex, :call) || throw(ArgumentError("@check_program: expected a call"))
    any(a -> isexpr(a, (:parameters, :kw, :...)), ex.args) && throw(ArgumentError("@check_program: keyword arguments and `...` are not supported"))
    return quote
        local f = $(esc(ex.args[1]))
        local args = ($(map(esc, ex.args[2:end])...),)
        _check_entry(f, args)
        f(args...)
    end
end

function _check_entry(@nospecialize(f), @nospecialize(args::Tuple))
    r = check_program(f, Tuple{Any[Core.Typeof(a) for a in args]...})
    isempty(r.violations) || throw(r.violations[1])
    return r
end

_borrowck_table!()

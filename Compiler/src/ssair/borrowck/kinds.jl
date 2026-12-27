# Kinds of types, and literals

using Base: allocatedinline, datatype_fielddesc_type, issingletontype
using ..Compiler: datatype_min_ninitialized

# Is this a type of Julia itself? All others are types of the user, also those of the standard libraries
is_julia_type(t::DataType) = is_julia_module(t.name.module)

# A type without fields whose objects have a content that only C code knows. (`SimpleVector` and others in `Core`, or made by a C library)
is_opaque(t::DataType) = fieldcount(t) == 0 && ismutabletype(t) && (is_julia_type(t) || datatype_fielddesc_type(t) == 3)

# What a value of type `t` can refer to: K_PLAIN, K_SHARED or K_TRACKED. `t` may be an element of the inference lattice
function kind(@nospecialize(t), depth::Int=0)
    t isa Type || (t = widenconst(t))
    t === Union{} && return K_PLAIN
    t isa Union && return max(kind(t.a, depth), kind(t.b, depth))
    t <: Type && return K_SHARED
    (t isa DataType && isconcretetype(t) && depth <= 8) || return K_TRACKED
    (t === String || t === Symbol || t === Module) && return K_SHARED
    isprimitivetype(t) && return t <: Ptr ? K_TRACKED : K_PLAIN
    t <: Union{Builtin,IntrinsicFunction} && return K_SHARED
    ismutabletype(t) && moduleroot(t.name.module) === Core && return K_TRACKED
    is_opaque(t) && return K_TRACKED
    n = fieldcount(t)
    n == 0 && return K_SHARED
    k = ismutabletype(t) ? K_SHARED : K_PLAIN
    for i = 1:n
        ismutabletype(t) && !isconst(t, i) && return K_TRACKED
        isfieldatomic(t, i) && return K_TRACKED
        i > 1 && fieldtype(t, i) === fieldtype(t, i - 1) && continue
        k = max(k, kind(fieldtype(t, i), depth + 1))
        k === K_TRACKED && return k
    end
    return k
end

# Is there a pointer in a field of an object of this type, or in an immutable object that is stored there?
function has_pointer(t::DataType, depth::Int=0)
    depth <= 8 || return true
    for i = 1:fieldcount(t)
        i > 1 && fieldtype(t, i) === fieldtype(t, i - 1) && continue
        is_pointer(fieldtype(t, i), depth) && return true
    end
    return false
end
function is_pointer(@nospecialize(t), depth::Int)
    t isa Union && return is_pointer(t.a, depth) || is_pointer(t.b, depth)
    t === Union{} && return false
    t <: Ptr && return true
    return t isa DataType && isconcretetype(t) && !ismutabletype(t) && has_pointer(t, depth + 1)
end

# Can a value of this type hold a pointer, going by the type? A pointer keeps nothing alive, and there are no rules yet that say how long it is valid. So checked code has none, also not in another
# object. An abstract type says nothing about it, but to use the pointer it needs a value of its type. The fields of arrays and others in Julia are pointers too, so there the parameters count
function holds_pointer(@nospecialize(t), seen::Vector{Any}=Any[])
    t = unwrap_unionall(t isa TypeVar ? t.ub : widenconst(t))
    t isa Union && return holds_pointer(t.a, seen) || holds_pointer(t.b, seen)
    # (a type as a value is no `DataType`. An abstract type has no fields)
    t isa DataType || return false
    t.name === Ptr.body.name && return true
    contains(seen, t) && return false
    length(seen) < 200 || return true
    push!(seen, t)
    base = is_julia_type(t)
    base && (t.name.name === :Cstring || t.name.name === :Cwstring || t.name.name === :LLVMPtr) && return true
    types = base ? t.parameters : Base.datatype_fieldtypes(t)
    for u in types
        u = Base.unwrapva(u)
        (u isa Type || u isa TypeVar) && holds_pointer(u, seen) && return true
    end
    return false
end

# Are all bit patterns of a new element of this type proper values?
function any_bits(@nospecialize(t), depth::Int=0)
    t isa Type && t !== Union{} || return false     # `Array{1,1}` is a type too, and `1` is none
    allocatedinline(t) || return true       # a reference. It is null at first, and reading it throws an error
    t isa Union && return any_bits(t.a, depth) && any_bits(t.b, depth)
    (t isa DataType && isconcretetype(t) && depth <= 8) || return false
    t <: Union{PlainInt,PlainFloat,Char} && return true
    isprimitivetype(t) && return false
    t <: Union{Tuple,NamedTuple,Pair,Complex} || !is_julia_type(t) || return false
    for i = 1:fieldcount(t)
        i > 1 && fieldtype(t, i) === fieldtype(t, i - 1) && continue
        any_bits(fieldtype(t, i), depth + 1) || return false
    end
    return true
end

# Is this value allowed as a literal or constant? If its kind is K_TRACKED, each use of it is a violation :shared_state
function literal_ok(@nospecialize(x))
    x isa Union{PlainInt,PlainFloat,Bool,Char,String,Symbol,Type,IntrinsicFunction} && return true
    t = typeof(x)
    issingletontype(t) && return true       # the only object of its type
    fieldcount(t) == 0 && return false
    x isa UnitRange{Int} && return x === UnitRange{Int}(x.start, x.stop)
    x isa Base.OneTo{Int} && return x === Base.OneTo{Int}(x.stop)
    x isa StepRange{Int,Int} && return x.step != 0 && x === StepRange{Int,Int}(x.start, x.step, x.stop)
    t <: Union{Tuple,NamedTuple,Pair} || !is_julia_type(t) && !ismutabletype(t) || return false
    fields = Any[]
    for i = 1:fieldcount(t)
        Core.isdefined(x, i) && literal_ok(Core.getfield(x, i)) || return false
        push!(fields, Core.getfield(x, i))
    end
    # A `Bool` is stored as a byte, which can be 2. It is lost in `getfield`, so an object that is made of the fields is another one
    return x === ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), t, fields, length(fields))
end

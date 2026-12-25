# Kinds of types, and literals. (Package P2 replaces this file. `kind` works already, as others need it.)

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
    n = fieldcount(t)
    n == 0 && return K_SHARED
    k = ismutabletype(t) ? K_SHARED : K_PLAIN
    for i = 1:n
        ismutabletype(t) && !isconst(t, i) && return K_TRACKED
        isfieldatomic(t, i) && return K_TRACKED
        k = max(k, kind(fieldtype(t, i), depth + 1))
    end
    return k
end

# Are all bit patterns of a new element of this type proper values?
any_bits(@nospecialize(t)) = false

# Is this value allowed as a literal or constant? If its kind is K_TRACKED, each use of it is a violation :shared_state
literal_ok(@nospecialize(x)) = false

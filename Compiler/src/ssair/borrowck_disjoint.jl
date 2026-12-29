# This file is a part of Julia. License is MIT: https://julialang.org/license

# Which values can be in two types at once? Both borrow checkers use this file, each in its own module, to test what `typeintersect` says

#################
# Intersections #
#################

# `typeintersect(a, b)` can be too small: it takes two type variables for one if they stand in a `Union`. So its results are not believed. Is each value of `a` that is in `b` also in `r`?
# This only relies on subtyping, and says no if it does not know
function meets(@nospecialize(a), @nospecialize(b), @nospecialize(r))
    (a <: r || b <: r) && return true
    for t in pieces(a), u in pieces(b)
        t <: r || u <: r || disjoint(t, u) || tuples_meet(t, u, r) || return false
    end
    return true
end

function pieces(@nospecialize(t))
    u = unwrap_unionall(t)
    return u isa Union ? Any[Base.rewrap_unionall(x, t) for x in uniontypes(u)] : Any[t]
end

# The elements of two tuple types for the values that can be in both, each with its own type variables. `nothing` if they are no tuples, or if the number of elements is not known
function elements(@nospecialize(a), @nospecialize(b))
    n = max(fixed_length(a), fixed_length(b))
    n >= 0 || return nothing
    return elements(a, n), elements(b, n)
end
function fixed_length(@nospecialize(t))     # -1 if there is none, -2 if it is no tuple
    u = unwrap_unionall(t)
    u isa DataType && u.name === Tuple.name || return typemin(Int)
    return Base.isvatuple(u) ? -1 : length(u.parameters)
end
# `nothing` if there cannot be `n` elements
function elements(@nospecialize(t), n::Int)
    u = unwrap_unionall(t)::DataType
    ps, out = u.parameters, Any[]
    m = length(ps)
    va = Base.isvatuple(u)
    (va ? n >= m - 1 : n == m) || return nothing
    for i = 1:n
        p = va && i >= m ? (Base.isdefined(ps[m], :T) ? ps[m].T : Any) : ps[i]
        push!(out, Base.rewrap_unionall(p, t))
    end
    return out
end

function tuples_meet(@nospecialize(a), @nospecialize(b), @nospecialize(r))
    min(fixed_length(a), fixed_length(b)) >= -1 || return false
    both = elements(a, b)
    both === nothing && return false
    xs, ys = both
    (xs === nothing || ys === nothing) && return true
    a1, b1 = with_types(a, ys), with_types(b, xs)
    (a1 === a && b1 === b) || return meets(a1, b1, r)
    zs = Any[]
    for i = 1:length(xs)
        z = Union{}
        for t in pieces(xs[i]), u in pieces(ys[i])
            disjoint(t, u) || (z = Union{z, u <: t ? u : t})
        end
        z === Union{} && return true
        push!(zs, z)
    end
    return Tuple{zs...} <: r
end

# If the element of a tuple is the type `X`, and it is declared as `Type{T}`, then `T` is `X`. `others` are the elements of the other tuple type
function with_types(@nospecialize(t), others::Vector{Any})
    t isa UnionAll || return t
    ps = (unwrap_unionall(t)::DataType).parameters
    for i = 1:min(length(ps), length(others))
        only_type(others[i]) && Base.isTypeEq(ps[i]) && type_parameter(ps[i]) === t.var || continue
        X = type_parameter(others[i])
        Base.has_free_typevars(t.var.ub) || Base.has_free_typevars(t.var.lb) || !(t.var.lb <: X <: t.var.ub) || return t{X}
    end
    return t
end
# A type `Core.TypeEgal{X}`, of which `X` is the only value
only_type(@nospecialize(t)) = Base.isTypeEgal(t) && !Base.has_free_typevars(t)
same_types(@nospecialize(t)) = Base.isTypeEq(t) && !Base.has_free_typevars(t)

# Is there surely no value that is in both types?
function disjoint(@nospecialize(a), @nospecialize(b))
    (a === Union{} || b === Union{}) && return true
    if min(fixed_length(a), fixed_length(b)) >= -1
        both = elements(a, b)
        both === nothing && return false
        xs, ys = both
        (xs === nothing || ys === nothing) && return true
        for i = 1:length(xs)
            none = true
            for t in pieces(xs[i]), u in pieces(ys[i])
                none &= disjoint(t, u)
            end
            none && return true
        end
        return false
    end
    only_type(a) && return !(type_parameter(a) isa b)
    only_type(b) && return !(type_parameter(b) isa a)
    # The values of `Type{X}` are all types that are equal to `X`. (They can be of different kinds: `Tuple{Union{Int,Char}}` is equal to a `Union`)
    same_types(a) && Base.isTypeEq(unwrap_unionall(b)) && !(type_parameter(a) isa b) && return true
    same_types(b) && Base.isTypeEq(unwrap_unionall(a)) && !(type_parameter(b) isa a) && return true
    is_no_type(b) && a <: Type && return true
    is_no_type(a) && b <: Type && return true
    one_type(a) && return !(a <: b)
    one_type(b) && return !(b <: a)
    x, y = unwrap_unionall(a), unwrap_unionall(b)
    x isa DataType && y isa DataType || return false
    # each value has one type with this name, with the same parameters, if it is not a tuple or itself a type
    x.name === y.name && return a isa DataType && b isa DataType && !(a <: Type) && !(b <: Type) && a != b
    return !has_supertype(x, y.name) && !has_supertype(y, x.name)
end
# Is a type (`Int`, `Vector`, ...) surely no value of this one? All types are values of `Any`, of `Type`, and of one of the kinds of types
function is_no_type(@nospecialize(t))
    u = unwrap_unionall(t)
    return u isa DataType && u !== Any && !(t <: Type) && !Base.iskindtype(u)
end
# Do all values of this type have the type itself as their type, and is a subtype of another one the only way to be in it?
one_type(@nospecialize(t)) = isconcretetype(t) && !(t <: Tuple) && !(t <: Type)
function has_supertype(t::DataType, name::Core.TypeName)
    name === Any.name && return true
    while t !== Any
        t.name === name && return true
        t = supertype(t)
        t isa DataType || return true
    end
    return false
end

# Has this type more parts than any program needs? With `f(x) = f((x, x))` they become twice as many with each call, and everything that looks at such a type has to stop somewhere
function is_large_type(@nospecialize(t), limit::Int=2000)
    todo, n = Any[t], 0
    while !isempty(todo)
        x = pop!(todo)
        (n += 1) <= limit || return true
        if x isa DataType
            append!(todo, x.parameters)
        elseif x isa Union
            push!(todo, x.a, x.b)
        elseif x isa UnionAll
            push!(todo, x.body)
        elseif x isa Core.TypeofVararg
            isdefined(x, :T) && push!(todo, x.T)
        end
    end
    return false
end

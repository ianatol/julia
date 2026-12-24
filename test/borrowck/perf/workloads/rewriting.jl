const ABOUT = "symbolic derivatives of expressions, with simplification: small objects of several types, dynamic dispatch"
const EXPECT = "none: small objects get no hint"
const SIZES = [:medium => ((3, 2), (9, 1_500))]

abstract type Node end
struct Num <: Node
    value::Float64
end
struct Var <: Node end
struct Add <: Node
    a::Node
    b::Node
end
struct Mul <: Node
    a::Node
    b::Node
end

@borrowck isnum(e::Node, v::Float64) = isa(e, Num) && e.value == v
@own a=:mut b=into(a) ret=a function add(a::Node, b::Node)
    isnum(a, 0.0) && return b
    isnum(b, 0.0) && return a
    isa(a, Num) && isa(b, Num) && return Num(a.value + b.value)
    return Add(a, b)
end
@own a=:mut b=into(a) ret=a function mul(a::Node, b::Node)
    (isnum(a, 0.0) || isnum(b, 0.0)) && return Num(0.0)
    isnum(a, 1.0) && return b
    isnum(b, 1.0) && return a
    isa(a, Num) && isa(b, Num) && return Num(a.value * b.value)
    return Mul(a, b)
end
@own e=:mut ret=e function derivative(e::Node)
    isa(e, Num) && return Num(0.0)
    isa(e, Var) && return Num(1.0)
    isa(e, Add) && return add(derivative(e.a), derivative(e.b))
    if isa(e, Mul)
        return add(mul(derivative(e.a), e.b), mul(e.a, derivative(e.b)))
    end
    error("unknown")
end
@borrowck function value(e::Node, x::Float64)
    isa(e, Num) && return e.value
    isa(e, Var) && return x
    isa(e, Add) && return value(e.a, x) + value(e.b, x)
    isa(e, Mul) && return value(e.a, x) * value(e.b, x)
    error("unknown")
end
# a polynomial in Horner form
@borrowck function polynomial(degree::Int, seed::Int)
    e = Num(1.0)::Node
    for i in 1:degree
        e = Add(Num(1.0 + (i * seed) % 5), Mul(Var(), e))
    end
    return e
end

@borrowck function run(degree::Int, rounds::Int)
    total = 0.0
    for r in 1:rounds
        e = polynomial(degree, r)
        for _ in 1:4
            e = derivative(e)
            total += value(e, 0.5)
        end
    end
    return total
end

released(degree, rounds) = run(degree, rounds) # nothing is large enough

function inplace(degree, rounds) # nothing but the value is needed: coefficients in a vector
    c = zeros(degree + 1)
    total = 0.0
    for r in 1:rounds
        c[degree+1] = 1.0
        for i in 1:degree; c[degree-i+1] = 1.0 + (i * r) % 5; end
        for d in 1:4
            for i in 1:degree+1-d; c[i] = c[i+1] * i; end
            c[degree+2-d] = 0.0
            total += evalpoly(0.5, c)
        end
    end
    return total
end

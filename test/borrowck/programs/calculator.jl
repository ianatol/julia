# entry: main(3)
# bench: main(20000)
# result: 141
# about: A tokenizer, a recursive descent parser that builds a syntax tree, and an evaluator with variables.

struct Token
    kind::Symbol
    text::String
end

@borrowck function tokenize(src::String)
    tokens = Token[]
    i = firstindex(src)
    while i <= lastindex(src)
        c = src[i]
        if isspace(c)
            i = nextind(src, i)
        elseif isdigit(c)
            j = i
            while j <= lastindex(src) && isdigit(src[j])
                j = nextind(src, j)
            end
            push!(tokens, Token(:number, src[i:prevind(src, j)]))
            i = j
        elseif isletter(c)
            j = i
            while j <= lastindex(src) && (isletter(src[j]) || src[j] == '_')
                j = nextind(src, j)
            end
            push!(tokens, Token(:name, src[i:prevind(src, j)]))
            i = j
        elseif c in "+-*/()="
            push!(tokens, Token(:symbol, string(c)))
            i = nextind(src, i)
        else
            throw(ArgumentError(string("unexpected character ", c, " at ", i)))
        end
    end
    push!(tokens, Token(:end, ""))
    return tokens
end

mutable struct Expression
    const op::Symbol
    const value::Int
    const name::String
    left::Union{Nothing,Expression}
    right::Union{Nothing,Expression}
end
@borrowck number(x::Int) = Expression(:number, x, "", nothing, nothing)
@borrowck variable(s::String) = Expression(:variable, 0, s, nothing, nothing)
@own l=into(r) ret=:l binary(op::Symbol, l::Expression, r::Expression) = Expression(op, 0, "", l, r)

mutable struct Parser
    const tokens::Vector{Token}
    pos::Int
end
@borrowck current(p::Parser) = p.tokens[p.pos]
@own p=:mut function advance!(p::Parser)
    t = p.tokens[p.pos]
    p.pos += 1
    return t
end
@own p=:mut function expect!(p::Parser, text::String)
    t = advance!(p)
    t.text == text || throw(ArgumentError(string("expected ", text, ", found ", t.text)))
    return nothing
end

@own p=:mut function parse_factor!(p::Parser)
    t = advance!(p)
    if t.kind === :number
        return number(parse(Int, t.text))
    elseif t.kind === :name
        return variable(t.text)
    elseif t.text == "("
        e = parse_sum!(p)
        expect!(p, ")")
        return e
    elseif t.text == "-"
        return binary(:-, number(0), parse_factor!(p))
    end
    throw(ArgumentError(string("unexpected ", t.text)))
end
@own p=:mut function parse_product!(p::Parser)
    e = parse_factor!(p)
    while current(p).text == "*" || current(p).text == "/"
        op = Symbol(advance!(p).text)
        e = binary(op, e, parse_factor!(p))
    end
    return e
end
@own p=:mut function parse_sum!(p::Parser)
    e = parse_product!(p)
    while current(p).text in ("+", "-")
        op = Symbol(advance!(p).text)
        e = binary(op, e, parse_product!(p))
    end
    return e
end

@borrowck function evaluate(e::Expression, vars::Dict{String,Int})
    e.op === :number && return e.value
    if e.op === :variable
        haskey(vars, e.name) || throw(KeyError(e.name))
        return vars[e.name]
    end
    l = e.left
    r = e.right
    (l === nothing || r === nothing) && error("an operand is missing")
    a = evaluate(l, vars)
    b = evaluate(r, vars)
    e.op === :+ && return a + b
    e.op === :- && return a - b
    e.op === :* && return a * b
    return div(a, b)
end

@own vars=:mut function execute!(vars::Dict{String,Int}, line::String)
    p = Parser(tokenize(line), 1)
    first = current(p)
    if first.kind === :name && p.tokens[2].text == "="
        p.pos = 3
        value = evaluate(parse_sum!(p), vars)
        vars[first.text] = value
        return value
    end
    return evaluate(parse_sum!(p), vars)
end

@borrowck function main(n::Int)
    vars = Dict{String,Int}()
    execute!(vars, "total = 0")
    for i in 1:n
        execute!(vars, string("x = ", i, " * (", i, " + 3) - -2"))
        execute!(vars, "total = (total + x) / 1")
        length(vars) == 2 || error("two variables")
    end
    failed = 0
    for line in ["1 +", "y + 1", "(2 * 3", "4 ? 4"]
        try
            execute!(vars, line)
        catch
            failed += 1
        end
    end
    total = execute!(vars, "total")
    return 100 + total % 1000 + failed - 1
end

#= mutant no_end_token
rule: bounds
at: @inbounds
demo: (try current(Parser([Token(:name, "a")], 10^7)); true catch e; !(e isa BoundsError) end)
why: Without the check, a line that ends too early makes the parser read behind the last token.

-@borrowck current(p::Parser) = p.tokens[p.pos]
+@borrowck current(p::Parser) = @inbounds p.tokens[p.pos]
=#

#= mutant shared_variables
rule: use_after_move
at: execute!(vars, string("b
demo: any(_ -> (try main(600); false catch; true end), 1:100)
why: Two tasks add variables to the same dictionary.

-    total = execute!(vars, "total")
+    task = Threads.@spawn for i in 1:n
+        execute!(vars, string("a", Char('a' + i % 26), Char('a' + i ÷ 26), " = 1"))
+    end
+    for i in 1:n
+        execute!(vars, string("b", Char('a' + i % 26), Char('a' + i ÷ 26), " = 1"))
+    end
+    wait(task)
+    length(vars) == 2n + 2 || error("lost some variables")
+    total = execute!(vars, "total")
=#

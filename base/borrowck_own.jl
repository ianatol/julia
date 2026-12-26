# This file is a part of Julia. License is MIT: https://julialang.org/license

# The macros `@own` and `@borrowck` for the new core of the borrow checker (Compiler/src/ssair/borrowck). They are not used yet: this file is not
# included anywhere but in tests. With the switch to the new core, it replaces `@own`, `@borrowck` and `_borrowck_definition` in borrowck.jl, except
# for the docstrings, and the sentence about `self` there becomes: "In `(c::T)(args...)`, `self` is another name for `c`, if no argument has this name".
#
# What is different: `self` was a name that the compiler knew, for the first argument of any method. If an argument was called `self` too, then
# the signature was about something else than it said. Now the macro replaces `self`, and only in a definition `(c::T)(args...)`.
# The compiler only sees names of arguments, and each of them has to be the name of exactly one argument.

using Base: isexpr, is_function_def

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
            trusted && throw(ArgumentError("@own: `trusted` is there twice"))
            trusted = true
            mode isa Union{Symbol,String} || throw(ArgumentError("@own: `trusted` needs a reason"))
            mode = Symbol(mode)
        end
        mode isa Symbol || throw(ArgumentError("@own: unknown mode `$mode` for `$name`"))
        push!(parts, name, mode)
    end
    return esc(_borrowck_definition(__module__, __source__, args[end], parts, !trusted, "@own"))
end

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
    signature, self = _name_called_object(ex.args[1])
    self === nothing || _replace_self!(parts, self)
    body = ex.args[2]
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
    return Expr(ex.head, signature, block)
end

# If this is the head of a definition `(c::T)(args...)`: the head, in which the called object has a name, and this name.
# The name is `nothing` for other definitions, and if an argument is called `self`, which is just an argument then.
function _name_called_object(@nospecialize head)
    if isexpr(head, :where) || isexpr(head, :(::), 2) && (isexpr(head.args[1], :call) || isexpr(head.args[1], :where))
        inner, self = _name_called_object(head.args[1])
        return Expr(head.head, inner, head.args[2:end]...), self
    end
    isexpr(head, :call) && isexpr(head.args[1], :(::)) || return head, nothing
    f = head.args[1]
    length(f.args) == 2 && !(f.args[1] isa Symbol) && return head, nothing
    self = length(f.args) == 1 ? gensym(:self) : f.args[1]
    new = Expr(:call, Expr(:(::), self, f.args[end]), head.args[2:end]...)
    return new, _has_argument_self(head.args[2:end]) ? nothing : self
end

function _has_argument_self(args::Vector{Any})
    for a in args
        while a isa Expr && !isempty(a.args)
            if a.head === :parameters || a.head === :tuple
                _has_argument_self(a.args) && return true
                break
            end
            # `x::T`, `x=1`, `x...`, `@nospecialize x`
            a = a.head === :macrocall ? a.args[end] : a.args[1]
        end
        a === :self && return true
    end
    return false
end

# `parts` are pairs of a name and a mode. The mode `into x` names an argument, and so does the mode of `ret`.
function _replace_self!(parts::Vector{Any}, self::Symbol)
    for k in 1:2:length(parts)
        name, mode = parts[k], parts[k+1]
        name === :trusted && continue
        name === :self && (parts[k] = self)
        mode === Symbol("into self") && (parts[k+1] = Symbol("into ", self))
        name === :ret && mode === :self && (parts[k+1] = self)
    end
    return parts
end

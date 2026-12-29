# This file is a part of Julia. License is MIT: https://julialang.org/license

# The validator of early releases. It looks at the final optimized code of one method, in which something else has placed
# calls of `jl_gc_release_memory`, and decides which of them may stay. It trusts nobody: what a callee does with its
# arguments it finds out from the code of the callee, whatever is written or promised about it. It uses only inference, method
# instances and `IRCode`. Do not import anything else here, and in particular nothing that the placement relies on: one mistake
# must not be enough to release memory in use. The tests of this file search it for such names.
#
# Names and classes. A *name* is an SSA value or an argument whose type can lead to a mutable object, or is or holds a `Ptr`. `OUT` is
# one more name, for everything that code outside of this call can reach. A *class* is a set of names. The invariant is
#
#     if two names that are still used, or such a name and OUT, can reach the same memory, then some class has both of them.
#
# A name can be in several classes: a tuple of two arrays is in the classes of both, without making them one. When one object is stored in
# another, all classes of both become one class. The same happens where two paths meet. Classes are never split. A number is not a name. So a number that is made from an
# address puts the address into the class of OUT.
#
# A release of `m` is refused if a class of `m` has OUT in it. Otherwise all names in the classes of `m` are *dead* from there on. It is also refused if
# a dead name is used later, except to read a field, to compare it with `===`, or to give it another name.
#
# Everything that is not listed in `call!`, `foreigncall!` and `step!` puts all of its operands into the class of OUT.
baremodule HintValidator

using Base
using Base: isexpr
using Core: Argument, SSAValue, PhiNode, PiNode, PhiCNode, UpsilonNode, GotoNode, GotoIfNot, ReturnNode, EnterNode,
    CodeInstance, MethodInstance, SimpleVector
using ..Compiler: AbstractInterpreter, IRCode, OptimizationState, WorldRange, argextype, cache_owner,
    compute_trycatch, get_enter_idx, gethandler, run_passes_ipo_safe, singleton_type, typeinf_frame, widenconst

const MAX_CALLEES = 400         # new callees for one method
const MAX_STATEMENTS = 20000    # statements of one method
const MAX_ROUNDS = 20           # how often the summary of one method is computed, because of recursion

#########
# Types #
#########

# A value of this type cannot lead to memory that can be released, and is no address. `String` can: it may own the block of a `Memory`.
# Types and modules lead to globals. They have no names nevertheless, and what is read from their fields is in OUT, see `maybe_world`.
function is_plain(@nospecialize(t), depth::Int=0)
    t === Union{} && return true
    t isa Union && return is_plain(t.a, depth) && is_plain(t.b, depth)
    t isa Type && t <: Type && return true
    t isa DataType || return false
    (t === Symbol || t === Module || t <: Core.Builtin) && return true
    isconcretetype(t) || return false
    t <: Ptr && return false
    isprimitivetype(t) && return true
    (ismutabletype(t) || depth > 8) && return false
    for i in 1:fieldcount(t)
        is_plain(fieldtype(t, i), depth + 1) || return false
    end
    return true
end

# Is it known from the type that the value is a `Ptr`, or one of several types that are? A `Ptr` that is loaded from memory is also in OUT. This is caution: an
# address gets into memory only as a value with a name, which links it, or as a number, which puts it into OUT.
is_ptr(@nospecialize t) = t isa Union ? is_ptr(t.a) || is_ptr(t.b) : t isa Type && t !== Union{} && t <: Ptr

# Can a value of this type be a type or a module, whose fields lead to globals?
maybe_world(@nospecialize t) = typeintersect(t, Union{Type,Module}) !== Union{}

# A literal that nothing can be stored in, and that nothing is released with
is_harmless(@nospecialize x) = x isa Type || x isa Module || x isa Symbol || x isa String || is_plain(typeof(x)) ||
    (x isa Memory && length(x) == 0)

# The type of the elements of a `Memory` or `MemoryRef`, or `Any`
function element_type(@nospecialize t)
    if t isa DataType && isconcretetype(t) && (t <: GenericMemory || t <: GenericMemoryRef)
        return t.parameters[2]
    end
    return Any
end

is_immutable(@nospecialize t) = t isa DataType && isconcretetype(t) && !ismutabletype(t)

#############
# Summaries #
#############

# What a method does to its arguments, as classes of positions: 1 to n for the arguments, the function itself is the first of them, n+1 for the
# result, and n+2 for OUT. `nothing` stands for the worst: all in OUT. `Any[]` is the start: it does not even return.
mutable struct Callee
    const mi::MethodInstance
    const ir::Union{Nothing,IRCode}
    const callers::Vector{Callee}
    summary::Union{Nothing,Vector{BitSet}}
    rounds::Int
end

"""
    Validator(interp)

Holds the summaries of callees for one interpreter, and so for one world. A summary depends on code that was inferred here, which can be better known
than the code that runs. So whoever keeps a hint has to add `edges` to the edges of the method with the hint, and to limit its validity to `worlds`.
"""
mutable struct Validator{Interp<:AbstractInterpreter}
    const interp::Interp
    const callees::IdDict{MethodInstance,Callee}
    const edges::Vector{Any}
    worlds::WorldRange
end
Validator(interp::AbstractInterpreter) =
    Validator{typeof(interp)}(interp, IdDict{MethodInstance,Callee}(), Any[], WorldRange(UInt(0), typemax(UInt)))

# The method instance that an `:invoke` runs, or `nothing` if it is not an ordinary one
function invoked(v::Validator, stmt::Expr)
    target = stmt.args[1]
    if target isa CodeInstance
        target.owner === cache_owner(v.interp) || return nothing
        target = target.def
    end
    (target isa MethodInstance && target.def isa Method) || return nothing
    return target
end

# The optimized code of a callee, or `nothing`
function callee_ir(v::Validator, mi::MethodInstance)
    m = mi.def::Method
    m.is_for_opaque_closure && return nothing
    frame = typeinf_frame(v.interp, mi, false)
    frame === nothing && return nothing
    opt = OptimizationState(frame, v.interp)
    ir = run_passes_ipo_safe(opt.src, opt)
    append!(v.edges, opt.inlining.edges)
    v.worlds = intersect(v.worlds, frame.valid_worlds)
    (length(ir.stmts) <= MAX_STATEMENTS && Int(m.nargs) == length(ir.argtypes)) || return nothing
    return ir
end

# Compute the summaries of all methods that `ir` can invoke, directly or not. All start with "does nothing" and only grow, until they fit each other.
function summarize!(v::Validator, ir::IRCode)
    new = Callee[]
    find_callees!(v, new, ir, nothing)
    k = 0
    while k < length(new)
        k += 1
        c = new[k]
        c.ir === nothing || find_callees!(v, new, c.ir, c)
    end
    work = BitSet(1:length(new))
    index = IdDict{Callee,Int}()
    for k in 1:length(new)
        index[new[k]] = k
    end
    while !isempty(work)
        k = last(work)  # callees first
        delete!(work, k)
        c = new[k]
        old = c.summary
        (old === nothing || c.ir === nothing) && continue
        c.rounds += 1
        found = c.rounds > MAX_ROUNDS ? nothing : try_summary(v, c.ir)
        if found === nothing
            c.summary = nothing
        else
            covers(old, found) && continue
            c.summary = join_classes(old, found)
        end
        for d in c.callers
            push!(work, index[d])
        end
    end
    return nothing
end

function find_callees!(v::Validator, new::Vector{Callee}, ir::IRCode, caller::Union{Nothing,Callee})
    for i in 1:length(ir.stmts)
        stmt = ir.stmts[i][:stmt]
        # One that never returns needs no summary, as nothing comes after it
        (isexpr(stmt, :invoke) && widenconst(ir.stmts[i][:type]) !== Union{}) || continue
        mi = invoked(v, stmt)
        mi === nothing && continue
        c = get(v.callees, mi, nothing)
        if c === nothing
            code = nothing
            if length(new) < MAX_CALLEES
                code = try
                    callee_ir(v, mi)
                catch
                    nothing
                end
            end
            c = Callee(mi, code, Callee[], code === nothing ? nothing : BitSet[], 0)
            v.callees[mi] = c
            push!(new, c)
        end
        caller === nothing || push!(c.callers, caller)
    end
    return nothing
end

function try_summary(v::Validator, ir::IRCode)
    try
        a = Analysis(v, ir, Int[], true)
        run!(a)
        return a.returned
    catch
        return nothing
    end
end

###########
# Classes #
###########

# Is each class in `new` part of a class in `old`?
function covers(old::Vector{BitSet}, new::Vector{BitSet})
    for c in new
        is_part(c, old, 0) || return false
    end
    return true
end
function is_part(c::BitSet, classes::Vector{BitSet}, except::Int)
    for k in 1:length(classes)
        k != except && issubset(c, classes[k]) && return true
    end
    return false
end

# All classes of both, without those that are part of another
function join_classes(a::Vector{BitSet}, b::Vector{BitSet})
    out = copy(a)
    for c in b
        is_part(c, out, 0) && continue
        filter!(d -> !issubset(d, c), out)
        push!(out, c)
    end
    return out
end

# Classes that overlap become one. This is done where two paths meet: names that share a class on one of the paths share one after it, and as there are only
# so many names, a loop ends
function join_overlapping(classes::Vector{BitSet})
    out = BitSet[]
    for c in classes
        c = copy(c)
        k = 1
        while k <= length(out)
            if isempty(intersect(c, out[k]))
                k += 1
            else
                union!(c, out[k])
                deleteat!(out, k)
            end
        end
        push!(out, c)
    end
    return out
end

mutable struct State
    classes::Vector{BitSet}
    dead::Vector{BitSet}        # for each hint, the names that are dead because of it
end

# All classes that have one of `names` become one
function merge!(s::State, names::Vector{Int})
    length(names) < 1 && return nothing
    all = BitSet()
    kept = BitSet[]
    for c in s.classes
        if touches(c, names)
            union!(all, c)
        else
            push!(kept, c)
        end
    end
    isempty(all) || push!(kept, all)
    s.classes = kept
    return nothing
end
function touches(c::BitSet, names::Vector{Int})
    for n in names
        n in c && return true
    end
    return false
end
has_class(s::State, name::Int) = touches_any(s.classes, name)
function touches_any(classes::Vector{BitSet}, name::Int)
    for c in classes
        name in c && return true
    end
    return false
end

###################
# One method body #
###################

struct Analysis{V<:Validator}
    v::V
    ir::IRCode
    hints::Vector{Int}
    is_summary::Bool
    n::Int                          # statements. Argument k is name n+k
    out::Int                        # the name OUT
    named::BitVector                # is this a name?
    uses::Vector{Vector{Int}}       # for each statement, the names in its operands
    tries::Vector{Int}              # for each statement, the `EnterNode` of the innermost `try` around it, or 0
    live::Vector{BitSet}            # for each block, the names that can be used after its phi nodes
    refused::Vector{Union{Nothing,String}}
    returned::Vector{BitSet}        # the summary, as far as it is known
end

is_hint_call(@nospecialize stmt) = isexpr(stmt, :foreigncall) && foreign_name(stmt) === :jl_gc_release_memory

function Analysis(v::Validator, ir::IRCode, hints::Vector{Int}, is_summary::Bool)
    n = length(ir.stmts)
    out = n + length(ir.argtypes) + 1
    named = falses(out)
    for i in 1:n
        stmt = ir.stmts[i][:stmt]
        named[i] = stmt !== nothing && (isexpr(stmt, :gc_preserve_begin) || !is_plain(widenconst(ir.stmts[i][:type])))
    end
    for k in 1:length(ir.argtypes)
        named[n+k] = !is_plain(widenconst(ir.argtypes[k]))
    end
    named[out] = true
    a = Analysis{typeof(v)}(v, ir, hints, is_summary, n, out, named, Vector{Int}[], zeros(Int, n), BitSet[],
        Union{Nothing,String}[nothing for _ in hints], BitSet[])
    for i in 1:n
        push!(a.uses, operand_names(a, ir.stmts[i][:stmt]))
    end
    handlers = compute_trycatch(ir)
    if handlers !== nothing
        for i in 1:n
            h = gethandler(handlers, i)
            h === nothing || (a.tries[i] = get_enter_idx(h))
        end
    end
    liveness!(a)
    return a
end

# The name of an operand. 0 if it has none and does not need one, because it is plain or a harmless literal
function name_of(a::Analysis, @nospecialize x)
    x isa SSAValue && return a.named[x.id] ? x.id : 0
    x isa Argument && return a.named[a.n+x.n] ? a.n + x.n : 0
    x isa QuoteNode && return is_harmless(x.value) ? 0 : a.out
    if x isa GlobalRef || x isa Core.BindingPartition
        t = argextype(x, a.ir)
        return (t isa Core.Const ? is_harmless(t.val) : is_plain(widenconst(t))) ? 0 : a.out
    end
    x isa Expr && return isexpr(x, :boundscheck) ? 0 : a.out
    return is_harmless(x) ? 0 : a.out
end

# All names in a statement, except OUT
function operand_names(a::Analysis, @nospecialize stmt)
    names = Int[]
    if stmt isa PiNode
        add_name!(a, names, stmt.val)
    elseif stmt isa PhiNode
        for k in 1:length(stmt.edges)
            isassigned(stmt.values, k) && add_name!(a, names, stmt.values[k])
        end
    elseif stmt isa PhiCNode
        for k in 1:length(stmt.values)
            isassigned(stmt.values, k) && add_name!(a, names, stmt.values[k])
        end
    elseif stmt isa UpsilonNode || stmt isa ReturnNode
        isdefined(stmt, :val) && add_name!(a, names, stmt.val)
    elseif stmt isa GotoIfNot
        add_name!(a, names, stmt.cond)
    elseif stmt isa EnterNode
        isdefined(stmt, :scope) && add_name!(a, names, stmt.scope)
    else
        add_name!(a, names, stmt)
    end
    return names
end
function add_name!(a::Analysis, names::Vector{Int}, @nospecialize x)
    if x isa Expr
        for y in x.args
            add_name!(a, names, y)
        end
    elseif x isa SSAValue || x isa Argument
        k = name_of(a, x)
        k == 0 || k in names || push!(names, k)
    end
    return nothing
end

# The block of the handler that an exception in statement `i` can reach directly, or 0
function handler_block(a::Analysis, i::Int)
    e = a.tries[i]
    while e != 0
        enter = a.ir.stmts[e][:stmt]::EnterNode
        enter.catch_dest == 0 || return enter.catch_dest
        e = a.tries[e]
    end
    return 0
end

# Sets `a.live`. In a summary the arguments are used until the end
function liveness!(a::Analysis)
    blocks = a.ir.cfg.blocks
    for b in 1:length(blocks)
        push!(a.live, BitSet())
    end
    changed = true
    while changed
        changed = false
        for b in length(blocks):-1:1
            now = BitSet((a.out,))
            for t in blocks[b].succs
                union!(now, a.live[t])
            end
            for t in blocks[b].succs, i in blocks[t].stmts
                delete_phi!(now, a.ir.stmts[i][:stmt], i)
            end
            for t in blocks[b].succs, i in blocks[t].stmts
                stmt = a.ir.stmts[i][:stmt]
                stmt isa PhiNode || continue
                for k in 1:length(stmt.edges)
                    stmt.edges[k] == b && isassigned(stmt.values, k) && add_name!(a, now, stmt.values[k])
                end
            end
            if a.is_summary
                for k in a.n+1:a.out-1
                    a.named[k] && push!(now, k)
                end
            end
            for i in reverse(blocks[b].stmts)
                stmt = a.ir.stmts[i][:stmt]
                stmt isa PhiNode && continue
                delete!(now, i)
                union!(now, a.uses[i])
                h = handler_block(a, i)
                h == 0 || union!(now, a.live[h])
            end
            if !issubset(now, a.live[b])
                union!(a.live[b], now)
                changed = true
            end
        end
    end
    return nothing
end
delete_phi!(now::BitSet, @nospecialize(stmt), i::Int) = (stmt isa PhiNode && delete!(now, i); nothing)
function add_name!(a::Analysis, names::BitSet, @nospecialize x)
    if x isa SSAValue || x isa Argument
        k = name_of(a, x)
        k == 0 || push!(names, k)
    end
    return nothing
end

function run!(a::Analysis)
    blocks = a.ir.cfg.blocks
    start = Union{Nothing,State}[nothing for _ in blocks]
    # The caller still has the arguments of a method with hints. In a summary each argument begins on its own
    classes = [BitSet((a.out,))]
    for k in a.n+1:a.out-1
        a.named[k] || continue
        a.is_summary ? push!(classes, BitSet((k,))) : push!(classes[1], k)
    end
    start[1] = State(classes, BitSet[BitSet() for _ in a.hints])
    work = BitSet((1,))
    while !isempty(work)
        b = first(work)
        delete!(work, b)
        s0 = start[b]::State
        s = State(copy(s0.classes), BitSet[copy(d) for d in s0.dead])
        for i in blocks[b].stmts
            stmt = a.ir.stmts[i][:stmt]
            stmt === nothing && continue
            h = handler_block(a, i)
            if a.tries[i] != 0
                # Everything in a `try` can be in the exception, or on the stack of exceptions
                isempty(a.uses[i]) || stmt isa PhiNode || merge!(s, vcat(a.uses[i], a.out))
                # The state after the statement is not needed: whatever it links is in OUT already, and the handler cannot use its result
                h == 0 || flow!(a, start, work, s, h, 0)
            end
            stmt isa PhiNode || step!(a, s, i, stmt)
            a.tries[i] != 0 && a.named[i] && has_class(s, i) && merge!(s, Int[i, a.out])
        end
        for t in blocks[b].succs
            flow!(a, start, work, s, t, b)
        end
    end
    return nothing
end

# The state `s` reaches block `t`. `b` is the block that it comes from, or 0 for an exception
function flow!(a::Analysis, start::Vector{Union{Nothing,State}}, work::BitSet, s::State, t::Int, b::Int)
    phis = Int[]                # phi nodes of the block that are used, and what each of them gets on this edge
    values = Vector{Int}[]
    for i in a.ir.cfg.blocks[t].stmts
        stmt = a.ir.stmts[i][:stmt]
        stmt isa PhiNode && a.named[i] && i in a.live[t] || continue
        b == 0 && error("an exception reaches a phi node")
        push!(phis, i)
        from = Int[]
        for k in 1:length(stmt.edges)
            (stmt.edges[k] == b && isassigned(stmt.values, k)) || continue
            x = name_of(a, stmt.values[k])
            x == 0 && continue
            has_class(s, x) || error("a name without class")
            push!(from, x)
        end
        is_shared_const(a, i) && push!(from, a.out)
        push!(values, from)
    end
    classes = BitSet[]
    for c in s.classes
        new = arrive(a, c, t, phis, values)
        isempty(new) || is_part(new, classes, 0) || push!(classes, new)
    end
    for k in 1:length(phis)
        isempty(values[k]) && push!(classes, BitSet((phis[k],)))
    end
    dead = BitSet[arrive(a, d, t, phis, values) for d in s.dead]
    old = start[t]
    if old === nothing
        start[t] = State(classes, dead)
        push!(work, t)
        return nothing
    end
    same = covers(old.classes, classes)
    for k in 1:length(dead)
        same &= issubset(dead[k], old.dead[k])
        union!(dead[k], old.dead[k])
    end
    same && return nothing
    start[t] = State(join_overlapping(join_classes(old.classes, classes)), dead)
    push!(work, t)
    return nothing
end

function arrive(a::Analysis, c::BitSet, t::Int, phis::Vector{Int}, values::Vector{Vector{Int}})
    new = intersect(c, a.live[t])
    for i in phis
        delete!(new, i)
    end
    for k in 1:length(phis)
        touches(c, values[k]) && push!(new, phis[k])
    end
    return new
end

# Does inference know the value, and is it an object that others have too?
function is_shared_const(a::Analysis, i::Int)
    t = a.ir.stmts[i][:type]
    return t isa Core.Const && !is_harmless(t.val)
end

# Statement `i` gets the classes of `from`, or a new class if there are none. It is in no class before that: if it ran before, in a loop, its old value
# is not used any more, and `flow!` has dropped it
function define!(a::Analysis, s::State, i::Int, from::Vector{Int})
    a.named[i] || return nothing
    is_shared_const(a, i) && (from = vcat(from, a.out))
    for k in 1:length(s.classes)
        c = s.classes[k]
        touches(c, from) && push!(c, i)
    end
    isempty(from) && push!(s.classes, BitSet((i,)))
    return nothing
end

# What is not known: everything goes to OUT
function unknown!(a::Analysis, s::State, i::Int, names::Vector{Int})
    isempty(names) || merge!(s, vcat(names, a.out))
    define!(a, s, i, Int[a.out])
    return nothing
end

# The names of some operands. OUT is one of them if there is a literal or a global that is not harmless
function names_of(a::Analysis, args)
    names = Int[]
    for x in args
        k = name_of(a, x)
        k == 0 || k in names || push!(names, k)
    end
    return names
end

type_of(a::Analysis, @nospecialize x) = widenconst(argextype(x, a.ir))

const RENAMES = 1       # a dead operand gives a dead result
const USES = 2          # an operand must not be dead

function step!(a::Analysis, s::State, i::Int, @nospecialize stmt)
    f = isexpr(stmt, :call) ? singleton_type(argextype(stmt.args[1], a.ir)) : nothing
    uses = a.uses[i]
    for x in uses
        has_class(s, x) || error("a name without class")
    end
    for k in 1:length(a.hints)
        dead = s.dead[k]
        was_dead = touches(dead, uses)
        if was_dead && !reads_header(a, stmt, f, dead)
            a.refused[k] === nothing && (a.refused[k] = "the memory, or what leads to it, is used later")
        end
        was_dead && a.named[i] && push!(dead, i)
    end
    if i in a.hints
        release!(a, s, i, stmt::Expr)
    elseif stmt isa PiNode
        define!(a, s, i, names_of(a, (stmt.val,)))
    elseif stmt isa ReturnNode
        a.is_summary && isdefined(stmt, :val) && return!(a, s, stmt.val)
    elseif stmt isa GotoNode || stmt isa GotoIfNot
        # only uses
    elseif stmt isa SSAValue || stmt isa Argument || stmt isa PhiCNode || stmt isa UpsilonNode || stmt isa EnterNode
        unknown!(a, s, i, uses)
    elseif !(stmt isa Expr)
        define!(a, s, i, names_of(a, (stmt,)))
    elseif stmt.head === :call
        call!(a, s, i, stmt, f)
    elseif stmt.head === :invoke
        invoke!(a, s, i, stmt)
    elseif stmt.head === :foreigncall
        foreigncall!(a, s, i, stmt)
    elseif stmt.head === :new
        new_object!(a, s, i, stmt.args[2:length(stmt.args)])
    elseif stmt.head === :gc_preserve_begin
        define!(a, s, i, names_of(a, stmt.args))
    elseif stmt.head === :gc_preserve_end || stmt.head === :static_parameter || stmt.head === :boundscheck || stmt.head === :leave ||
            stmt.head === :pop_exception || stmt.head === :loopinfo || stmt.head === :meta || stmt.head === :isdefined ||
            stmt.head === :throw_undef_if_not
        only_uses!(a, s, i)
    else
        unknown!(a, s, i, uses)
    end
    return nothing
end

# Links nothing. If there is a result with a name, it can be an operand or something from outside
only_uses!(a::Analysis, s::State, i::Int) = define!(a, s, i, vcat(a.uses[i], a.out))

# The object itself is not released, only its data. So its fields can still be read
function reads_header(a::Analysis, @nospecialize(stmt), @nospecialize(f), dead::BitSet)
    stmt isa PiNode && return true
    f === (===) && return true
    if f === getfield && length((stmt::Expr).args) >= 3
        args = stmt.args
        return !touches(dead, names_of(a, args[3:length(args)])) && !touches(dead, names_of(a, args[1:1]))
    end
    return false
end

function new_object!(a::Analysis, s::State, i::Int, args)
    names = names_of(a, args)
    is_immutable(widenconst(a.ir.stmts[i][:type])) || merge!(s, names)
    define!(a, s, i, names)
    return nothing
end

# What is stored in an object that may be a type or a module, or has no name, is stored outside
function store!(a::Analysis, s::State, i::Int, @nospecialize(target), @nospecialize(value))
    names = names_of(a, (value,))
    if !isempty(names)
        k = name_of(a, target)
        k == 0 || push!(names, k)
        (k == 0 || maybe_world(type_of(a, target))) && push!(names, a.out)
        merge!(s, names)
    end
    define!(a, s, i, names_of(a, (value,)))
    return nothing
end

function call!(a::Analysis, s::State, i::Int, stmt::Expr, @nospecialize f)
    args = stmt.args
    nargs = length(args) - 1
    result = widenconst(a.ir.stmts[i][:type])
    if f === getfield && nargs >= 2
        t = type_of(a, args[2])
        from = names_of(a, (args[2],))
        (isempty(from) || maybe_world(t) || !is_immutable(t) && is_ptr(result)) && push!(from, a.out)
        define!(a, s, i, from)
    elseif f === Core.memoryrefget && nargs >= 1
        from = names_of(a, (args[2],))
        (isempty(from) || is_ptr(result)) && push!(from, a.out)
        define!(a, s, i, from)
    elseif f === typeassert || f === Core.ifelse || f === Core.compilerbarrier || f === Core.memoryrefnew || f === tuple
        define!(a, s, i, names_of(a, args[2:length(args)]))
    elseif f === Core.memorynew
        new_object!(a, s, i, args[2:length(args)])
    elseif f === setfield! && nargs >= 3
        store!(a, s, i, args[2], args[4])
    elseif f === Core.memoryrefset! && nargs >= 2
        store!(a, s, i, args[2], args[3])
    elseif f === (===) || f === isa || f === typeof || f === Core.sizeof || f === Core.bitsizeof || f === nfields || f === isdefined || f === Core.memoryrefoffset ||
            f === Core.memoryref_isassigned || f === (<:) || f === throw || f === Core.donotdelete
        only_uses!(a, s, i)
    elseif f === Core.Intrinsics.bitcast || f === Core.Intrinsics.add_ptr || f === Core.Intrinsics.sub_ptr
        from = names_of(a, args[2:length(args)])
        if result <: Ptr && !isempty(from)
            define!(a, s, i, from)
        else    # a number from an address, or an address from a number
            unknown!(a, s, i, a.uses[i])
        end
    elseif (f === Core.Intrinsics.pointerref && nargs == 3 || f === Core.Intrinsics.pointerset && nargs == 4) && plain_address(a, args[2])
        t = type_of(a, args[2])
        if t isa DataType && t <: Ptr && isconcretetype(t) && is_plain(t.parameters[1])
            only_uses!(a, s, i)
        else
            unknown!(a, s, i, a.uses[i])
        end
    else
        unknown!(a, s, i, a.uses[i])
    end
    return nothing
end

# Can the address be followed back to a `Memory` of plain elements, or a `String`? Reading or writing bytes there does not move any address. Anywhere else, it can.
function plain_address(a::Analysis, @nospecialize x)
    for _ in 1:20
        x isa SSAValue || return false
        stmt = a.ir.stmts[x.id][:stmt]
        if stmt isa PiNode
            x = stmt.val
        elseif isexpr(stmt, :foreigncall)
            return is_foreign(stmt, :jl_string_ptr, (Ptr{UInt8},), (Any,)) && type_of(a, stmt.args[6]) === String
        elseif isexpr(stmt, :call)
            f = singleton_type(argextype(stmt.args[1], a.ir))
            if f === Core.Intrinsics.bitcast && length(stmt.args) == 3
                x = stmt.args[3]
            elseif (f === Core.Intrinsics.add_ptr || f === Core.Intrinsics.sub_ptr) && length(stmt.args) == 3
                x = stmt.args[2]
            elseif f === getfield && length(stmt.args) >= 3
                t = type_of(a, stmt.args[2])
                field = stmt.args[3]
                return field isa QuoteNode && (field.value === :ptr || field.value === :ptr_or_offset) && is_plain(element_type(t))
            else
                return false
            end
        else
            return false
        end
    end
    return false
end

################
# C functions  #
################

# The name of a C function without a library, or `nothing`
function foreign_name(stmt::Expr)
    x = stmt.args[1]
    isexpr(x, :tuple) && length(x.args) == 1 && (x = x.args[1])
    x isa QuoteNode && (x = x.value)
    x isa Tuple && length(x) == 1 && (x = x[1])
    return x isa Symbol ? x : nothing
end

# Is it an ordinary call of the C function `name` with one of the types in `returns`, and exactly these argument types?
function is_foreign(stmt::Expr, name::Symbol, returns::Tuple, types::Tuple)
    foreign_name(stmt) === name || return false
    args = stmt.args
    (length(args) >= 5 + length(types) && args[4] === 0) || return false
    convention = args[5]
    convention isa QuoteNode && (convention = convention.value)
    convention isa SimpleVector && length(convention) == 3 && (convention = convention[3])
    convention isa Tuple && length(convention) >= 1 && (convention = convention[1])
    convention === :ccall || return false
    found = false
    for t in returns
        found |= args[2] === t
    end
    given = args[3]
    (found && given isa SimpleVector && length(given) == length(types)) || return false
    for k in 1:length(types)
        given[k] === types[k] || return false
    end
    return true
end

function foreigncall!(a::Analysis, s::State, i::Int, stmt::Expr)
    args = stmt.args
    V = Ptr{Cvoid}
    result = widenconst(a.ir.stmts[i][:type])
    if is_foreign(stmt, :jl_alloc_genericmemory, (Any, Ref{result}), (Any, Csize_t)) && is_plain(element_type(result)) ||
            is_foreign(stmt, :jl_alloc_string, (Any, Ref{String}), (Csize_t,)) || is_foreign(stmt, :jl_alloc_string, (Any, Ref{String}), (Int,))
        define!(a, s, i, Int[])
    elseif is_foreign(stmt, :jl_genericmemory_copy_slice, (Any, Ref{result}), (Any, V, Csize_t)) && is_plain(element_type(type_of(a, args[6]))) &&
            plain_address(a, args[7])
        define!(a, s, i, Int[])
    elseif (is_foreign(stmt, :memmove, (V,), (V, V, Csize_t)) || is_foreign(stmt, :memcpy, (V,), (V, V, Csize_t)) ||
            is_foreign(stmt, :memcmp, (Cint,), (V, V, Csize_t))) && plain_address(a, args[6]) && plain_address(a, args[7]) ||
            (is_foreign(stmt, :memset, (V,), (V, Cint, Csize_t)) || is_foreign(stmt, :memchr, (Ptr{UInt8},), (Ptr{UInt8}, Int32, Csize_t)) ||
            is_foreign(stmt, :strlen, (Csize_t,), (Ptr{UInt8},))) && plain_address(a, args[6])
        define!(a, s, i, names_of(a, (args[6],)))
    elseif is_foreign(stmt, :jl_genericmemory_copyto, (Cvoid,), (Any, V, Any, V, Int)) &&
            is_plain(element_type(type_of(a, args[6]))) && is_plain(element_type(type_of(a, args[8]))) &&
            plain_address(a, args[7]) && plain_address(a, args[9])
        only_uses!(a, s, i)
    else
        unknown!(a, s, i, a.uses[i])
    end
    return nothing
end

#########
# Calls #
#########

function invoke!(a::Analysis, s::State, i::Int, stmt::Expr)
    mi = invoked(a.v, stmt)
    c = mi === nothing ? nothing : get(a.v.callees, mi, nothing)
    summary = c === nothing ? nothing : c.summary
    if summary === nothing
        unknown!(a, s, i, a.uses[i])
        return nothing
    end
    m = (mi::MethodInstance).def::Method
    npos = Int(m.nargs)
    args = stmt.args[2:length(stmt.args)]
    if m.isva ? length(args) < npos - 1 : length(args) != npos
        unknown!(a, s, i, a.uses[i])
        return nothing
    end
    names = Vector{Int}[]       # for each position
    for p in 1:npos
        push!(names, names_of(a, m.isva && p == npos ? args[p:length(args)] : args[p:p]))
    end
    push!(names, Int[])         # the result
    push!(names, Int[a.out])
    from = Int[]
    # The summary knows an argument only as a whole. The callee may have linked two things that the argument leads to. So all classes of an argument
    # become one, even if the class in the summary has nothing but this argument. Each argument with a name is in at least one
    for class in summary
        all = Int[]
        for p in class
            append!(all, names[p])
        end
        merge!(s, all)
        npos + 1 in class && append!(from, all)
    end
    define!(a, s, i, from)
    return nothing
end

# Add the state at a `return` to the summary
function return!(a::Analysis, s::State, @nospecialize val)
    npos = a.out - a.n - 1
    k = name_of(a, val)
    found = BitSet[]
    for c in s.classes
        class = BitSet()
        for p in 1:npos
            a.n + p in c && push!(class, p)
        end
        k != 0 && k in c && push!(class, npos + 1)
        a.out in c && push!(class, npos + 2)
        isempty(class) || push!(found, class)
    end
    all = join_classes(a.returned, found)
    empty!(a.returned)
    append!(a.returned, all)
    return nothing
end

#########
# Hints #
#########

# A release has exactly this form: the memory, and after the operands only the memory again, to keep it alive, or numbers
function is_release(a::Analysis, stmt::Expr)
    is_foreign(stmt, :jl_gc_release_memory, (Cint,), (Any,)) || return false
    m = stmt.args[6]
    (m isa SSAValue || m isa Argument) || return false
    t = type_of(a, m)
    (t isa DataType && isconcretetype(t) && t <: GenericMemory) || return false
    for k in 7:length(stmt.args)
        x = stmt.args[k]
        x === m || x isa Int || return false
    end
    return true
end

function release!(a::Analysis, s::State, i::Int, stmt::Expr)
    k = findfirst(==(i), a.hints)::Int
    m = is_release(a, stmt) ? name_of(a, stmt.args[6]) : 0
    if m == 0
        a.refused[k] === nothing && (a.refused[k] = "this is not a release of a `Memory`")
        unknown!(a, s, i, a.uses[i])
        return nothing
    end
    for c in s.classes
        m in c || continue
        if a.out in c
            a.refused[k] === nothing && (a.refused[k] = "something outside may lead to the memory")
        else
            union!(s.dead[k], c)
        end
    end
    return nothing
end

"""
    validate_hints(v::Validator, ir::IRCode, hints::Vector{Int}) -> Vector{Union{Nothing,String}}

For each statement in `hints`, `nothing` if this release can stay in `ir`, or the reason why it has to be removed. If anything goes wrong, all have to be removed.
"""
function validate_hints(v::Validator, ir::IRCode, hints::Vector{Int})
    answer = Union{Nothing,String}["the validator failed" for _ in hints]
    isempty(hints) && return answer
    length(ir.stmts) <= MAX_STATEMENTS || return answer
    left = collect(1:length(hints))
    try
        for k in 1:length(hints)
            is_hint_call(ir.stmts[hints[k]][:stmt]) || return answer
            findfirst(==(hints[k]), hints) == k || return answer
        end
        summarize!(v, ir)
        # A hint that is removed is a use of the memory no more. Then the others are looked at again
        ir = copy(ir)
        while !isempty(left)
            a = Analysis(v, ir, hints[left], false)
            run!(a)
            still = Int[]
            for k in 1:length(left)
                reason = a.refused[k]
                answer[left[k]] = reason
                if reason === nothing
                    push!(still, left[k])
                else
                    ir.stmts[hints[left[k]]][:stmt] = nothing
                end
            end
            length(still) == length(left) && return answer
            left = still
        end
        return answer
    catch
        empty!(v.callees)   # some may not be finished
        return fill!(answer, "the validator failed")
    end
end

end # baremodule HintValidator

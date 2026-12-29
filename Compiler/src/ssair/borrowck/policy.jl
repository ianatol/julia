# Rules that are not needed for memory safety, and the text of messages. This file can only add violations and lints.

using Core: DebugInfo
using ..Compiler: DebugInfoStream, edge_debuginfo, has_prev_debuginfo, prev_debuginfo, source_location

function policy!(L::Ledger)
    for fn in L.order
        c = fn.cfn
        c === nothing && continue
        m = fn.key.mi.def::Method
        c.status === :checked && own_meta(m) === nothing && needs_signature(m) &&
            push!(c.violations, Violation(:no_signature, str("`", m.name, "` has no signature. Declare it with `@borrowck` or `@own`"), 0, 0))
        lint_exclusive!(L, c)
    end
    return L
end

################
# no_signature #
################

# Did the user write this method, and give it a name? It has no `@own` or `@borrowck`.
function needs_signature(m::Method)
    s = unwrap_unionall(m.sig)
    f = s isa DataType && length(s.parameters) >= 1 ? unwrap_unionall(s.parameters[1]) : Any
    # keyword arguments: this method only sorts them. The body is a method of its own, and the signature is there
    f === typeof(Core.kwcall) && return false
    is_keyword_body(m.name) && return true
    # closures and functions without a name. The type of the function `f` has the name `#f`
    t = f isa DataType ? str(f.name.name) : ""
    Base.startswith(t, "#") && t != str("#", m.name) && return false
    isdefined(m, :source) && m.source !== nothing || return true
    src = _uncompressed_ir(m)
    return !(is_forwarder(src) || is_plain_constructor(src))
end

is_keyword_body(name::Symbol) = Base.occursin("#kw_body#", str(name))

function resolve_ssa(src::Core.CodeInfo, @nospecialize x)
    while x isa SSAValue
        x = src.code[x.id]
    end
    return x
end

# Lowering makes such methods for default values and keyword arguments. They end with a call of the same object with more arguments, or of the body
# of the method with keywords.
function is_forwarder(src::Core.CodeInfo)
    n = length(src.code)
    r = n == 0 ? nothing : src.code[n]
    r isa ReturnNode && isdefined(r, :val) || return false
    call = resolve_ssa(src, r.val)
    isexpr(call, :call) || return false
    f = resolve_ssa(src, call.args[1])
    f isa SlotNumber && return f.id == 1
    return f isa GlobalRef && is_keyword_body(f.name)
end

# The constructors that each `struct` has, and those that do nothing else: they convert the arguments, and make the object
function is_plain_constructor(src::Core.CodeInfo)
    length(src.slotnames) >= 1 && src.slotnames[1] === Base.Symbol("#ctor-self#") || return false
    for i = 1:length(src.code)
        s = src.code[i]
        isexpr(s, :(=)) && (s = s.args[2])
        isexpr(s, :call) || continue
        f = resolve_ssa(src, s.args[1])
        f isa GlobalRef && (f.name === :fieldtype || f.name === :isa || f.name === :apply_type || f.name === :convert) || return false
    end
    return true
end

#########
# Lints #
#########

# An object is used while the result of `borrow_mut` for it is still needed
function lint_exclusive!(L::Ledger, c::CFn)
    for b in c.blocks, j = 1:length(b.ops)
        op = b.ops[j]
        op.kind === OP_CALL && op.dst != 0 && is_exclusive(L.cfns[op.fn]) || continue
        derived = BitSet(op.dst)
        r = region(c, op.dst)
        other = 0           # an operation that uses the object by another name
        for q = j+1:length(b.ops)
            o = b.ops[q]
            from_it, others = false, false
            for a in o.args
                a == 0 && continue
                a in derived ? (from_it = true) : region(c, a) == r && (others = true)
            end
            if from_it && other != 0
                push!(c.lints, Violation(:exclusive_borrow, str("the object is used while the exclusive borrow ", variable_name(L, c, op.dst),
                    " of it is still needed"), b.ops[other].idx, op.idx))
                break
            end
            from_it && o.dst != 0 && push!(derived, o.dst)
            others && other == 0 && (other = q)
        end
    end
    return nothing
end

function is_exclusive(c::CFn)
    m = c.key.mi.def::Method
    return c.row != 0 && m.name === :borrow_mut && moduleroot(m.module) === Base
end

############
# Messages #
############

# The text of a violation for the user
function message(L::Ledger, c::CFn, v::Violation)
    v.other > 0 || return v.text
    l = statement_line(L, c, v.other)
    return l > 0 && l != statement_line(L, c, v.idx) ? str(v.text, " (that was in line ", l, ")") : v.text
end

# The line of a statement in the file of the method, or the line of the method
function statement_line(L::Ledger, c::CFn, idx::Int)
    m = c.key.mi.def::Method
    ir = c.number <= length(L.order) ? L.order[c.number].ir : nothing
    ir === nothing || !(1 <= idx <= length(ir.stmts)) && return Int(m.line)
    return line_near(m, ir.debuginfo, idx)
end

# If the statement comes from a macro of another file: is there something close that was given to this macro?
function line_near(m::Method, di::Union{DebugInfo,DebugInfoStream}, idx::Int)
    for k = idx:-1:1
        l = line_in_file(m, di, k)
        l > 0 && return l
    end
    return Int(m.line)
end

# The innermost location, if it is in the file of the method, or 0
function line_in_file(m::Method, di::Union{DebugInfo,DebugInfoStream}, pc::Int)
    line = 0
    while di !== nothing && pc > 0
        while pc > 0 && has_prev_debuginfo(di, pc)
            di, pc = prev_debuginfo(di, pc)
        end
        pc > 0 || break
        line = !(di.def isa Symbol) || di.def === m.file ? Int(source_location(di, pc).line) : 0
        di, pc = edge_debuginfo(di, pc)
    end
    return line
end

# From audit records to a table of rows.
#
# base/borrowck_audit.jl says what somebody claims about a method and what they relied on. This file finds the method, tests that its code and everything
# that it can reach are still what was read, and that the record has a reason for each thing that needs one. What it cannot test is
# whether a reason is right. A record that fails any test makes no row, and a method without a row is refused by the gate.
#
# contrib/borrowck/audit.jl makes records with the same functions, so both agree about what a record needs.

using Core: TypeofVararg
using ..Compiler: NUM_EFFECTS_OVERRIDES, NUM_IR_FLAGS, _findsup, visit

##################
# Canonical text #
##################

# The code of a method as text that is the same in each build of the same source. It differs from the source text: names of globals are resolved, and nothing
# depends on the order in which things were compiled. What has no such text (addresses, mutable objects other than arrays, methods as values) is an error,
# and then there is no fingerprint.
mutable struct RecordWriter
    const out::Vector{UInt8}
    const names::Vector{Symbol}         # names that lowering has numbered, in the order in which they appear
    const vars::Vector{TypeVar}         # the variables of the `where` around the current type
    const seen::Vector{Core.TypeName}   # the types that appeared
    src::Union{Nothing,CodeInfo}        # the code that is written
end
RecordWriter() = RecordWriter(UInt8[], Symbol[], TypeVar[], Core.TypeName[], nothing)

record_error(what::String) = throw(ErrorException(what))

function record_put(w::RecordWriter, s::String)
    length(w.out) < 4_000_000 || record_error("the text of its code is too long")
    for i = 1:ncodeunits(s)
        push!(w.out, codeunit(s, i))
    end
    return nothing
end
record_text(w::RecordWriter) = Base.String(copy(w.out))

# `#12#f` is `#%#f`, and `#s12` is `#%`: these numbers differ from build to build
function record_plain_name(name::Symbol)
    s = Base.String(name)
    out = UInt8[]
    n, i = ncodeunits(s), 1
    while i <= n
        c = codeunit(s, i)
        push!(out, c)
        i += 1
        c == 0x23 || continue           # '#'
        j = i
        j < n && codeunit(s, j) == 0x73 && (j += 1) # 's'
        k = j
        while k <= n && 0x30 <= codeunit(s, k) <= 0x39
            k += 1
        end
        if k > j
            push!(out, 0x25)            # '%'
            i = k
        end
    end
    return Base.String(out)
end

# A name with characters that have a meaning in this text is written in hexadecimal digits. (`|` separates the parts of a key.)
function record_word(s::String)
    ok = ncodeunits(s) > 0
    for i = 1:ncodeunits(s)
        c = codeunit(s, i)
        (c <= 0x20 || c == 0x22 || c == 0x27 || c == 0x28 || c == 0x29 || c == 0x2c || c == 0x7b || c == 0x7c || c == 0x7d || c == 0x7f) && (ok = false)
    end
    ok && return s
    r = "'"
    for i = 1:ncodeunits(s)
        r = str(r, Base.string(codeunit(s, i); base=16, pad=2))
    end
    return str(r, "'")
end

function record_name(w::RecordWriter, name::Symbol)
    plain = record_plain_name(name)
    record_put(w, record_word(plain))
    plain == Base.String(name) && return nothing
    # Two different names stay different
    k = 0
    for i = 1:length(w.names)
        w.names[i] === name && (k = i)
    end
    if k == 0
        push!(w.names, name)
        k = length(w.names)
    end
    record_put(w, str("%", k))
    return nothing
end

function record_module(mod::Module)
    up = parentmodule(mod)
    (up === mod || up === Main) && return record_word(record_plain_name(nameof(mod)))
    return str(record_module(up), ".", record_word(record_plain_name(nameof(mod))))
end

# Names of types always have a module, so `T1` can only be a variable
function record_type(w::RecordWriter, @nospecialize(t))
    if t === Union{}
        record_put(w, "Union{}")
    elseif t isa TypeVar
        for i = length(w.vars):-1:1
            w.vars[i] === t && return record_put(w, str("T", i))
        end
        record_put(w, "?")
        record_name(w, t.name)
    elseif t isa UnionAll
        push!(w.vars, t.var)
        record_type(w, t.body)
        pop!(w.vars)
        record_put(w, str(" where T", length(w.vars) + 1))
        if t.var.lb !== Union{}
            record_put(w, ">:")
            record_type(w, t.var.lb)
        end
        if t.var.ub !== Any
            record_put(w, "<:")
            record_type(w, t.var.ub)
        end
    elseif t isa Union
        # The order of the types in a union may be different in another build
        parts = Any[]
        record_union_parts(parts, t)
        keys = String[]
        for p in parts
            sub = RecordWriter(UInt8[], Symbol[], w.vars, Core.TypeName[], nothing)
            record_type(sub, p)
            push!(keys, record_text(sub))
        end
        record_sort!(keys, parts)
        record_put(w, "Union{")
        for i = 1:length(parts)
            i == 1 || record_put(w, ",")
            record_type(w, parts[i])
        end
        record_put(w, "}")
    elseif t isa TypeofVararg
        record_put(w, "Vararg{")
        Base.isdefined(t, :T) && record_type(w, t.T)
        if Base.isdefined(t, :N)
            record_put(w, ",")
            record_value(w, t.N)
        end
        record_put(w, "}")
    elseif Base.isType(t)
        record_put(w, Base.isTypeEq(t) ? "Type{" : "TypeEgal{")
        record_value(w, Base.type_parameter(t))
        record_put(w, "}")
    elseif t isa DataType
        push!(w.seen, t.name)
        record_put(w, str(record_module(t.name.module), "."))
        record_name(w, t.name.name)
        if !isempty(t.parameters)
            record_put(w, "{")
            for i = 1:length(t.parameters)
                i == 1 || record_put(w, ",")
                record_value(w, t.parameters[i])
            end
            record_put(w, "}")
        elseif t.name === Tuple.name
            record_put(w, "{}")
        end
    else
        record_error(str("a type of the kind ", typeof(t)))
    end
    return nothing
end

function record_union_parts(parts::Vector{Any}, @nospecialize(t))
    if t isa Union
        record_union_parts(parts, t.a)
        record_union_parts(parts, t.b)
    else
        push!(parts, t)
    end
    return parts
end

# Insertion sort. `also` is moved along
function record_sort!(keys::Vector{String}, also::Union{Nothing,Vector{Any}}=nothing)
    for i = 2:length(keys)
        j = i
        while j > 1 && isless(keys[j], keys[j-1])
            keys[j], keys[j-1] = keys[j-1], keys[j]
            also === nothing || ((also[j], also[j-1]) = (also[j-1], also[j]))
            j -= 1
        end
    end
    return keys
end

# A value in the code, or of a constant
function record_value(w::RecordWriter, @nospecialize(x), depth::Int=0)
    depth < 100 || record_error("a value in its code is too deep")
    if x isa Type || x isa TypeVar || x isa TypeofVararg
        record_type(w, x)
    elseif x isa Int || x isa Bool || x === nothing
        record_put(w, str(x))
    elseif x isa Symbol
        record_put(w, ":")
        record_name(w, x)
    elseif x isa String
        record_put(w, str("\"", ncodeunits(x), ":", x, "\""))
    elseif x isa Module
        record_put(w, str("module ", record_module(x)))
    elseif x isa Expr
        record_expr(w, x, depth)
    elseif x isa GlobalRef
        record_global(w, x)
    elseif x isa SSAValue
        record_put(w, str("%", x.id))
    elseif x isa SlotNumber
        record_put(w, str("_", x.id))
    elseif x isa Argument
        record_put(w, str("arg", x.n))
    elseif x isa GotoNode
        record_put(w, str("goto ", x.label))
    elseif x isa GotoIfNot
        record_put(w, str("goto ", x.dest, " if not "))
        record_value(w, x.cond, depth + 1)
    elseif x isa ReturnNode
        record_put(w, "return ")
        Base.isdefined(x, :val) && record_value(w, x.val, depth + 1)
    elseif x isa NewvarNode
        record_put(w, str("newvar ", x.slot.id))
    elseif x isa EnterNode
        record_put(w, str("enter ", x.catch_dest, " "))
        Base.isdefined(x, :scope) && record_value(w, x.scope, depth + 1)
    elseif x isa QuoteNode
        record_put(w, "quote(")
        record_value(w, x.value, depth + 1)
        record_put(w, ")")
    elseif x isa LineNumberNode
        # says nothing about what the code does
    elseif x isa CodeInfo
        record_code(w, x, depth + 1)
    elseif x isa Method
        # Lowering names the method in which a C function is called
        x.is_for_opaque_closure && record_error("an opaque closure in its code")
        record_put(w, "method ")
        record_type(w, x.sig)
    elseif x isa SimpleVector
        record_put(w, "svec(")
        for i = 1:length(x)
            record_value(w, x[i], depth + 1)
            record_put(w, ",")
        end
        record_put(w, ")")
    elseif x isa Array || x isa Memory
        record_type(w, typeof(x))
        x isa Array && record_value(w, size(x), depth + 1)
        record_put(w, "[")
        for i = 1:length(x)
            isassigned(x, i) ? record_value(w, x[i], depth + 1) : record_put(w, "undef")
            record_put(w, ",")
        end
        record_put(w, "]")
    else
        T = typeof(x)
        if x isa Ptr
            Base.UInt(x) == 0 || record_error("the address of something in its code")
            record_type(w, T)
            record_put(w, "(null)")
        elseif Base.isprimitivetype(T)
            record_type(w, T)
            record_put(w, "(")
            record_bits(w, x)
            record_put(w, ")")
        elseif Base.ismutabletype(T)
            # What is in it can change after it was looked at
            record_error(str("a mutable object of the type ", T, " in its code"))
        else
            T === typeof(()) || T.name === Tuple.name || record_type(w, T)
            record_put(w, "(")
            for i = 1:nfields(x)
                Base.isdefined(x, i) ? record_value(w, Core.getfield(x, i), depth + 1) : record_put(w, "undef")
                record_put(w, ",")
            end
            record_put(w, ")")
        end
    end
    return nothing
end

function record_bits(w::RecordWriter, @nospecialize(x))
    n = Core.sizeof(x)
    T = n == 1 ? UInt8 : n == 2 ? UInt16 : n == 4 ? UInt32 : n == 8 ? UInt64 : n == 16 ? UInt128 : record_error(str("a value of the type ", typeof(x), " in its code"))
    record_put(w, Base.string(Core.Intrinsics.bitcast(T, x); base=16))
    return nothing
end

function record_expr(w::RecordWriter, x::Expr, depth::Int)
    record_put(w, str("(", x.head))
    for i = 1:length(x.args)
        record_put(w, " ")
        record_value(w, x.args[i], depth + 1)
    end
    record_put(w, ")")
    src = w.src
    ref = src === nothing ? nothing : record_module_access(src, x)
    ref === nothing || record_global(w, ref)
    return nothing
end

# The value of a constant global, as `(true, value)`
function record_constant(ref::GlobalRef)
    Base.isdefined(ref.mod, ref.name) && isconst(ref.mod, ref.name) || return (false, nothing)
    return (true, getglobal(ref.mod, ref.name))
end

# `Core.memoryrefget` in Base is not a `GlobalRef`, but a call of `getproperty`. Returns the global, or `nothing` if this is something else
function record_module_access(src::CodeInfo, @nospecialize(x))
    isexpr(x, :call) && length(x.args) == 3 || return nothing
    record_operand(src, x.args[1]) === (true, Base.getproperty) || return nothing
    known, mod = record_operand(src, x.args[2])
    known && mod isa Module || return nothing
    known, name = record_operand(src, x.args[3])
    return known && name isa Symbol ? GlobalRef(mod, name) : nothing
end

# What an operand is, if the code says so, as `(true, value)`
function record_operand(src::CodeInfo, @nospecialize(x))
    for _ = 1:length(src.code)
        x isa SSAValue || break
        x = src.code[x.id]
    end
    x isa GlobalRef && return record_constant(x)
    x isa QuoteNode && return (true, x.value)
    if x isa Expr
        ref = record_module_access(src, x)
        return ref === nothing ? (false, nothing) : record_constant(ref)
    end
    (x isa SSAValue || x isa SlotNumber || x isa Argument) && return (false, nothing)
    return (true, x)
end

# Does the type or name of a value say everything about it? This includes objects without fields, like `nothing`
record_is_name(@nospecialize(x)) = x isa Type || x isa Module || x isa Function || Base.issingletontype(typeof(x))

# The name of a global and what it stands for. A constant that is data is only marked: its value is in `env`
function record_global(w::RecordWriter, ref::GlobalRef)
    record_put(w, str(record_module(ref.mod), "."))
    record_name(w, ref.name)
    known, value = record_constant(ref)
    if !known
        record_put(w, Base.isdefined(ref.mod, ref.name) ? "=variable" : "=undefined")
    elseif record_is_name(value)
        record_put(w, "=")
        record_value(w, value isa Function ? typeof(value) : value)
    else
        record_put(w, "=constant")
    end
    return nothing
end

function record_code(w::RecordWriter, src::CodeInfo, depth::Int=0)
    record_put(w, str("code nargs=", Int(src.nargs), " isva=", src.isva, " purity=", src.purity, " propagate_inbounds=", src.propagate_inbounds, "\nslots"))
    for s in src.slotnames
        record_put(w, " ")
        record_name(w, s)
    end
    record_put(w, "\n")
    outer = w.src
    w.src = src
    for i = 1:length(src.code)
        record_put(w, str(i, " [", src.ssaflags[i], "] "))
        record_value(w, src.code[i], depth + 1)
        record_put(w, "\n")
    end
    w.src = outer
    return nothing
end

# The fields of the types that appear in the signature and the code, except for those that only appear in fields
function record_layouts(w::RecordWriter)
    names = Core.TypeName[]
    for n in w.seen
        known = false
        for k in names
            known |= k === n
        end
        known || push!(names, n)
    end
    keys, types = String[], Any[]
    for n in names
        T = unwrap_unionall(n.wrapper)::DataType
        (Base.isabstracttype(T) || n === Tuple.name || n === NamedTuple.body.body.name) && continue
        push!(keys, str(record_module(n.module), ".", record_plain_name(n.name)))
        push!(types, T)
    end
    record_sort!(keys, types)
    for T in types
        T = T::DataType
        record_put(w, str("type ", record_module(T.name.module), "."))
        record_name(w, T.name.name)
        if Base.isprimitivetype(T)
            record_put(w, str(" primitive ", Core.sizeof(T), "\n"))
            continue
        end
        record_put(w, Base.ismutabletype(T) ? " mutable" : " struct")
        for i = 1:Base.fieldcount(T)
            record_put(w, isfieldatomic(T, i) ? " @atomic " : Base.ismutabletype(T) && isconst(T, i) ? " const " : " ")
            record_name(w, Base.fieldname(T, i))
            record_put(w, "::")
            record_value(w, Base.fieldtype(T, i))
        end
        record_put(w, "\n")
    end
    return nothing
end

function record_source(m::Method)
    Base.isdefined(m, :generator) && record_error("it is a generated function")
    m.is_for_opaque_closure && record_error("it is an opaque closure")
    Base.isdefined(m, :source) && m.source !== nothing || record_error("it has no Julia source")
    return _uncompressed_ir(m)::CodeInfo
end

# What the fingerprint is computed from
function record_method_text(m::Method)
    w = RecordWriter()
    record_put(w, str(record_module(m.module), "."))
    record_name(w, m.name)
    record_put(w, " ")
    record_type(w, m.sig)
    record_put(w, str("\nnargs=", Int(m.nargs), " isva=", m.isva, " purity=", m.purity, " ccallable=", Base.isdefined(m, :ccallable), "\n"))
    record_code(w, record_source(m))
    record_layouts(w)
    return record_text(w)
end

# FNV-1a. It is meant for changes that nobody thought of, not for an attack
function record_hash(s::String)
    h = 0xcbf29ce484222325
    for i = 1:ncodeunits(s)
        h = (h ⊻ codeunit(s, i)) * 0x00000100000001b3
    end
    return h
end

# A number that depends on everything in the method that the audit relied on, and on nothing else. The values of constants are not in it, see `record_env`.
# Throws if there is no such number
fingerprint(m::Method) = record_hash(record_method_text(m))

function record_file(m::Method)
    s = Base.String(m.file)
    k = 0
    for i = 1:ncodeunits(s)
        c = codeunit(s, i)
        (c == 0x2f || c == 0x5c) && (k = i)     # '/', '\\'
    end
    out = UInt8[]
    for i = (k + 1):ncodeunits(s)
        push!(out, codeunit(s, i))
    end
    return Base.String(out)
end

# How a record names a method that is not its own: "Base.checkbounds|essentials.jl|" and the signature
record_short_key(m::Method) = str(record_module(m.module), ".", record_word(record_plain_name(m.name)))
function record_key(m::Method)
    w = RecordWriter()
    record_put(w, str(record_short_key(m), "|", record_file(m), "|"))
    record_type(w, m.sig)
    return record_text(w)
end

################################
# What needs a reason          #
################################

# Whatever is not listed here needs a line in `unsafe`. The lists have what cannot break memory, whatever the operands are, and what cannot make
# an object with values that its constructor would refuse. They are those of the gate without the entries that have a condition on the operands.
const RECORD_HARMLESS_INTRINSICS = Symbol[
    :add_int, :sub_int, :mul_int, :neg_int, :not_int, :and_int, :or_int, :xor_int, :shl_int, :lshr_int, :ashr_int, :eq_int, :ne_int, :slt_int, :sle_int,
    :ult_int, :ule_int, :flipsign_int, :bswap_int, :ctpop_int, :ctlz_int, :cttz_int, :checked_sadd_int, :checked_uadd_int, :checked_ssub_int,
    :checked_usub_int, :checked_smul_int, :checked_umul_int, :checked_sdiv_int, :checked_udiv_int, :checked_srem_int, :checked_urem_int,
    :add_float, :sub_float, :mul_float, :div_float, :neg_float, :abs_float, :copysign_float, :fma_float, :muladd_float, :max_float, :min_float,
    :eq_float, :ne_float, :lt_float, :le_float, :fpiseq, :ceil_llvm, :floor_llvm, :trunc_llvm, :rint_llvm, :sqrt_llvm]

const RECORD_HARMLESS_HEADS = Symbol[:static_parameter, :leave, :pop_exception, :throw_undef_if_not, :the_exception, :boundscheck, :meta,
    :code_coverage_effect, :isdefined, :copyast, :gc_preserve_begin, :gc_preserve_end]

function record_harmless_function(@nospecialize(f))
    if f isa IntrinsicFunction
        for i = 1:length(RECORD_HARMLESS_INTRINSICS)
            f === getglobal(Core.Intrinsics, RECORD_HARMLESS_INTRINSICS[i]) && return true
        end
        return false
    end
    return f === (===) || f === isa || f === (<:) || f === typeof || f === nfields || f === Core.ifelse || f === typeassert || f === tuple ||
           f === fieldtype || f === Core.apply_type || f === Core.sizeof || f === throw || f === Core.donotdelete || f === Core.compilerbarrier
end

function record_harmless_call(src::CodeInfo, @nospecialize(f), args::Vector{Any})
    n = length(args) - 1
    record_harmless_function(f) && return true
    f === Base.isdefined && return n == 2
    if f === getfield
        # The third one is an order, or if the index is checked
        n == 2 && return true
        n == 3 || return false
        x = args[4]
        x isa SSAValue && (x = src.code[x.id])
        return isexpr(x, :boundscheck) || record_operand(src, x) === (true, true)
    end
    # Who calls what in here is a question for `closed`
    f === Core._apply_iterate && return n >= 2 && record_operand(src, args[2]) === (true, Base.iterate)
    return false
end

# Is `x`, as an operand, a function that needs a reason, or a module, from which anything can be taken?
function record_bad_operand(src::CodeInfo, @nospecialize(x))
    known, value = record_operand(src, x)
    known && value isa Module && return true
    return known && value isa Builtin && !record_harmless_function(value) && !(value === getfield || value === Base.isdefined || value === Core._apply_iterate)
end

function record_needs_reason(src::CodeInfo, @nospecialize(x), inbounds::Bool)
    if x isa GlobalRef
        return !record_constant(x)[1]
    elseif x isa ReturnNode
        return Base.isdefined(x, :val) && (record_bad_operand(src, x.val) || record_needs_reason(src, x.val, false))
    elseif x isa GotoIfNot
        return record_needs_reason(src, x.cond, false)
    elseif x isa EnterNode
        return Base.isdefined(x, :scope)
    elseif !(x isa Expr)
        # An embedded value, or a jump
        return !(x isa SSAValue || x isa SlotNumber || x isa Argument || x isa GotoNode || x isa NewvarNode || x isa QuoteNode || x isa Number || x isa String ||
                 x isa Char || x isa Symbol || x isa Type || x isa Module || x isa Function || x === nothing || x isa LineNumberNode || x isa Tuple)
    elseif x.head === :(=)
        return record_bad_operand(src, x.args[2]) || record_needs_reason(src, x.args[2], inbounds)
    elseif x.head === :call
        ref = record_module_access(src, x)
        ref === nothing || return record_needs_reason(src, ref, false)
        known, f = record_operand(src, x.args[1])
        if known && f isa Builtin
            record_harmless_call(src, f, x.args) || return true
            record_harmless_function(f) && return false
        else
            inbounds && return true
        end
        for i = 2:length(x.args)
            (record_bad_operand(src, x.args[i]) || record_needs_reason(src, x.args[i], false)) && return true
        end
        return record_needs_reason(src, x.args[1], false)
    elseif x.head === :inbounds
        return !(length(x.args) == 1 && (x.args[1] === false || x.args[1] === :pop))
    elseif x.head === :loopinfo
        # The second one is about dependencies in memory
        return !(1 <= length(x.args) <= 2 && x.args[1] === Symbol("julia.simdloop") && (length(x.args) == 1 || x.args[2] === nothing))
    end
    for h in RECORD_HARMLESS_HEADS
        x.head === h && return false
    end
    return true
end

# A statement for the reader: values are replaced by the code that makes them, but not deeper than 4
function record_show(m::Method, src::CodeInfo, @nospecialize(x), depth::Int=0)
    if x isa SSAValue
        s = src.code[x.id]
        (depth < 4 && !(s isa Expr && s.head === :(=))) || return str("%", x.id)
        return record_show(m, src, s, depth + 1)
    elseif x isa SlotNumber
        name = record_plain_name(src.slotnames[x.id])
        return isempty(name) ? str("_", x.id) : name
    elseif x isa GlobalRef
        return record_plain_name(x.name)
    elseif x isa QuoteNode
        x.value isa Symbol && return str(":", record_plain_name(x.value))
        return record_show(m, src, x.value, depth)
    elseif x isa ReturnNode
        return Base.isdefined(x, :val) ? str("return ", record_show(m, src, x.val, depth)) : "unreachable"
    elseif x isa EnterNode
        return Base.isdefined(x, :scope) ? str("try with scope ", record_show(m, src, x.scope, depth)) : "try"
    elseif x isa GotoIfNot
        return str("goto ", x.dest, " if not ", record_show(m, src, x.cond, depth))
    elseif x isa Expr
        args = x.args
        if x.head === :(=)
            return str(record_show(m, src, args[1], depth), " = ", record_show(m, src, args[2], depth))
        elseif x.head === :call
            ref = record_module_access(src, x)
            ref === nothing || return record_plain_name(ref.name)
            known, f = record_operand(src, args[1])
            if known && f === Base.getproperty && length(args) == 3
                name_known, name = record_operand(src, args[3])
                name_known && name isa Symbol && return str(record_show(m, src, args[2], depth), ".", record_plain_name(name))
            end
            return str(record_show(m, src, args[1], depth), record_show_list(m, src, args, 2, length(args), depth))
        elseif x.head === :static_parameter
            sig = m.sig
            for _ = 2:(args[1]::Int)
                sig = (sig::UnionAll).body
            end
            return record_plain_name((sig::UnionAll).var.name)
        elseif x.head === :foreigncall
            return str("ccall ", record_foreign_name(x), record_show_list(m, src, args, 6, 5 + length(args[3]::SimpleVector), depth))
        end
        return str(x.head, record_show_list(m, src, args, 1, length(args), depth))
    end
    w = RecordWriter()
    record_value(w, x)
    return record_text(w)
end
function record_show_list(m::Method, src::CodeInfo, args::Vector{Any}, from::Int, to::Int, depth::Int)
    s = "("
    for i = from:to
        s = str(s, i == from ? "" : ", ", record_show(m, src, args[i], depth))
    end
    return str(s, ")")
end

# The statements of a method for which `unsafe` needs a line. The same text twice if there are two of them
function record_unsafe(m::Method)
    src, out = record_source(m), String[]
    for i = 1:length(src.code)
        inbounds = src.ssaflags[i] & IR_FLAG_INBOUNDS != 0
        record_needs_reason(src, src.code[i], inbounds) || continue
        push!(out, str(inbounds ? "@inbounds " : "", record_show(m, src, src.code[i])))
    end
    return out
end

# The call at the number `n` of a method, as `dead` writes it: the number and the text. "" if there is no call
function record_call(m::Method, n::Int)
    src = record_source(m)
    1 <= n <= length(src.code) || return ""
    s = src.code[n]
    isexpr(s, :(=)) && (s = s.args[2])
    return isexpr(s, :call) ? str(n, ": ", record_show(m, src, s)) : ""
end

const RECORD_PROMISES = Symbol[:consistent, :effect_free, :nothrow, :terminates_globally, :terminates_locally, :notaskstate, :inaccessiblememonly, :noub,
    :noub_if_noinbounds, :consistent_overlay, :nortcall]

function record_promise_names(out::Vector{String}, bits::UInt32, at::String)
    for i = 1:NUM_EFFECTS_OVERRIDES
        bits & (UInt32(1) << (i - 1)) == 0 && continue
        push!(out, str("purity ", i <= length(RECORD_PROMISES) ? RECORD_PROMISES[i] : Base.Symbol("bit", i), at))
    end
    return out
end

# Each promise about effects, of the method and at its statements
function record_promises(m::Method)
    src, out = record_source(m), String[]
    record_promise_names(out, UInt32(m.purity) | UInt32(src.purity), "")
    for i = 1:length(src.code)
        bits = (src.ssaflags[i] >> NUM_IR_FLAGS) & ((UInt32(1) << NUM_EFFECTS_OVERRIDES) - UInt32(1))
        # A `@assume_effects` block marks all its statements, also those without an effect
        s = src.code[i]
        isexpr(s, :(=)) && (s = s.args[2])
        s isa Expr && record_promise_names(out, bits, str(" at ", record_show(m, src, src.code[i])))
    end
    return out
end

# The C function of a `:foreigncall`: "memmove", or for a function of a library the whole first argument as text. What is not known until it runs
# has no name
function record_foreign_name(x::Expr)
    f = x.args[1]
    f isa QuoteNode && (f = f.value)
    parts = isexpr(f, :tuple) ? f.args : f isa Tuple ? Any[Core.getfield(f, i) for i = 1:nfields(f)] : Any[f]
    names = String[]
    for p in parts
        p isa QuoteNode && (p = p.value)
        p isa GlobalRef && (p = p.name)
        p isa Symbol ? push!(names, Base.String(p)) : p isa String ? push!(names, p) : return "?"
    end
    length(names) == 1 && return names[1]
    return length(names) == 2 ? str(x.args[1]) : "?"
end

function record_collect_foreign!(out::Vector{String}, @nospecialize(x))
    if x isa CodeInfo
        for s in x.code
            record_collect_foreign!(out, s)
        end
    elseif x isa Expr
        if x.head === :foreigncall
            name = record_foreign_name(x)
            record_has(out, name) || push!(out, name)
        end
        for a in x.args
            record_collect_foreign!(out, a)
        end
    end
    return out
end
record_foreign(m::Method) = record_collect_foreign!(String[], record_source(m))

function record_has(xs::Vector{String}, x::String)
    for y in xs
        x == y && return true
    end
    return false
end

# The constants that are data, with their values
function record_collect_env!(out::Vector{Pair{String,UInt64}}, src::CodeInfo, @nospecialize(x))
    if x isa CodeInfo
        for s in x.code
            record_collect_env!(out, x, s)
        end
    elseif x isa Expr
        for a in x.args
            record_collect_env!(out, src, a)
        end
        ref = record_module_access(src, x)
        ref === nothing || record_collect_env!(out, src, ref)
    elseif x isa ReturnNode
        Base.isdefined(x, :val) && record_collect_env!(out, src, x.val)
    elseif x isa GotoIfNot
        record_collect_env!(out, src, x.cond)
    elseif x isa EnterNode
        Base.isdefined(x, :scope) && record_collect_env!(out, src, x.scope)
    elseif x isa GlobalRef
        known, value = record_constant(x)
        known && !record_is_name(value) || return out
        name = str(record_module(x.mod), ".", record_word(record_plain_name(x.name)))
        w = RecordWriter()
        record_value(w, value)
        h = record_hash(record_text(w))
        for p in out
            # two constants with a name that lowering made
            p.first == name && p.second != h && record_error(str("two constants are called ", name))
            p.first == name && return out
        end
        push!(out, Pair{String,UInt64}(name, h))
    end
    return out
end
record_collect_env!(out::Vector{Pair{String,UInt64}}, m::Method) = (src = record_source(m); record_collect_env!(out, src, src))
record_env(m::Method) = record_collect_env!(Pair{String,UInt64}[], m)

# Must a method that a row reaches be mentioned in `needs`, or have a record of its own?
record_not_plain(m::Method) = !isempty(record_unsafe(m)) || !isempty(record_promises(m))

################
# Reading      #
################

struct Record
    kind::Symbol                # :audit, :maker or :needs
    args::IdDict{Symbol,Any}    # the code of each argument
end

const RECORD_KEYS = IdDict{Symbol,Vector{Symbol}}(
    :audit => Symbol[:id, :stage, :mod, :name, :file, :line, :types, :lowering, :modes, :ret, :premises, :claim, :visible, :after_throw, :unsafe, :promises,
                     :needs, :foreign, :listed, :dead, :inv, :fp, :below, :env, :tests, :by, :second],
    :maker => Symbol[:id, :stage, :mod, :name, :file, :line, :types, :makes, :invariant, :fp, :by, :second],
    :needs => Symbol[:mod, :name, :file, :line, :types, :text])
# These can be left out, which means that there are none. Anything that is missing without a good reason is found later, as they are compared with the code
const RECORD_OPTIONAL = Symbol[:premises, :unsafe, :promises, :needs, :foreign, :listed, :dead, :inv, :below, :env]

# Reads a file of records. It is Julia code that only calls `audit(; ...)`, `maker(; ...)` and `needs(; ...)`. Nothing is evaluated here. Throws
# if the file has something else in it
read_records(path::String) = parse_records(Base.read(path, String))
function parse_records(text::String)
    top = Base.Meta.parseall(text)
    records = Any[]
    for ex in top.args
        ex isa LineNumberNode && continue
        push!(records, record_from_expr(ex))
    end
    return records
end

function record_from_expr(@nospecialize(ex))
    isexpr(ex, :call) && ex.args[1] isa Symbol && haskey(RECORD_KEYS, ex.args[1]) || throw(ArgumentError("a file of audit records can only have calls of `audit`, `maker` and `needs`"))
    r = Record(ex.args[1], IdDict{Symbol,Any}())
    for i = 2:length(ex.args)
        a = ex.args[i]
        if isexpr(a, :parameters)
            for b in a.args
                record_add_arg!(r, b)
            end
        else
            record_add_arg!(r, a)
        end
    end
    return r
end
function record_add_arg!(r::Record, @nospecialize(a))
    isexpr(a, :kw) && length(a.args) == 2 && a.args[1] isa Symbol || throw(ArgumentError("an audit record can only have arguments with a name"))
    haskey(r.args, a.args[1]) && throw(ArgumentError(str("an audit record has `", a.args[1], "` twice")))
    r.args[a.args[1]] = a.args[2]
    return nothing
end

# The value of literals, tuples and pairs
function record_literal(@nospecialize(ex))
    (ex isa Int || ex isa UInt64 || ex isa String) && return ex
    ex isa QuoteNode && ex.value isa Symbol && return ex.value
    if isexpr(ex, :tuple)
        return Core.tuple(Any[record_literal(a) for a in ex.args]...)
    elseif isexpr(ex, :call) && length(ex.args) == 3 && ex.args[1] === :(=>)
        return Pair{Any,Any}(record_literal(ex.args[2]), record_literal(ex.args[3]))
    end
    record_error(str("`", ex, "` is not a literal"))
end

# The type that `types` says. Names are those that are visible in Base, and must be constants
function record_eval_type(@nospecialize(ex), vars::Vector{TypeVar}=TypeVar[])
    if ex isa Symbol
        for i = length(vars):-1:1
            vars[i].name === ex && return vars[i]
        end
        return record_lookup(Base, ex)
    elseif ex isa Int || ex isa Bool
        return ex
    elseif ex isa QuoteNode && ex.value isa Symbol
        return ex.value
    elseif isexpr(ex, :.) && length(ex.args) == 2 && ex.args[2] isa QuoteNode && ex.args[2].value isa Symbol
        mod = record_eval_type(ex.args[1], vars)
        mod isa Module || record_error(str("`", ex.args[1], "` is not a module"))
        return record_lookup(mod, ex.args[2].value)
    elseif isexpr(ex, :curly)
        return Core.apply_type(Any[record_eval_type(a, vars) for a in ex.args]...)
    elseif isexpr(ex, :tuple)
        return Core.tuple(Any[record_eval_type(a, vars) for a in ex.args]...)
    elseif isexpr(ex, :call) && length(ex.args) == 2 && ex.args[1] === :typeof
        return typeof(record_eval_type(ex.args[2], vars))
    elseif isexpr(ex, :where)
        inner, first_new = copy(vars), length(vars) + 1
        for i = 2:length(ex.args)
            push!(inner, record_eval_var(ex.args[i], inner))
        end
        t = record_eval_type(ex.args[1], inner)
        for i = length(inner):-1:first_new
            t = UnionAll(inner[i], t)
        end
        return t
    end
    record_error(str("`", ex, "` is not allowed in a type"))
end
function record_eval_var(@nospecialize(ex), vars::Vector{TypeVar})
    ex isa Symbol && return TypeVar(ex)
    if length(ex isa Expr ? ex.args : Any[]) == 2 && ex.args[1] isa Symbol
        ex.head === :<: && return TypeVar(ex.args[1], record_eval_type(ex.args[2], vars))
        ex.head === :>: && return TypeVar(ex.args[1], record_eval_type(ex.args[2], vars), Any)
    end
    record_error(str("`", ex, "` is not a type variable"))
end
function record_lookup(mod::Module, name::Symbol)
    known, value = record_constant(GlobalRef(mod, name))
    known || record_error(str("`", name, "` is not a constant in ", record_module(mod)))
    return value
end

#####################
# Finding methods   #
#####################

# The methods of Base and Core
struct RecordIndex
    world::UInt
    all::Vector{Method}
    bykey::IdDict{String,Vector{Method}}    # by the part of the key before the first `|`
    keys::IdDict{Method,String}
end
function RecordIndex(world::UInt)
    x = RecordIndex(world, Method[], IdDict{String,Vector{Method}}(), IdDict{Method,String}())
    visit(Core.methodtable) do m
        if m isa Method
            root = moduleroot(m.module)
            if root === Base || root === Core
                push!(x.all, m)
                push!(get!(() -> Method[], x.bykey, record_short_key(m)), m)
            end
        end
        true
    end
    return x
end

# Methods that were replaced or deleted stay in the method table
function record_alive(x::RecordIndex, m::Method)
    match = _findsup(m.sig, nothing, x.world)[1]
    return match !== nothing && match.method === m
end

function record_find(x::RecordIndex, key::String)
    out = Method[]
    k = 1
    while k <= ncodeunits(key) && codeunit(key, k) != 0x7c      # '|'
        k += 1
    end
    head = UInt8[]
    for i = 1:(k - 1)
        push!(head, codeunit(key, i))
    end
    for m in get(x.bykey, Base.String(head), Method[])
        full = get(x.keys, m, "")
        isempty(full) && (full = x.keys[m] = record_key(m))
        full == key && record_alive(x, m) && push!(out, m)
    end
    length(out) == 1 || record_error(str(length(out), " methods for `", key, "`"))
    return out[1]
end

# The methods to which a record can refer, before the fingerprint is looked at
function record_candidates(x::RecordIndex, mod::Symbol, name::Symbol, file::String, @nospecialize(types::Type))
    out = Method[]
    for m in x.all
        m.name === name && nameof(m.module) === mod && record_file(m) == file && types <: m.sig && record_alive(x, m) && push!(out, m)
    end
    return out
end

##############
# The table  #
##############

mutable struct RecordState
    const record::Record
    const id::Int
    const names::Vector{Method}     # `record_candidates`
    below::Vector{Method}
    needs::Vector{Method}
    item::Union{Nothing,Row,Maker,Need}
    failed::String                  # the reason, or ""
end

function record_get(r::Record, key::Symbol)
    ex = get(r.args, key, nothing)
    ex === nothing || return record_literal(ex)
    for k in RECORD_OPTIONAL
        k === key && return ()
    end
    record_error(str("`", key, "` is missing"))
end
function record_string(r::Record, key::Symbol)
    s = record_get(r, key)
    s isa String && record_filled(s) || record_error(str("`", key, "` is not filled in"))
    return s
end
# The tool writes TODO where a person has to write
function record_filled(s::String)
    i = 1
    while i <= ncodeunits(s) && codeunit(s, i) <= 0x20
        i += 1
    end
    i <= ncodeunits(s) || return false
    return !(i + 3 <= ncodeunits(s) && codeunit(s, i) == 0x54 && codeunit(s, i + 1) == 0x4f && codeunit(s, i + 2) == 0x44 && codeunit(s, i + 3) == 0x4f)
end

# The keys of a list `"key" => "reason"`, all with a reason
function record_reasons(r::Record, key::Symbol)
    list = record_get(r, key)
    list isa Tuple || record_error(str("`", key, "` is not a tuple"))
    out = String[]
    for i = 1:nfields(list)
        p = Core.getfield(list, i)
        p isa Pair && p.first isa String && p.second isa String || record_error(str("`", key, "` can only have pairs of strings"))
        record_filled(p.second) || record_error(str("`", key, "` has no reason for `", p.first, "`"))
        push!(out, p.first)
    end
    return out
end
function record_hashes(r::Record, key::Symbol)
    list = record_get(r, key)
    list isa Tuple || record_error(str("`", key, "` is not a tuple"))
    out = Pair{String,UInt64}[]
    for i = 1:nfields(list)
        p = Core.getfield(list, i)
        p isa Pair && p.first isa String && p.second isa UInt64 || record_error(str("`", key, "` can only have pairs of a string and a fingerprint"))
        for q in out
            q.first == p.first && record_error(str("`", key, "` has `", p.first, "` twice"))
        end
        push!(out, Pair{String,UInt64}(p.first, p.second))
    end
    return out
end

# The calls that are never reached for the types of the record: `"12: f(x)" => ("reason", "reason")`. The second reader has to find out for themselves why this
# is true, so there are two reasons. The number belongs to the code with the fingerprint `fp`, and the text shows that the right one is meant
function record_dead(r::Record, m::Method, @nospecialize(types))
    list, out = record_get(r, :dead), Int[]
    list isa Tuple || record_error("`dead` is not a tuple")
    nfields(list) == 0 || is_exact_call(types) || record_error("`dead` is only possible if `types` is the type of one call, without variables or abstract types")
    for i = 1:nfields(list)
        p = Core.getfield(list, i)
        p isa Pair && p.first isa String || record_error("`dead` can only have pairs of a call and two reasons")
        why = p.second
        why isa Tuple{String,String} || record_error(str("`dead` does not have two reasons for `", p.first, "`"))
        record_filled(why[1]) && record_filled(why[2]) || record_error(str("`dead` has no reason of each reader for `", p.first, "`"))
        why[1] == why[2] && record_error(str("`dead` has the same reason twice for `", p.first, "`"))
        n = record_leading_number(p.first)
        line = record_call(m, n)
        !isempty(line) && line == p.first || record_error(str("`dead` has a line that fits to nothing: `", p.first, "`"))
        for k in out
            k == n && record_error(str("`dead` has `", p.first, "` twice"))
        end
        push!(out, n)
    end
    return out
end
function record_leading_number(s::String)
    n = 0
    for i = 1:min(ncodeunits(s), 9)
        c = codeunit(s, i)
        0x30 <= c <= 0x39 || return n
        n = 10n + Int(c - 0x30)
    end
    return 0
end

# Are these the same, each as often?
function record_compare(key::Symbol, has::Vector{String}, wants::Vector{String})
    a, b = record_sort!(copy(has)), record_sort!(copy(wants))
    i = j = 1
    while i <= length(a) || j <= length(b)
        if i <= length(a) && j <= length(b) && a[i] == b[j]
            i += 1
            j += 1
        elseif j > length(b) || (i <= length(a) && isless(a[i], b[j]))
            record_error(str("`", key, "` has a line that fits to nothing: `", a[i], "`"))
        else
            record_error(str("`", key, "` has no line for `", b[j], "`"))
        end
    end
    return nothing
end

record_prefix(m::Method) = str(record_short_key(m), "|", record_file(m), ": ")

# What `unsafe`, `promises`, `foreign` and `env` of a record have to be. The tool uses this too
struct RecordWants
    unsafe::Vector{String}
    promises::Vector{String}
    foreign::Vector{String}
    env::Vector{Pair{String,UInt64}}
end
function record_wants(root::Method, below::Vector{Method}, needs::Vector{Method})
    w = RecordWants(record_unsafe(root), record_promises(root), record_foreign(root), record_env(root))
    for m in below
        for name in record_foreign(m)
            record_has(w.foreign, name) || push!(w.foreign, name)
        end
        record_collect_env!(w.env, m)
    end
    for m in needs
        for s in record_unsafe(m)
            push!(w.unsafe, str(record_prefix(m), s))
        end
        for s in record_promises(m)
            push!(w.promises, str(record_prefix(m), s))
        end
    end
    return w
end

# The largest number of operands after the called object, with varargs as one
function record_operands(@nospecialize(t))
    t isa UnionAll && return record_operands(t.body)
    t isa Union && return max(record_operands(t.a), record_operands(t.b))
    t isa DataType && t.name === Tuple.name && length(t.parameters) >= 1 || record_error("`types` is not the type of a call")
    return length(t.parameters) - 1
end

function record_types(r::Record)
    haskey(r.args, :types) || record_error("`types` is missing")
    types = record_eval_type(r.args[:types])
    types isa Type && types <: Tuple && types !== Union{} || record_error("`types` is not the type of a call")
    record_operands(types)
    return types
end

# Everything about one record that does not depend on other records
function record_check!(st::RecordState, x::RecordIndex)
    r = st.record
    for (k, _) in r.args
        known = false
        for want in RECORD_KEYS[r.kind]
            known |= k === want
        end
        known || record_error(str("`", k, "` is unknown"))
    end
    mod, name, file, line = record_get(r, :mod), record_get(r, :name), record_get(r, :file), record_get(r, :line)
    mod isa Symbol && name isa Symbol && file isa String && line isa Int || record_error("the place of the method is not given")
    types = record_types(r)
    append!(st.names, record_candidates(x, mod, name, file, types))
    if r.kind === :needs
        length(st.names) == 1 || record_error(str(length(st.names), " methods fit"))
        st.item = Need(st.names[1], record_string(r, :text))
        return nothing
    end
    stage, fp = record_get(r, :stage), record_get(r, :fp)
    stage isa Int && stage >= 1 && fp isa UInt64 || record_error("`stage` or `fp` has a wrong type")
    record_string(r, :by) == record_string(r, :second) && record_error("the second reader is the first one")
    roots = Method[]
    for m in st.names
        fingerprint(m) === fp && push!(roots, m)
    end
    length(roots) == 1 || record_error(str(length(roots), " methods with this fingerprint, of ", length(st.names), " that fit"))
    m = roots[1]
    st.item = r.kind === :maker ? record_maker(r, st.id, m, types) : record_row(st, m, types, x)
    return nothing
end

function record_maker(r::Record, id::Int, m::Method, @nospecialize(types::Type))
    makes = record_get(r, :makes)
    makes isa Symbol || record_error("`makes` is not a name")
    T = record_lookup(m.module, makes)
    T isa Type && unwrap_unionall(T) isa DataType || record_error("`makes` is not a type")
    return Maker(id, m, types, unwrap_unionall(T).name, record_string(r, :invariant))
end

const RECORD_LISTED = Symbol[:invoke, :invokelatest, :modifyfield!, :finalizer, :_task, :opaque_closure, :_apply_iterate, :dynamic]

function record_row(st::RecordState, m::Method, @nospecialize(types::Type), x::RecordIndex)
    r = st.record
    record_string(r, :claim); record_string(r, :visible); record_string(r, :after_throw)
    record_get(r, :tests) isa Symbol || record_error("`tests` is not a name")
    inv = record_get(r, :inv)
    inv isa Tuple || record_error("`inv` is not a tuple")
    for i = 1:nfields(inv)
        Core.getfield(inv, i) isa Symbol || record_error("`inv` can only have names")
    end
    for p in record_hashes(r, :below)
        b = record_find(x, p.first)
        b === m && record_error("`below` has the method itself")
        fingerprint(b) === p.second || record_error(str("the code of `", p.first, "` has changed"))
        push!(st.below, b)
    end
    for key in record_reasons(r, :needs)
        n = record_find(x, key)
        record_position(st.below, n) == 0 && record_error(str("`", key, "` is in `needs`, but not in `below`"))
        record_position(st.needs, n) == 0 || record_error(str("`needs` has `", key, "` twice"))
        push!(st.needs, n)
    end
    # Everything that needs a reason has one, and there is none for something else
    wants = record_wants(m, st.below, st.needs)
    record_compare(:unsafe, record_reasons(r, :unsafe), wants.unsafe)
    record_compare(:promises, record_reasons(r, :promises), wants.promises)
    record_has(wants.foreign, "?") && record_error("it calls a C function that is not known until it runs")
    foreign = record_reasons(r, :foreign)
    record_compare(:foreign, foreign, wants.foreign)
    env = record_hashes(r, :env)
    names, want_names = String[], String[]
    for p in env
        push!(names, p.first)
        for q in wants.env
            p.first == q.first && p.second !== q.second && record_error(str("the value of `", p.first, "` has changed"))
        end
    end
    for q in wants.env
        push!(want_names, q.first)
    end
    record_compare(:env, names, want_names)
    listed = Tuple{Method,Symbol}[]
    for key in record_reasons(r, :listed)
        push!(listed, record_listed(key, m, st.below, x))
    end
    lowering, modes, ret = record_lowering(record_get(r, :lowering)), record_get(r, :modes), record_get(r, :ret)
    modes isa Tuple || record_error("`modes` is not a tuple")
    n = record_operands(types)
    # An operand without a mode takes the last one, which is only meant for varargs
    min(n, Int(m.nargs) - 1) <= length(modes) <= n || record_error(str("`modes` has ", length(modes), " modes for ", n, " arguments"))
    premises = Tuple{UInt8,Int}[]
    list = record_get(r, :premises)
    list isa Tuple || record_error("`premises` is not a tuple")
    for i = 1:nfields(list)
        p = Core.getfield(list, i)
        p isa Tuple && nfields(p) == 2 && Core.getfield(p, 1) isa Symbol && Core.getfield(p, 2) isa Int && 0 <= Core.getfield(p, 2) <= n || record_error("`premises` can only have pairs of a name and an argument")
        push!(premises, (record_premise(Core.getfield(p, 1)), Core.getfield(p, 2)))
    end
    dead = record_dead(r, m, types)
    row = mkrow(st.id, m, types, lowering, modes, ret; premises, below=st.below, needs=st.needs, foreign=Tuple{String,Bool}[(f, false) for f in foreign], listed, dead)
    static = row.ret == RET_STATIC || row.ret == RET_NONE
    lowering === L_READ && !static && record_error("a row that only reads has to have the result `:static` or `:none`")
    lowering === L_RELEASE && row.ret != RET_NONE && record_error("a row that releases has to have the result `:none`")
    lowering === L_MOVE && !(modes === (:move,) && row.ret == RET_NEW) && record_error("a row that moves has one argument with `:move`, and the result `:new`")
    return row
end

function record_position(ms::Vector{Method}, m::Method)
    for i = 1:length(ms)
        ms[i] === m && return i
    end
    return 0
end

record_lowering(@nospecialize(x)) = x === :call ? L_CALL : x === :read ? L_READ : x === :release ? L_RELEASE : x === :move ? L_MOVE : record_error("`lowering` is unknown")
record_premise(x::Symbol) = x === :any_bits ? P_ANY_BITS : x === :in_handler ? P_IN_HANDLER : x === :length ? P_LENGTH : x === :state ? P_STATE :
    record_error(str("the premise `", x, "` is unknown"))

# "invoke" in the method itself, or "invoke in " and the key of a method in `below`
function record_listed(key::String, root::Method, below::Vector{Method}, x::RecordIndex)
    for what in RECORD_LISTED
        key == Base.String(what) && return (root, what)
        for m in below
            key == str(what, " in ", record_key(m)) && return (m, what)
        end
    end
    record_error(str("`listed` has a line that fits to nothing: `", key, "`"))
end

# What depends on other records. Returns the reason to leave this one out, or ""
function record_cross(st::RecordState, all::Vector{RecordState})
    item = st.item
    for other in all
        other === st && continue
        st.record.kind === :needs || other.record.kind === :needs || st.id != other.id || return "the id is not unique"
        b = other.item
        if !(item isa Need) && !(b isa Need) && b !== nothing && item.method === b.method
            typeof(item) === typeof(b) || return str("record ", other.id, " is for the same method")
            typeintersect(item.types, b.types) === Union{} || return str("it overlaps with record ", other.id)
        end
    end
    item isa Row || return ""
    for m in st.below
        covered = record_position(st.needs, m) != 0
        for other in all
            other.record.kind === :audit && record_position(other.names, m) != 0 && !isempty(other.failed) && return str("record ", other.id, ", on which it relies, makes no row")
            b = other.item
            # A record for some of the types is not enough: nobody would have looked at the others
            covered |= isempty(other.failed) && (b isa Row || b isa Maker) && b.method === m && m.sig <: b.types
        end
        covered || record_not_plain(m) && return str("`", record_key(m), "` needs a reason: it is neither in `needs`, nor has a record for all its types")
    end
    return ""
end

# The rows and makers of the records that are complete, and fit to exactly one method with the right fingerprint. All others are left
# out. `why`, if it is given, gets a pair of the id and the reason for each of those. (The id is 0 for `needs(...)`.)
function row_table(records::Vector{Any}, world::UInt, why::Vector{Any}=Any[])
    return Core.invoke_in_world(world, record_table, records, world, why)::RowTable
end

function record_table(records::Vector{Any}, world::UInt, why::Vector{Any})
    states = RecordState[]
    isempty(records) && return RowTable()
    x = RecordIndex(world)
    for r in records
        r isa Record || (push!(why, Pair{Any,Any}(0, "not a record")); continue)
        id = 0
        try
            v = r.kind === :needs ? 0 : record_get(r, :id)
            v isa Int && (id = v)
        catch e
            e isa InterruptException && rethrow()
        end
        st = RecordState(r, id, Method[], Method[], Method[], nothing, "")
        push!(states, st)
        if r.kind !== :needs && !(0 < id <= typemax(Int32))
            st.failed = "`id` is not a positive number"
            continue
        end
        try
            record_check!(st, x)
        catch e
            e isa InterruptException && rethrow()
            st.failed = e isa ErrorException || e isa ArgumentError ? str(e.msg) : str("an error: ", typeof(e))
        end
    end
    # Leave out records until nothing changes. One that is left out can only make others invalid
    changed = true
    while changed
        changed = false
        reasons = String[isempty(st.failed) ? record_cross(st, states) : st.failed for st in states]
        for i = 1:length(states)
            states[i].failed == reasons[i] && continue
            states[i].failed = reasons[i]
            changed = true
        end
    end
    rows, makers, needs = Row[], Maker[], Need[]
    for st in states
        item = st.item
        if !isempty(st.failed)
            push!(why, Pair{Any,Any}(st.id, st.record.kind === :needs ? str("needs ", get(st.record.args, :name, "?"), ": ", st.failed) : st.failed))
        elseif item isa Row
            push!(rows, item)
        elseif item isa Maker
            push!(makers, item)
        elseif item isa Need
            push!(needs, item)
        end
    end
    return RowTable(rows, makers, needs)
end

# This file is a part of Julia. License is MIT: https://julialang.org/license

# Ownership inference, borrow checking and insertion of drops.
#
# The contract is `doc/src/devdocs/borrowck.md`; the exported text format is documented in
# `borrowck_format.md` next to this file. In short:
#
#   bck_extract       IRCode -> abstract operations (alloc/copy/load/store/call/use/escape/phi/ret)
#   bck_solve!        loans L, contents C, direct points-to D/Cd, buffers B, escapes Esc
#   bck_summarize     what callers may assume about the arguments and the result
#   bck_place_drops!  where each owned object dies
#   bck_check_drops   an independent validator that every drop must pass before it is inserted
#   bck_strict        the additional user-facing rules of `@borrowck`
#
# Anything the extraction does not recognise escapes all its reference-carrying operands and has
# an unknown result, so imprecision is a leak and never a use after free.

############
# switches #
############

# Run the analysis (and cache summaries) at the end of optimization.
const BORROWCK_ANALYSIS = RefValue{Bool}(true)
# Insert the drops. Off while bootstrapping, and with a runtime that has no `jl_own_drop`.
const BORROWCK_INSERT = RefValue{Bool}(false)
# Throw if the independent validator rejects a drop, instead of silently not inserting it.
const BORROWCK_DEBUG = RefValue{Bool}(false)
# Allow a function to rearrange what is stored directly in an argument, `a.x = g(a.y)`, without
# `a` escaping. This is needed for e.g. `push!` not to leak every array that it grows. It is
# off by default, because Amendment 1 of the contract says that such a store escapes; `Callee.write`
# in the formal semantics does permit it. See `bck_selfstores!`.
const BORROWCK_SELF_STORE = RefValue{Bool}(false)

borrowck_insert_drops!(on::Bool) = (BORROWCK_INSERT[] = on; nothing)

#############
# summaries #
#############

# per argument
const S_ESC   = 0x01 # escapes on some normally returning path
const S_RET   = 0x02 # the result may alias it, or contain references into its graph
const S_EXT   = 0x04 # writes_ext: a reference that is not fresh may be stored into its graph
const S_TAINT = 0x08 # a memory-typed field may be overwritten with memory that is not fresh
const S_MUT   = 0x10 # some reference may be stored into its graph
const S_MOVE  = 0x20 # annotated `:move`: the caller loses ownership
# result
const R_FRESH = 0x01 # a new, uniquely owned object
const R_EXT   = 0x02 # the result may be, or contain, an external object
const R_TAINT = 0x04 # its directly referenced buffers may be shared

"""
    BorrowSummary

The interprocedural facts about a method body, cached in the `analysis_results` of its
`CodeInstance`. A missing summary means that everything escapes.
"""
struct BorrowSummary
    args::Vector{UInt8} # `S_*` bits
    res::UInt8          # `R_*` bits
end

bck_summary_arg(s::BorrowSummary, i::Int) =
    isempty(s.args) ? S_ESC : s.args[i > length(s.args) ? length(s.args) : i]

function bck_cached_summary(ci::Union{CodeInstance,InferenceResult})
    s = traverse_analysis_results(ci) do @nospecialize result
        return result isa BorrowSummary ? result : nothing
    end
    return s isa BorrowSummary ? s : nothing
end

######################
# foreign signatures #
######################

struct ForeignSig
    name::Symbol
    args::Vector{UInt8} # `S_*` bits, 0x00 is a plain borrow
    res::UInt8          # `R_*` bits
    flow::Tuple{Int,Int} # (src, dst): references are copied from the contents of src to those of dst
    why::String
end

"""
    FOREIGN_SIGS

The trusted ownership signatures of C functions. A `foreigncall` has no body to check, so every entry
is an axiom and needs a justification from the C source. This is the only such table.

Functions that are not listed get these defaults:
- An argument passed as an object (`Any` and other boxed types) escapes.
- An argument passed as a raw pointer is borrowed for the duration of the call and may be written
  through (`S_EXT | S_TAINT | S_MUT`), if `bck_points_to_refs` finds that it points to memory without
  references. This is the existing rule for `ccall`: C code may not keep a pointer to Julia memory unless
  the Julia side keeps the object alive.
- What any other raw pointer points into escapes. The function can copy the references that it finds there,
  or call back into Julia code that stores them somewhere, which is perfectly valid with a collector.
- The result is external, and may alias every raw pointer argument.
"""
const FOREIGN_SIGS = ForeignSig[
    ForeignSig(:jl_alloc_string, UInt8[0x00], R_FRESH, (0, 0),
        "array.c: jl_gc_alloc of a new String. For length 0 it returns the immortal jl_an_empty_string, which the runtime must refuse to free."),
    ForeignSig(:jl_pchar_to_string, UInt8[0x00, 0x00], R_FRESH, (0, 0),
        "array.c: jl_alloc_string followed by memcpy from the pointer."),
    ForeignSig(:jl_cstr_to_string, UInt8[0x00], R_FRESH, (0, 0),
        "array.c: jl_pchar_to_string(str, strlen(str))."),
    ForeignSig(:jl_alloc_genericmemory, UInt8[0x00, 0x00], R_FRESH, (0, 0),
        "genericmemory.c: allocates; the type argument is only read. For length 0 it returns the immortal instance of the type, which the runtime must refuse to free."),
    ForeignSig(:jl_genericmemory_to_string, UInt8[S_RET, 0x00], 0x00, (0, 0),
        "genericmemory.c: returns either a copy or the String that owns the memory (JL_GENERICMEMORY_STRINGOWNED), i.e. an alias of the argument."),
    ForeignSig(:jl_string_to_genericmemory, UInt8[S_RET], 0x00, (0, 0),
        "genericmemory.c: a new header whose data pointer and owner are the argument."),
    ForeignSig(:jl_genericmemory_owner, UInt8[S_RET], 0x00, (0, 0),
        "genericmemory.c: returns the argument or its owner."),
    ForeignSig(:jl_genericmemory_copyto, UInt8[S_MUT, S_MUT, 0x00, 0x00, 0x00], 0x00, (3, 1),
        "genericmemory.c: memmove_refs of the elements of src to dest; nothing is retained. Neither buffer is freed or replaced."),
    ForeignSig(:jl_string_ptr, UInt8[S_RET], 0x00, (0, 0),
        "runtime_ccall/julia.h: address of the data of the argument."),
    ForeignSig(:jl_value_ptr, UInt8[S_RET], 0x00, (0, 0),
        "codegen intrinsic: address of the argument."),
    ForeignSig(:jl_symbol_name, UInt8[0x00], R_EXT, (0, 0),
        "jlapi/ast.c: address of the name of a Symbol, which is immortal."),
    ForeignSig(:jl_object_id, UInt8[0x00], 0x00, (0, 0),
        "builtins.c: hashes the argument recursively, or its address; retains nothing."),
    ForeignSig(:jl_ptr_to_array_1d, UInt8[0x00, S_RET, 0x00, 0x00], R_EXT, (0, 0),
        "array.c: a new Array on the memory behind the pointer; the type is only read."),
    ForeignSig(:jl_ptr_to_array, UInt8[0x00, S_RET, 0x00, 0x00], R_EXT, (0, 0),
        "array.c: as jl_ptr_to_array_1d; the dimensions tuple is copied."),
    ForeignSig(:jl_ptr_to_genericmemory, UInt8[0x00, S_RET, 0x00, 0x00], R_EXT, (0, 0),
        "genericmemory.c: a new Memory header on the memory behind the pointer."),
    ForeignSig(:memcpy, UInt8[S_RET | S_MUT, 0x00, 0x00], 0x00, (2, 1),
        "C standard. The bytes can be references, as in unsafe_copyto!(::Ptr{Any}, ::Ptr{Any}, n)."),
    ForeignSig(:memmove, UInt8[S_RET | S_MUT, 0x00, 0x00], 0x00, (2, 1),
        "C standard; see memcpy."),
    ForeignSig(:memset, UInt8[S_RET, 0x00, 0x00], 0x00, (0, 0),
        "C standard; writes bytes only."),
    ForeignSig(:memcmp, UInt8[0x00, 0x00, 0x00], 0x00, (0, 0),
        "C standard; reads only."),
    ForeignSig(:memchr, UInt8[S_RET, 0x00, 0x00], 0x00, (0, 0),
        "C standard; returns a pointer into the first argument."),
    ForeignSig(:strlen, UInt8[0x00], 0x00, (0, 0),
        "C standard; reads only."),
]

function foreign_sig(name::Symbol)
    for sig in FOREIGN_SIGS
        sig.name === name && return sig
    end
    return nothing
end

##############
# type facts #
##############

# May a value of type `t` hold a tracked reference: a heap object, or a raw pointer into one?
# Raw pointers count, so that e.g. `unsafe_pointer_to_objref(pointer_from_objref(x))` stays an
# alias of `x`.
function bck_holds_ref(@nospecialize(t))
    t === Union{} && return false
    t === Symbol && return false
    if isa(t, Union)
        return bck_holds_ref(t.a) || bck_holds_ref(t.b)
    end
    isa(t, DataType) || return true
    isconcretetype(t) || return true
    t <: Ptr && return true
    isprimitivetype(t) && return false
    ismutabletype(t) && return true
    datatype_pointerfree(t) || return true
    for ft in datatype_fieldtypes(t)
        bck_holds_ref(ft) && return true
    end
    return false
end

is_genericmemory_type(@nospecialize t) = isa(t, DataType) && t.name === GenericMemory.body.body.body.name
is_genericmemoryref_type(@nospecialize t) = isa(t, DataType) && t.name === GenericMemoryRef.body.body.body.name

# May a value of type `t` directly be, or directly contain, a reference to a `Memory` buffer? (A
# reference to a mutable object that has such a field does not count.)
function bck_holds_buf(@nospecialize(t))
    if isa(t, Union)
        return bck_holds_buf(t.a) || bck_holds_buf(t.b)
    end
    t === Union{} && return false
    isa(t, DataType) || return true
    is_genericmemory_type(t) && return true
    isconcretetype(t) || return GenericMemory <: t || t <: GenericMemory || !(isabstracttype(t) && t <: Number)
    (ismutabletype(t) || isprimitivetype(t)) && return false
    datatype_pointerfree(t) && return false
    for ft in datatype_fieldtypes(t)
        bck_field_holds_buf(ft) && return true
    end
    return false
end

# Only follows immutable types that are stored inline, so that this ends for recursive types.
function bck_field_holds_buf(@nospecialize(ft))
    if isa(ft, Union)
        return bck_field_holds_buf(ft.a) || bck_field_holds_buf(ft.b)
    end
    if isa(ft, DataType) && isconcretetype(ft) && !ismutabletype(ft) && !isprimitivetype(ft) &&
            !issingletontype(ft) && !allocatedinline(ft)
        return true # an immutable in a box of its own
    end
    return bck_holds_buf(ft)
end

# Can an object of the concrete type `t`, or something below it, be a buffer?
bck_may_reach_buf(@nospecialize(t)) = !(t === String || (isa(t, DataType) && isconcretetype(t) &&
    !is_genericmemory_type(t) && datatype_pointerfree(t)))

# Does the runtime know how to free an object of exactly this type, and is it ours to free?
function bck_droppable(@nospecialize(t))
    t === String && return true
    isa(t, DataType) && isconcretetype(t) && ismutabletype(t) || return false
    is_genericmemory_type(t) && return t.parameters[3] === Core.CPU
    isdefined(t, :instance) && return false
    datatype_layoutsize(t) == 0 && return false
    if t.name.module === Core
        # Task, Module, Method, WeakRef, SimpleVector, ... have identity or finalization in the runtime
        return t <: Array || t === Core.Box
    end
    return true
end

# Fields that a deep drop would look at.
function bck_has_buf_field(@nospecialize(t))
    (isa(t, DataType) && isconcretetype(t)) || return false
    (t === String || is_genericmemory_type(t)) && return false
    for ft in datatype_fieldtypes(t)
        bck_holds_buf(ft) && return true
    end
    return false
end

##############
# bit matrix #
##############

struct BitRows
    data::Vector{UInt64}
    w::Int
end
function BitRows(rows::Int, bits::Int)
    w = (bits + 63) >> 6
    data = Vector{UInt64}(undef, rows * w)
    fill!(data, UInt64(0))
    return BitRows(data, w)
end
@inline bset!(r::BitRows, i::Int, b::Int) =
    (k = (i - 1) * r.w + ((b - 1) >> 6) + 1; @inbounds r.data[k] |= UInt64(1) << ((b - 1) & 63); nothing)
@inline bclr!(r::BitRows, i::Int, b::Int) =
    (k = (i - 1) * r.w + ((b - 1) >> 6) + 1; @inbounds r.data[k] &= ~(UInt64(1) << ((b - 1) & 63)); nothing)
@inline btest(r::BitRows, i::Int, b::Int) =
    (k = (i - 1) * r.w + ((b - 1) >> 6) + 1; @inbounds (r.data[k] >> ((b - 1) & 63)) & UInt64(1) != UInt64(0))
# dst[i] |= src[j]
function bor!(dst::BitRows, i::Int, src::BitRows, j::Int)
    a = (i - 1) * dst.w
    b = (j - 1) * src.w
    ch = false
    @inbounds for k = 1:dst.w
        old = dst.data[a + k]
        new = old | src.data[b + k]
        if new !== old
            dst.data[a + k] = new
            ch = true
        end
    end
    return ch
end
function bcopy!(dst::BitRows, i::Int, src::BitRows, j::Int)
    @inbounds for k = 1:dst.w
        dst.data[(i - 1) * dst.w + k] = src.data[(j - 1) * src.w + k]
    end
end
function band!(dst::BitRows, i::Int, src::BitRows, j::Int)
    @inbounds for k = 1:dst.w
        dst.data[(i - 1) * dst.w + k] &= src.data[(j - 1) * src.w + k]
    end
end
function bdiffers(a::BitRows, i::Int, b::BitRows, j::Int)
    @inbounds for k = 1:a.w
        a.data[(i - 1) * a.w + k] !== b.data[(j - 1) * b.w + k] && return true
    end
    return false
end
bfillrow!(r::BitRows, i::Int, x::UInt64) = (@inbounds for k = 1:r.w; r.data[(i - 1) * r.w + k] = x; end; nothing)
function bmeets(a::BitRows, i::Int, b::BitRows, j::Int)
    @inbounds for k = 1:a.w
        a.data[(i - 1) * a.w + k] & b.data[(j - 1) * b.w + k] != UInt64(0) && return true
    end
    return false
end
function bisempty(r::BitRows, i::Int)
    @inbounds for k = 1:r.w
        r.data[(i - 1) * r.w + k] != UInt64(0) && return false
    end
    return true
end
# next set bit of row i at or after b, or 0
function bnext(r::BitRows, i::Int, b::Int)
    k = ((b - 1) >> 6) + 1
    k > r.w && return 0
    x = @inbounds r.data[(i - 1) * r.w + k] & (typemax(UInt64) << ((b - 1) & 63))
    while true
        x != UInt64(0) && return ((k - 1) << 6) + trailing_zeros(x) + 1
        k += 1
        k > r.w && return 0
        x = @inbounds r.data[(i - 1) * r.w + k]
    end
end

##############
# operations #
##############

const OP_ALLOC  = 0x01 # dst = alloc(args...); flag = 1 for a buffer
const OP_COPY   = 0x02 # dst = copy(args...)
const OP_LOAD   = 0x03 # dst = load(args[1]); flag = 1 for `getfield`
const OP_STORE  = 0x04 # store(args[1], args[2]); flag = 1 for `setfield!`, 2 for a copy of contents
const OP_CALL   = 0x05 # dst = call(args...) with a summary; dst may be 0
const OP_USE    = 0x06
const OP_ESCAPE = 0x07 # every one of args
const OP_PHI    = 0x08 # dst = args[k] on the edge from block edges[k]
const OP_RET    = 0x09

struct BOp
    kind::UInt8
    flag::UInt8          # see above; for OP_CALL the `R_*` bits of the result
    idx::Int             # statement
    dst::Int             # variable or 0
    args::Vector{Int}
    aflags::Vector{UInt8} # OP_CALL: `S_*` bits per argument
    edges::Vector{Int}    # OP_PHI
end

# Variables: 1:nargs are the arguments, nargs+i is SSA value i, then the external constant `extv`, then
# temporaries. Loans ("universe"): 1 is EXT, 1+i is the graph of argument i, then the allocation sites.
const EXT = 1

struct BMarker
    kind::Symbol # :move, :drop!, :borrow, :borrow_mut
    idx::Int
    var::Int
    dst::Int
end

mutable struct BProgram
    const ir::IRCode
    const nargs::Int
    const nstmts::Int
    const extv::Int
    nvars::Int
    const ops::Vector{BOp}
    const blocks::Vector{UnitRange{Int}}
    const vref::Vector{Bool}
    const vbuf::Vector{Bool}
    const sites::Vector{Int}     # universe index - (1 + nargs) -> variable
    const siteof::Vector{Int}    # variable -> universe index or 0
    const sitedrop::Vector{Bool} # may be dropped at all
    const sitebuf::Vector{Bool}  # may be, or own, a buffer that something else references directly
    const sitestr::Vector{Bool}  # is a String, which other `Memory` headers can wrap
    const siteown::Vector{Bool}  # has fields that a deep drop frees
    const markers::Vector{BMarker}
end
universe(p::BProgram) = 1 + p.nargs + length(p.sites)
firstsite(p::BProgram) = 2 + p.nargs
isargloan(p::BProgram, b::Int) = 2 <= b <= 1 + p.nargs
sitevar(p::BProgram, b::Int) = p.sites[b - 1 - p.nargs]

const NO_FLAGS = UInt8[]
const NO_EDGES = Int[]
const NO_VARS = Int[]

bck_emit!(p::BProgram, kind::UInt8, flag::UInt8, idx::Int, dst::Int, args::Vector{Int}) =
    (push!(p.ops, BOp(kind, flag, idx, dst, args, NO_FLAGS, NO_EDGES)); nothing)

function bck_tmp!(p::BProgram, buf::Bool)
    p.nvars += 1
    push!(p.vref, true); push!(p.vbuf, buf); push!(p.siteof, 0)
    return p.nvars
end

# The variable of an operand, `extv` for constants that are objects, 0 for other constants.
function bck_var(p::BProgram, @nospecialize(x))
    isa(x, SSAValue) && return p.nargs + x.id
    isa(x, Argument) && return x.n
    (isa(x, Bool) || isa(x, Int) || isa(x, Symbol) || x === nothing) && return 0
    if isa(x, Expr) && !(x.head === :static_parameter || x.head === :boundscheck || x.head === :copyast)
        return p.extv # not a value; see `bck_flatten`
    end
    t = argextype_widened(x, p.ir)
    issingletontype(t) && return 0
    return bck_holds_ref(t) ? p.extv : 0
end

# Operands, including those in the `Expr(:tuple, name, library)` of a `foreigncall`
function bck_flatten(args::Vector{Any}, first::Int, last::Int)
    flat = Any[]
    for i = first:last
        x = args[i]
        if isa(x, Expr) && x.head === :tuple
            append!(flat, x.args)
        else
            push!(flat, x)
        end
    end
    return flat
end

function bck_use!(p::BProgram, idx::Int, args::Vector{Any}, first::Int, last::Int=length(args))
    vs = Int[]
    for x in bck_flatten(args, first, last)
        v = bck_var(p, x)
        (v == 0 || v == p.extv) || push!(vs, v)
    end
    isempty(vs) || bck_emit!(p, OP_USE, 0x00, idx, 0, vs)
    nothing
end

# Split operands into those that can hold a reference and those that are merely read here.
function bck_split!(p::BProgram, idx::Int, args::Vector{Any}, first::Int, last::Int=length(args))
    refs = Int[]
    uses = Int[]
    for x in bck_flatten(args, first, last)
        v = bck_var(p, x)
        v == 0 && continue
        push!(p.vref[v] ? refs : uses, v)
    end
    isempty(uses) || bck_emit!(p, OP_USE, 0x00, idx, 0, uses)
    return refs
end

function bck_external!(p::BProgram, idx::Int, dst::Int)
    p.vref[dst] && bck_emit!(p, OP_CALL, R_EXT, idx, dst, NO_VARS)
    nothing
end

# The default for everything that is not recognised.
function bck_escape_all!(p::BProgram, idx::Int, args::Vector{Any}, first::Int)
    refs = bck_split!(p, idx, args, first)
    isempty(refs) || bck_emit!(p, OP_ESCAPE, 0x00, idx, 0, refs)
    bck_external!(p, idx, p.nargs + idx)
end

function bck_newsite!(p::BProgram, v::Int, @nospecialize(t), drop::Bool, buf::Bool)
    push!(p.sites, v)
    p.siteof[v] = 1 + p.nargs + length(p.sites)
    push!(p.sitedrop, drop)
    push!(p.sitebuf, buf)
    push!(p.sitestr, t === String)
    push!(p.siteown, drop && bck_has_buf_field(t))
    nothing
end

function bck_alloc!(p::BProgram, idx::Int, refs::Vector{Int}, isbuf::Bool)
    v = p.nargs + idx
    t = widenconst_split(p.ir.stmts.type[idx])
    drop = bck_droppable(t) && !(p.ir.stmts.type[idx] isa Const)
    # An object of statically unknown type could itself be a buffer
    bck_newsite!(p, v, t, drop, isbuf || !drop)
    bck_emit!(p, OP_ALLOC, UInt8(isbuf), idx, v, refs)
    # Objects that we may not free still need a site, because they have contents
    drop || bck_emit!(p, OP_ESCAPE, 0x00, idx, 0, Int[v])
    nothing
end

function bck_new!(p::BProgram, idx::Int, args::Vector{Any})
    bck_use!(p, idx, args, 1, 1) # the type
    refs = bck_split!(p, idx, args, 2)
    t = widenconst_split(p.ir.stmts.type[idx])
    if isa(t, DataType) && isconcretetype(t) && !ismutabletype(t)
        if p.vref[p.nargs + idx]
            bck_emit!(p, OP_COPY, 0x00, idx, p.nargs + idx, refs)
        elseif !isempty(refs) # these are unboxed here
            bck_emit!(p, OP_USE, 0x00, idx, 0, refs)
        end
    else
        bck_alloc!(p, idx, refs, false)
    end
    nothing
end

# Codegen evaluates `getfield` of an inline field lazily if the field cannot change: the "value" is then
# a pointer into the parent, which is read when the value is used (see `emit_getfield_knownidx`).
# Such a value keeps the loans of the parent even if its type can hold no reference.
function bck_getfield_is_eager(p::BProgram, args::Vector{Any})
    t = argextype_widened(args[2], p.ir)
    (isa(t, DataType) && isconcretetype(t) && ismutabletype(t)) || return false
    f = argextype(args[3], p.ir)
    f isa Const || return false
    fv = f.val
    if fv isa Symbol
        i = fieldindex(t, fv, false)
    elseif fv isa Int
        i = fv
    else
        return false
    end
    1 <= i <= datatype_fieldcount(t) || return false
    return !isconst(t, i)
end

function bck_store!(p::BProgram, idx::Int, flag::UInt8, @nospecialize(w), @nospecialize(x))
    wv = bck_var(p, w); xv = bck_var(p, x)
    if xv == 0 || !p.vref[xv]
        vs = Int[]
        (wv == 0 || wv == p.extv) || push!(vs, wv)
        xv == 0 || push!(vs, xv)
        isempty(vs) || bck_emit!(p, OP_USE, 0x00, idx, 0, vs)
    else
        bck_emit!(p, OP_STORE, flag, idx, 0, Int[wv == 0 ? p.extv : wv, xv])
    end
    nothing
end

function bck_loadlike!(p::BProgram, idx::Int, flag::UInt8, @nospecialize(w), eager::Bool)
    dst = p.nargs + idx
    wv = bck_var(p, w)
    if p.vref[dst] || !eager
        if wv == 0 || wv == p.extv
            bck_external!(p, idx, dst)
        else
            bck_emit!(p, OP_LOAD, flag, idx, dst, Int[wv])
        end
    elseif !(wv == 0 || wv == p.extv)
        bck_emit!(p, OP_USE, 0x00, idx, 0, Int[wv])
    end
    nothing
end

function bck_intrinsic!(p::BProgram, idx::Int, @nospecialize(f), args::Vector{Any})
    dst = p.nargs + idx
    if f === Intrinsics.pointerref
        bck_use!(p, idx, args, 3)
        v = bck_var(p, args[2])
        if !p.vref[dst]
            v == 0 || bck_emit!(p, OP_USE, 0x00, idx, 0, Int[v])
        elseif v == 0
            bck_external!(p, idx, dst)
        else
            push!(p.ops, BOp(OP_CALL, R_EXT, idx, dst, Int[v], UInt8[S_RET], NO_EDGES))
        end
    elseif f === Intrinsics.pointerset
        # Unlike `memoryrefset!`, we do not know where this goes. The stored reference escapes, and whatever
        # the pointer is derived from now contains something that is not private.
        x = bck_split!(p, idx, args, 3, 3)
        isempty(x) || bck_emit!(p, OP_ESCAPE, 0x00, idx, 0, x)
        bck_use!(p, idx, args, 2)
        v = bck_var(p, args[2])
        (isempty(x) || v == 0) ||
            push!(p.ops, BOp(OP_CALL, 0x00, idx, 0, Int[v], UInt8[S_EXT | S_TAINT | S_MUT], NO_EDGES))
        v == 0 || bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v])
    elseif f === Intrinsics.llvmcall || f === Intrinsics.cglobal || f === Intrinsics.atomic_pointerref ||
           f === Intrinsics.atomic_pointerset || f === Intrinsics.atomic_pointerswap ||
           f === Intrinsics.atomic_pointermodify || f === Intrinsics.atomic_pointerreplace
        bck_escape_all!(p, idx, args, 2)
    else
        # All others compute on bits. The bits may be an address, so keep its loans.
        vs = Int[]
        known = false
        for i = 2:length(args)
            v = bck_var(p, args[i])
            v == 0 || (known |= argextype_widened(args[i], p.ir) <: Ptr)
            (v == 0 || v == p.extv) || push!(vs, v)
        end
        # A pointer made of an integer can point to anything
        p.vref[dst] && (!known || isempty(vs)) && push!(vs, p.extv)
        if !isempty(vs)
            if widenconst_split(p.ir.stmts.type[idx]) === Bool
                bck_emit!(p, OP_USE, 0x00, idx, 0, vs)
            else
                bck_emit!(p, OP_COPY, 0x00, idx, dst, vs)
            end
        end
    end
    nothing
end

function bck_builtin!(p::BProgram, idx::Int, @nospecialize(f), args::Vector{Any})
    n = length(args)
    dst = p.nargs + idx
    if f === getfield && 3 <= n <= 5
        bck_use!(p, idx, args, 3)
        bck_loadlike!(p, idx, 0x01, args[2], bck_getfield_is_eager(p, args))
    elseif f === memoryrefget && n == 4
        bck_loadlike!(p, idx, 0x00, args[2], true)
    elseif f === const_memoryrefget && n == 4
        bck_loadlike!(p, idx, 0x00, args[2], false)
    elseif f === unsafe_memoryrefload && n >= 3 && !p.vref[dst]
        bck_use!(p, idx, args, 2)
    elseif f === unsafe_memoryrefstore! && n >= 4 && (v = bck_var(p, args[3]); v == 0 || !p.vref[v])
        bck_use!(p, idx, args, 2)
        bck_external!(p, idx, dst)
    elseif f === setfield! && 4 <= n <= 5
        bck_store!(p, idx, 0x01, args[2], args[4])
        v = bck_var(p, args[4])
        v == 0 || bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v])
    elseif f === memoryrefset! && n == 5
        bck_store!(p, idx, 0x00, args[2], args[3])
        vs = Int[]
        for i = 2:3
            v = bck_var(p, args[i])
            v == 0 || push!(vs, v)
        end
        p.vref[dst] && bck_emit!(p, OP_COPY, 0x00, idx, dst, vs)
    elseif f === swapfield! && 4 <= n <= 5
        bck_loadlike!(p, idx, 0x00, args[2], true)
        bck_store!(p, idx, 0x00, args[2], args[4])
    elseif f === Core.memoryrefswap! && n == 5
        bck_loadlike!(p, idx, 0x00, args[2], true)
        bck_store!(p, idx, 0x00, args[2], args[3])
    elseif f === replacefield! && 5 <= n <= 7
        bck_use!(p, idx, args, 4, 4)
        bck_loadlike!(p, idx, 0x00, args[2], true)
        bck_store!(p, idx, 0x00, args[2], args[5])
    elseif f === Core.memoryrefreplace! && n == 7
        bck_use!(p, idx, args, 3, 3)
        bck_loadlike!(p, idx, 0x00, args[2], true)
        bck_store!(p, idx, 0x00, args[2], args[4])
    elseif f === setfieldonce! && 4 <= n <= 6
        bck_store!(p, idx, 0x00, args[2], args[4])
    elseif f === Core.memoryrefsetonce! && n == 6
        bck_store!(p, idx, 0x00, args[2], args[3])
    elseif f === tuple || f === svec
        refs = bck_split!(p, idx, args, 2)
        isempty(refs) || bck_emit!(p, p.vref[dst] ? OP_COPY : OP_USE, 0x00, idx, p.vref[dst] ? dst : 0, refs)
    elseif f === Core._svec_ref && n == 3
        bck_use!(p, idx, args, 3)
        bck_loadlike!(p, idx, 0x00, args[2], true)
    elseif f === memoryrefnew && n >= 2
        bck_use!(p, idx, args, 3)
        v = bck_var(p, args[2])
        bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v == 0 ? p.extv : v])
    elseif (f === typeassert && n == 3) || (f === compilerbarrier && n == 3) || (f === Core.ifelse && n == 4)
        i1 = f === typeassert ? 2 : 3
        i2 = f === typeassert ? 2 : n
        f === Core.ifelse && bck_use!(p, idx, args, 2, 2)
        f === typeassert && bck_use!(p, idx, args, 3)
        vs = Int[]
        for i = i1:i2
            v = bck_var(p, args[i])
            v == 0 || push!(vs, v)
        end
        isempty(vs) || bck_emit!(p, OP_COPY, 0x00, idx, dst, vs)
    elseif f === Core.memorynew && n == 3
        bck_use!(p, idx, args, 2, 2) # the type
        bck_use!(p, idx, args, 3)
        bck_alloc!(p, idx, Int[], true)
    elseif f === (===) || f === isa || f === typeof || f === Core.sizeof || f === nfields ||
           f === isdefined || f === donotdelete || f === memoryref_isassigned || f === memoryrefoffset ||
           f === memoryrefunset! || f === Core._svec_len || f === (<:) || f === fieldtype
        bck_use!(p, idx, args, 2)
        bck_external!(p, idx, dst)
    else
        bck_escape_all!(p, idx, args, 2)
    end
    nothing
end

# The functions of the user-facing API, by identity.
function bck_marker(@nospecialize(f))
    isdefined(Base, :BorrowCheckError) || return nothing
    f === Base.move && return :move
    f === Base.drop! && return :drop!
    f === Base.borrow && return :borrow
    f === Base.borrow_mut && return :borrow_mut
    return nothing
end

function bck_call_marker!(p::BProgram, idx::Int, kind::Symbol, @nospecialize(x))
    v = bck_var(p, x)
    dst = p.nargs + idx
    if v != 0
        kind === :drop! ? bck_emit!(p, OP_USE, 0x00, idx, 0, Int[v]) :
                          bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v])
        push!(p.markers, BMarker(kind, idx, v, kind === :drop! ? 0 : dst))
    end
    nothing
end

# A call with a known summary; `args[first]` is argument 1 of the callee.
function bck_summary_call!(p::BProgram, idx::Int, s::BorrowSummary, args::Vector{Any}, first::Int)
    dst = p.nargs + idx
    vs = Int[]; fl = UInt8[]; esc = Int[]; uses = Int[]
    for i = first:length(args)
        v = bck_var(p, args[i])
        v == 0 && continue
        if !p.vref[v]
            push!(uses, v)
            continue
        end
        a = bck_summary_arg(s, i - first + 1)
        if a & S_ESC != 0x00
            push!(esc, v)
            a & S_MOVE != 0x00 && push!(p.markers, BMarker(:move, idx, v, 0))
        end
        push!(vs, v); push!(fl, a & (S_RET | S_EXT | S_TAINT | S_MUT))
    end
    isempty(uses) || bck_emit!(p, OP_USE, 0x00, idx, 0, uses)
    isempty(esc) || bck_emit!(p, OP_ESCAPE, 0x00, idx, 0, esc)
    res = s.res
    d = p.vref[dst] ? dst : 0
    if d == 0
        res = 0x00
    elseif res & R_FRESH != 0x00
        rt = p.ir.stmts.type[idx]
        t = widenconst_split(rt)
        if bck_droppable(t) && !(rt isa Const)
            bck_newsite!(p, dst, t, true, bck_may_reach_buf(t))
        else
            res = R_EXT
        end
    end
    push!(p.ops, BOp(OP_CALL, res, idx, d, vs, fl, NO_EDGES))
    nothing
end

function bck_foreigncall!(p::BProgram, idx::Int, args::Vector{Any})
    dst = p.nargs + idx
    length(args) >= 5 && args[3] isa SimpleVector || return bck_escape_all!(p, idx, args, 1)
    at = args[3]::SimpleVector
    n = length(at)
    length(args) >= 5 + n || return bck_escape_all!(p, idx, args, 1)
    target = args[1]
    name = nothing
    if isexpr(target, :tuple)
        bck_use!(p, idx, target.args, 1)
        if length(target.args) == 1 # a library could define anything
            name = target.args[1]
            name isa QuoteNode && (name = name.value)
        end
    elseif isa(target, SSAValue) || isa(target, Argument)
        bck_use!(p, idx, Any[target], 1)
    end
    sig = name isa Symbol ? foreign_sig(name) : nothing
    if sig !== nothing && n > length(sig.args) && !isempty(sig.args)
        sig = nothing # not the function that was audited
    end
    vs = Int[]; fl = UInt8[]; esc = Int[]; uses = Int[]
    for i = 1:n
        v = bck_var(p, args[5+i])
        v == 0 && continue
        if !p.vref[v]
            v == p.extv || push!(uses, v)
            continue
        end
        if sig !== nothing
            a = sig.args[i]
        else
            if bck_foreign_bits(p, at[i], args[5+i]) && !bck_points_to_refs(p, args[5+i], 0)
                a = S_RET | S_EXT | S_TAINT | S_MUT
            else
                a = S_ESC | S_RET
                push!(esc, v)
            end
        end
        push!(vs, v); push!(fl, a & ~S_ESC)
    end
    # everything else is kept alive for the duration of the call
    for i = (6+n):length(args)
        v = bck_var(p, args[i])
        (v == 0 || v == p.extv) || push!(uses, v)
    end
    isempty(uses) || bck_emit!(p, OP_USE, 0x00, idx, 0, uses)
    isempty(esc) || bck_emit!(p, OP_ESCAPE, 0x00, idx, 0, esc)
    if sig !== nothing && sig.flow[1] != 0
        s = bck_var(p, args[5+sig.flow[1]]); d = bck_var(p, args[5+sig.flow[2]])
        s == 0 && (s = p.extv); d == 0 && (d = p.extv)
        if !bck_points_to_bits(p, args[5+sig.flow[1]], 0) && !bck_points_to_bits(p, args[5+sig.flow[2]], 0)
            t = bck_tmp!(p, true)
            bck_emit!(p, OP_LOAD, 0x00, idx, t, Int[s])
            bck_emit!(p, OP_STORE, 0x02, idx, 0, Int[d, t])
        end
    end
    if sig !== nothing && sig.res & R_FRESH != 0x00
        t = widenconst_split(p.ir.stmts.type[idx])
        isempty(vs) || bck_emit!(p, OP_USE, 0x00, idx, 0, vs)
        bck_alloc!(p, idx, Int[], is_genericmemory_type(t))
    else
        res = sig === nothing ? R_EXT : sig.res
        d = p.vref[dst] ? dst : 0
        (d == 0 && isempty(vs)) ||
            push!(p.ops, BOp(OP_CALL, d == 0 ? 0x00 : res, idx, d, vs, fl, NO_EDGES))
    end
    nothing
end

# Is argument `x` of a `foreigncall` passed as bits, rather than as an object, for the declared type `ti`?
# (For `Ref{T}`, the operand is a pointer already.)
function bck_foreign_bits(p::BProgram, @nospecialize(ti), @nospecialize(x))
    argextype_widened(x, p.ir) <: Ptr && return true
    return isa(ti, DataType) && isconcretetype(ti) && !ismutabletype(ti) && datatype_pointerfree(ti)
end

# May the raw pointer `x` lead to references that a collector would trace? If its origin is out of sight,
# then this trusts the element type of the pointer.
function bck_points_to_refs(p::BProgram, @nospecialize(x), depth::Int)
    t = argextype_widened(x, p.ir)
    if is_genericmemory_type(t) || is_genericmemoryref_type(t)
        return !(isconcretetype(t) && bck_is_bits(t.parameters[2]))
    elseif t === String
        return false
    elseif !(t <: Ptr)
        # an integer, or a struct such as `Cstring`
        return !(isa(t, DataType) && isprimitivetype(t))
    end
    if isa(x, SSAValue) && depth < 20
        stmt = p.ir.stmts.stmt[x.id]
        if isa(stmt, PiNode)
            return bck_points_to_refs(p, stmt.val, depth + 1)
        elseif isa(stmt, SSAValue)
            return bck_points_to_refs(p, stmt, depth + 1)
        elseif isexpr(stmt, :foreigncall)
            name = stmt.args[1]
            isexpr(name, :tuple, 1) && (name = name.args[1])
            name isa QuoteNode && (name = name.value)
            name === :jl_string_ptr && return false
            if name === :jl_value_ptr && length(stmt.args) >= 6
                w = argextype_widened(stmt.args[6], p.ir)
                # the types of Core can have contents that are not fields
                return !(w === String || bck_is_bits(w) && w.name.module !== Core)
            end
        elseif isexpr(stmt, :call) && length(stmt.args) >= 3
            f = singleton_type(argextype(stmt.args[1], p.ir))
            if f === Intrinsics.bitcast
                y = stmt.args[3]
                if argextype_widened(y, p.ir) <: Ptr
                    return bck_points_to_refs(p, y, depth + 1)
                end
            elseif f === Intrinsics.add_ptr || f === Intrinsics.sub_ptr
                return bck_points_to_refs(p, stmt.args[2], depth + 1)
            elseif f === getfield
                w = argextype_widened(stmt.args[2], p.ir)
                if is_genericmemory_type(w) || is_genericmemoryref_type(w)
                    return bck_points_to_refs(p, stmt.args[2], depth + 1)
                end
            end
        end
    end
    isa(t, DataType) && isconcretetype(t) || return true
    e = t.parameters[1]
    return e === Nothing || !bck_is_bits(e)
end

# Is there nothing in an object or element of type `t` that a collector would trace?
bck_is_bits(@nospecialize(t)) = isa(t, Union) ? bck_is_bits(t.a) && bck_is_bits(t.b) :
    isa(t, DataType) && isconcretetype(t) && datatype_pointerfree(t)

# Is `x` surely a buffer, or a raw pointer into one, that has no room for references? The collector never
# looked for references there either.
function bck_points_to_bits(p::BProgram, @nospecialize(x), depth::Int)
    t = argextype_widened(x, p.ir)
    if is_genericmemory_type(t) || is_genericmemoryref_type(t)
        return isconcretetype(t) && !bck_holds_ref(t.parameters[2])
    end
    t === String && return true
    (isa(x, SSAValue) && t <: Ptr && depth < 20) || return false
    stmt = p.ir.stmts.stmt[x.id]
    if isa(stmt, PiNode)
        return bck_points_to_bits(p, stmt.val, depth + 1)
    elseif isa(stmt, SSAValue)
        return bck_points_to_bits(p, stmt, depth + 1)
    elseif isexpr(stmt, :foreigncall)
        name = stmt.args[1]
        isexpr(name, :tuple, 1) || return false
        name = name.args[1]
        name isa QuoteNode && (name = name.value)
        return name === :jl_string_ptr
    elseif isexpr(stmt, :call) && length(stmt.args) >= 3
        f = singleton_type(argextype(stmt.args[1], p.ir))
        if f === Intrinsics.bitcast
            return bck_points_to_bits(p, stmt.args[3], depth + 1)
        elseif f === Intrinsics.add_ptr || f === Intrinsics.sub_ptr
            return bck_points_to_bits(p, stmt.args[2], depth + 1)
        elseif f === getfield
            w = argextype_widened(stmt.args[2], p.ir)
            return (is_genericmemory_type(w) || is_genericmemoryref_type(w)) && isconcretetype(w) &&
                !bck_holds_ref(w.parameters[2])
        end
    end
    return false
end

is_own_drop(@nospecialize stmt) = isexpr(stmt, :foreigncall) && length(stmt.args) >= 1 &&
    isexpr(stmt.args[1], :tuple) && length(stmt.args[1].args) == 1 &&
    (let name = stmt.args[1].args[1]
        name isa QuoteNode && (name = name.value)
        name === :jl_own_drop || name === :jl_own_drop_deep
    end)

# Remove the drops that came with inlined bodies. The analysis of the caller places its own.
function strip_own_drops!(ir::IRCode)
    for i = 1:length(ir.stmts)
        stmt = ir.stmts.stmt[i]
        if stmt isa Expr && stmt.head === :foreigncall && is_own_drop(stmt)
            ir.stmts.stmt[i] = nothing
            ir.stmts.type[i] = Nothing
            ir.stmts.flag[i] = IR_FLAGS_REMOVABLE | IR_FLAG_CONSISTENT | IR_FLAG_NOUB | IR_FLAG_NORTCALL
        end
    end
    return ir
end

"""
    bck_extract(ir::IRCode, nargs::Int, lookup) -> BProgram or nothing

Translate `ir` into abstract operations. `lookup(::CodeInstance)` returns the `BorrowSummary` of a
callee or `nothing`. Returns `nothing` for code that is not supported: exception handlers.
"""
function bck_extract(ir::IRCode, nargs::Int, @nospecialize(lookup))
    isempty(ir.new_nodes) || return nothing
    nstmts = length(ir.stmts)
    nvars = nargs + nstmts + 1
    vref = Vector{Bool}(undef, nvars)
    vbuf = Vector{Bool}(undef, nvars)
    for i = 1:nvars
        if i == nvars
            vref[i] = vbuf[i] = true
            break
        end
        t = widenconst_split(i <= nargs ? ir.argtypes[i] : ir.stmts.type[i - nargs])
        vref[i] = r = bck_holds_ref(t) && !issingletontype(t)
        vbuf[i] = r && bck_holds_buf(t)
    end
    siteof = Vector{Int}(undef, nvars)
    fill!(siteof, 0)
    p = BProgram(ir, nargs, nstmts, nvars, nvars, BOp[], UnitRange{Int}[], vref, vbuf,
                 Int[], siteof, Bool[], Bool[], Bool[], Bool[], BMarker[])
    for bb = 1:length(ir.cfg.blocks)
        start = length(p.ops) + 1
        for idx in ir.cfg.blocks[bb].stmts
            first = length(p.ops) + 1
            bck_stmt!(p, idx, ir.stmts.stmt[idx], lookup) || return nothing
            bck_cover!(p, idx, first)
        end
        push!(p.blocks, start:length(p.ops))
    end
    return p
end

# A safety net for the translation: an operand that no operation mentions would not be kept alive.
function bck_cover!(p::BProgram, idx::Int, first::Int)
    stmt = p.ir.stmts.stmt[idx]
    for ur in userefs(stmt)
        x = ur[]
        (isa(x, SSAValue) || isa(x, Argument)) || continue
        v = isa(x, SSAValue) ? p.nargs + x.id : x.n
        found = false
        for j = first:length(p.ops)
            found |= v in p.ops[j].args
        end
        found && continue
        if !p.vref[v] # bits, but they may be an address
            bck_emit!(p, OP_USE, 0x00, idx, 0, Int[v])
            continue
        end
        if BORROWCK_DEBUG[]
            Core.println("forgotten: ", stmt, " operand ", x)
            error("borrowck: an operand was forgotten")
        end
        bck_emit!(p, isa(stmt, PhiNode) ? OP_USE : OP_ESCAPE, 0x00, idx, 0, Int[v])
    end
    nothing
end

function bck_stmt!(p::BProgram, idx::Int, @nospecialize(stmt), @nospecialize(lookup))
    ir = p.ir
    dst = p.nargs + idx
    if isa(stmt, Expr)
        head = stmt.head
        args = stmt.args
        if head === :call
            f = singleton_type(argextype(args[1], ir))
            if isa(f, IntrinsicFunction)
                bck_intrinsic!(p, idx, f, args)
            elseif isa(f, Builtin)
                bck_builtin!(p, idx, f, args)
            else
                if length(args) == 2 && f !== nothing && (m = bck_marker(f)) !== nothing
                    bck_call_marker!(p, idx, m, args[2])
                else
                    bck_escape_all!(p, idx, args, 1)
                end
            end
        elseif head === :invoke
            if length(args) == 3 && (m = bck_marker(singleton_type(argextype(args[2], ir)))) !== nothing
                bck_call_marker!(p, idx, m, args[3])
                return true
            end
            ci = args[1]
            s = ci isa CodeInstance ? lookup(ci) : nothing
            if s isa BorrowSummary
                bck_summary_call!(p, idx, s, args, 2)
            else
                bck_escape_all!(p, idx, args, 2)
            end
        elseif head === :new
            bck_new!(p, idx, args)
        elseif head === :splatnew
            bck_new!(p, idx, args)
        elseif head === :foreigncall
            bck_foreigncall!(p, idx, args)
        elseif head === :gc_preserve_begin
            vs = Int[]
            for x in args
                v = bck_var(p, x)
                (v == 0 || v == p.extv) || push!(vs, v)
            end
            isempty(vs) || bck_emit!(p, OP_COPY, 0x00, idx, dst, vs)
        elseif head === :gc_preserve_end || head === :throw_undef_if_not
            bck_use!(p, idx, args, 1)
        elseif head === :enter || head === :leave || head === :pop_exception || head === :the_exception
            return false
        elseif head === :boundscheck || head === :meta || head === :loopinfo || head === :inbounds ||
               head === :isdefined || head === :code_coverage_effect || head === :aliasscope ||
               head === :popaliasscope || head === :latestworld
        elseif head === :static_parameter || head === :copyast
            bck_external!(p, idx, dst)
        else
            bck_escape_all!(p, idx, args, 1)
        end
    elseif isa(stmt, PhiNode)
        vs = Int[]; es = Int[]
        for k = 1:length(stmt.edges)
            isassigned(stmt.values, k) || continue
            v = bck_var(p, stmt.values[k])
            v == 0 && continue
            push!(vs, v); push!(es, Int(stmt.edges[k]))
        end
        push!(p.ops, BOp(OP_PHI, 0x00, idx, dst, vs, NO_FLAGS, es))
    elseif isa(stmt, PiNode)
        v = bck_var(p, stmt.val)
        v == 0 || bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v])
    elseif isa(stmt, ReturnNode)
        if isdefined(stmt, :val)
            v = bck_var(p, stmt.val)
            bck_emit!(p, OP_RET, 0x00, idx, 0, v == 0 ? NO_VARS : Int[v])
        end
    elseif isa(stmt, GotoIfNot)
        v = bck_var(p, stmt.cond)
        v == 0 || bck_emit!(p, OP_USE, 0x00, idx, 0, Int[v])
    elseif isa(stmt, GotoNode) || stmt === nothing
    elseif isa(stmt, EnterNode) || isa(stmt, PhiCNode) || isa(stmt, UpsilonNode)
        return false
    else # a value: SSAValue, Argument, GlobalRef, constants
        v = bck_var(p, stmt)
        if v != 0
            bck_emit!(p, OP_COPY, 0x00, idx, dst, Int[v])
        elseif p.vref[dst]
            bck_external!(p, idx, dst)
        end
    end
    return true
end

##########
# solver #
##########

mutable struct BState
    const p::BProgram
    const L::BitRows   # var -> loans, closed under C
    const C::BitRows   # loan -> loans of everything stored in it, transitively closed
    const D::BitRows   # var -> what it may directly be
    const Cd::BitRows  # loan -> what may directly be stored in it
    const B::BitRows   # loan -> buffers it may directly reference in a memory-typed field
    const Ein::BitRows # block -> escaped at entry
    const Eout::BitRows
    const X::BitRows   # one row: EXT and all argument loans, i.e. not created by this frame
    const self::Vector{Int} # op -> loan of the argument whose own parts are stored back, or 0
    const selfok::Vector{Bool} # op -> and buffers only move within the object that held them
    const reach::Vector{Bool}  # block -> reachable
    const returns::Vector{Bool} # block -> a normal return is reachable from it
end

const BCK_MAX_WORDS = 1 << 21 # give up on (absurdly) large problems rather than exhaust memory

function BState(p::BProgram)
    u = universe(p)
    nb = length(p.blocks)
    w = (u + 63) >> 6
    (p.nvars * 2 + u * 3 + nb * 2) * w > BCK_MAX_WORDS && return nothing
    X = BitRows(1, u)
    for b = 1:(1 + p.nargs)
        bset!(X, 1, b)
    end
    reach, returns = bck_reachability(p)
    st = BState(p, BitRows(p.nvars, u), BitRows(u, u), BitRows(p.nvars, u), BitRows(u, u), BitRows(u, u),
                BitRows(nb, u), BitRows(nb, u), X, fill!(Vector{Int}(undef, length(p.ops)), 0),
                fill!(Vector{Bool}(undef, length(p.ops)), false), reach, returns)
    for i = 1:p.nargs
        if p.vref[i]
            bset!(st.L, i, 1 + i)
            bset!(st.D, i, 1 + i)
            bset!(st.Cd, 1 + i, 1 + i)
        end
    end
    bset!(st.L, p.extv, EXT); bset!(st.D, p.extv, EXT); bset!(st.Cd, EXT, EXT)
    return st
end

function bck_reachability(p::BProgram)
    blocks = p.ir.cfg.blocks
    nb = length(blocks)
    reach = fill!(Vector{Bool}(undef, nb), false)
    returns = fill!(Vector{Bool}(undef, nb), false)
    work = Int[1]
    reach[1] = true
    while !isempty(work)
        b = pop!(work)
        for s in blocks[b].succs
            if s != 0 && !reach[s]
                reach[s] = true
                push!(work, s)
            end
        end
    end
    for b = 1:nb
        r = p.blocks[b]
        if reach[b] && !isempty(r) && p.ops[last(r)].kind === OP_RET
            returns[b] = true
            push!(work, b)
        end
    end
    while !isempty(work)
        b = pop!(work)
        for s in blocks[b].preds
            if s != 0 && reach[s] && !returns[s]
                returns[s] = true
                push!(work, s)
            end
        end
    end
    return reach, returns
end

function bck_close!(r::BitRows, i::Int, C::BitRows)
    ch = false
    b = bnext(r, i, 1)
    while b != 0
        ch |= bor!(r, i, C, b)
        b = bnext(r, i, b + 1)
    end
    return ch
end

# flow-insensitive loans and contents
function bck_loans!(st::BState)
    (; p, L, C) = st
    u = universe(p)
    while true
        ch = false
        for op in p.ops
            k = op.kind
            if k === OP_ALLOC
                s = p.siteof[op.dst]
                if !btest(L, op.dst, s)
                    bset!(L, op.dst, s)
                    ch = true
                end
                for x in op.args
                    ch |= bor!(C, s, L, x)
                end
                ch |= bor!(L, op.dst, C, s)
            elseif k === OP_COPY || k === OP_LOAD || k === OP_PHI
                for x in op.args
                    ch |= bor!(L, op.dst, L, x)
                end
            elseif k === OP_STORE
                w = op.args[1]
                b = bnext(L, w, 1)
                while b != 0
                    ch |= bor!(C, b, L, op.args[2])
                    b = bnext(L, w, b + 1)
                end
            elseif k === OP_CALL
                d = op.dst
                if d != 0
                    if op.flag & R_FRESH != 0x00
                        s = p.siteof[d]
                        if !btest(L, d, s)
                            bset!(L, d, s)
                            ch = true
                        end
                        for i = 1:length(op.args)
                            op.aflags[i] & S_RET != 0x00 && (ch |= bor!(C, s, L, op.args[i]))
                        end
                        if op.flag & R_EXT != 0x00 && !btest(C, s, EXT)
                            bset!(C, s, EXT)
                            ch = true
                        end
                        ch |= bor!(L, d, C, s)
                    else
                        for i = 1:length(op.args)
                            op.aflags[i] & S_RET != 0x00 && (ch |= bor!(L, d, L, op.args[i]))
                        end
                        if op.flag & R_EXT != 0x00 && !btest(L, d, EXT)
                            bset!(L, d, EXT)
                            ch = true
                        end
                    end
                end
                for i = 1:length(op.args)
                    if op.aflags[i] & S_EXT != 0x00
                        b = bnext(L, op.args[i], 1)
                        while b != 0
                            if !btest(C, b, EXT)
                                bset!(C, b, EXT)
                                ch = true
                            end
                            b = bnext(L, op.args[i], b + 1)
                        end
                    end
                end
            end
        end
        ch || return nothing
        cch = true
        while cch
            cch = false
            for b = 1:u
                cch |= bck_close!(C, b, C)
            end
        end
        for v = 1:p.nvars
            bck_close!(L, v, C)
        end
    end
end

# Self-stores. In `a.x = y` with `a` an argument itself (not something loaded from it), everything
# that can be reached from `a` is reachable from the stored-to object, so storing a part of `a` there is
# not a new alias as far as any caller is concerned. Likewise for moving elements within one buffer.
# `origin[v]` is the variable of the load that `v`'s buffer was directly read from, if it is that buffer
# or a fresh one.
function bck_rootarg(p::BProgram, v::Int)
    while v > p.nargs
        v - p.nargs > p.nstmts && return 0
        stmt = p.ir.stmts.stmt[v - p.nargs]
        stmt isa PiNode && (stmt = stmt.val)
        if stmt isa SSAValue
            v = p.nargs + stmt.id
        elseif stmt isa Argument
            v = stmt.n
        else
            return 0
        end
    end
    return v
end

function bck_selfstores!(st::BState)
    (; p, L, X) = st
    origin = fill!(Vector{Int}(undef, p.nvars), 0)
    originarg = fill!(Vector{Int}(undef, p.nvars), 0)
    vartype(v) = v <= p.nargs ? widenconst_split(p.ir.argtypes[v]) :
                 v - p.nargs <= p.nstmts ? widenconst_split(p.ir.stmts.type[v - p.nargs]) : Any
    for j = 1:length(p.ops)
        op = p.ops[j]
        k = op.kind
        if k === OP_LOAD && op.flag === 0x01 && p.vbuf[op.dst]
            w = op.args[1]
            a = bck_rootarg(p, w)
            t = vartype(op.dst)
            if a != 0 && ismutabletype(vartype(a)) && (is_genericmemory_type(t) || is_genericmemoryref_type(t))
                origin[op.dst] = op.dst
                originarg[op.dst] = a
            elseif origin[w] != 0 && is_genericmemoryref_type(vartype(w))
                origin[op.dst] = origin[w]
            end
        elseif k === OP_COPY || k === OP_PHI
            o = 0
            for x in op.args
                p.vref[x] || continue # bits, such as an index
                bmeets(L, x, X, 1) || continue # fresh
                if origin[x] == 0 || (o != 0 && o != origin[x])
                    o = 0
                    break
                end
                o = origin[x]
            end
            origin[op.dst] = o
        elseif k === OP_STORE
            w, x = op.args[1], op.args[2]
            btest(L, x, EXT) && continue
            if op.flag === 0x01
                a = bck_rootarg(p, w)
                (a != 0 && isconcretetype(vartype(a)) && ismutabletype(vartype(a))) || continue
                bck_only_arg(p, L, x, 1 + a) || continue
                st.self[j] = 1 + a
                o = origin[x]
                st.selfok[j] = !p.vbuf[x] || !btest(L, x, 1 + a) || (o != 0 && originarg[o] == a)
            elseif op.flag === 0x02
                s = p.ops[j-1].args[1] # the load of the contents
                (origin[w] != 0 && origin[w] == origin[s]) || continue
                for a = 2:(1 + p.nargs)
                    if btest(L, x, a) && bck_only_arg(p, L, x, a)
                        st.self[j] = a
                        st.selfok[j] = true
                    end
                end
            end
        end
    end
    nothing
end

function bck_only_arg(p::BProgram, L::BitRows, x::Int, a::Int)
    btest(L, x, EXT) && return false
    for b = 2:(1 + p.nargs)
        b == a || !btest(L, x, b) || return false
    end
    return true
end

# Escaped sets, forward. An escape is never undone, not even by executing the allocation again.
function bck_escape_op!(st::BState, E::BitRows, j::Int)
    (; p, L, X) = st
    op = p.ops[j]
    if op.kind === OP_ESCAPE
        for x in op.args
            bor!(E, 1, L, x)
        end
    elseif op.kind === OP_STORE
        w, x = op.args[1], op.args[2]
        if bmeets(L, w, E, 1) || bmeets(L, w, X, 1) || bisempty(L, w)
            a = st.self[j]
            if a != 0
                had = btest(E, 1, a)
                bor!(E, 1, L, x)
                had || bclr!(E, 1, a)
            else
                bor!(E, 1, L, x)
            end
        end
    end
    nothing
end

function bck_escapes!(st::BState)
    (; p, Ein, Eout) = st
    blocks = p.ir.cfg.blocks
    nb = length(blocks)
    E = BitRows(1, universe(p))
    ch = true
    while ch
        ch = false
        for b = 1:nb
            st.reach[b] || continue
            bset!(Ein, b, EXT)
            for pred in blocks[b].preds
                pred == 0 || !st.reach[pred] || bor!(Ein, b, Eout, pred)
            end
            bcopy!(E, 1, Ein, b)
            for j in p.blocks[b]
                bck_escape_op!(st, E, j)
            end
            ch |= bor!(Eout, b, E, 1)
        end
    end
    nothing
end

# Direct points-to sets, and from them the buffers of each object. `L` alone cannot tell the buffer
# of a `Vector{String}` from the strings in it.
function bck_buffers!(st::BState)
    (; p, L, D, Cd, B) = st
    u = universe(p)
    # an escaped object may have been given any other contents meanwhile
    E = BitRows(1, u)
    for b = 1:length(p.blocks)
        st.reach[b] && bor!(E, 1, st.Eout, b)
    end
    for s = firstsite(p):u
        if btest(E, 1, s)
            bset!(Cd, s, EXT)
            bset!(B, s, EXT)
        end
    end
    ch = true
    while ch
        ch = false
        for op in p.ops
            k = op.kind
            if k === OP_ALLOC
                s = p.siteof[op.dst]
                ch |= !btest(D, op.dst, s); bset!(D, op.dst, s)
                for x in op.args
                    ch |= bor!(Cd, s, D, x)
                    p.vbuf[x] && (ch |= bck_addbuf!(st, s, x))
                end
            elseif k === OP_COPY || k === OP_PHI
                for x in op.args
                    ch |= bor!(D, op.dst, D, x)
                end
            elseif k === OP_LOAD
                w = op.args[1]
                ch |= bor!(D, op.dst, D, w)
                b = bnext(D, w, 1)
                while b != 0
                    ch |= bor!(D, op.dst, Cd, b)
                    b = bnext(D, w, b + 1)
                end
            elseif k === OP_STORE
                w, x = op.args[1], op.args[2]
                b = bnext(D, w, 1)
                while b != 0
                    ch |= bor!(Cd, b, D, x)
                    p.vbuf[x] && (ch |= bck_addbuf!(st, b, x))
                    b = bnext(D, w, b + 1)
                end
            elseif k === OP_CALL
                d = op.dst
                if d != 0
                    fresh = op.flag & R_FRESH != 0x00
                    s = fresh ? p.siteof[d] : 0
                    if fresh
                        ch |= !btest(D, d, s); bset!(D, d, s)
                        # the callee's other new objects carry the same loan
                        ch |= !btest(Cd, s, s); bset!(Cd, s, s)
                    end
                    M = fresh ? Cd : D
                    r = fresh ? s : d
                    for i = 1:length(op.args)
                        op.aflags[i] & S_RET != 0x00 && (ch |= bor!(M, r, L, op.args[i]))
                    end
                    if op.flag & R_EXT != 0x00
                        ch |= !btest(M, r, EXT); bset!(M, r, EXT)
                    end
                    if op.flag & R_TAINT != 0x00
                        ch |= !btest(B, s, EXT); bset!(B, s, EXT)
                    end
                end
                for i = 1:length(op.args)
                    f = op.aflags[i]
                    f & (S_MUT | S_EXT | S_TAINT) == 0x00 && continue
                    b = bnext(L, op.args[i], 1)
                    while b != 0
                        ch |= !btest(Cd, b, b); bset!(Cd, b, b)
                        if f & S_EXT != 0x00
                            ch |= !btest(Cd, b, EXT); bset!(Cd, b, EXT)
                        end
                        if f & S_TAINT != 0x00
                            ch |= !btest(B, b, EXT); bset!(B, b, EXT)
                        end
                        b = bnext(L, op.args[i], b + 1)
                    end
                end
            end
        end
    end
    nothing
end

# Record that the buffers in the value of `x` may be referenced directly by objects of site `a`.
function bck_addbuf!(st::BState, a::Int, x::Int)
    (; p, D, Cd, B) = st
    ch = false
    b = bnext(D, x, 1)
    while b != 0
        if b < firstsite(p)
            t = b
        elseif p.sitestr[b - firstsite(p) + 1]
            t = EXT # some header that wraps the string
        elseif p.sitebuf[b - firstsite(p) + 1] || btest(Cd, b, b)
            # `Cd(b) ∋ b` if a callee may have created objects, such as a buffer, with the loan of `b`
            t = b
        else
            t = 0
        end
        if t != 0 && !btest(B, a, t)
            bset!(B, a, t)
            ch = true
        end
        b = bnext(D, x, b + 1)
    end
    return ch
end

function bck_solve!(st::BState)
    bck_loans!(st)
    BORROWCK_SELF_STORE[] && bck_selfstores!(st)
    bck_escapes!(st)
    bck_buffers!(st)
    return st
end

function bck_block_of(p::BProgram, idx::Int)
    return block_for_inst(p.ir.cfg, idx)
end

###########
# summary #
###########

# Is there a path from the end of block `b` back to it?
function bck_in_cycle(p::BProgram, b::Int)
    blocks = p.ir.cfg.blocks
    seen = BitSet()
    work = Int[]
    append!(work, blocks[b].succs)
    while !isempty(work)
        s = pop!(work)
        s == b && return true
        (s == 0 || s in seen) && continue
        push!(seen, s)
        append!(work, blocks[s].succs)
    end
    return false
end

function bck_summarize(st::BState)
    (; p, L, D, B, X) = st
    u = universe(p)
    fs = firstsite(p)
    flags = fill!(Vector{UInt8}(undef, p.nargs), 0x00)
    # In how many ways does each site become visible outside of the frame?
    sinks = fill!(Vector{Int}(undef, u), 0)
    for b = 1:length(p.blocks)
        st.returns[b] || continue
        for j in p.blocks[b]
            op = p.ops[j]
            if op.kind === OP_ESCAPE || op.kind === OP_RET
                for x in op.args
                    bck_count!(sinks, L, x)
                end
            elseif op.kind === OP_STORE && bmeets(L, op.args[1], X, 1)
                bck_count!(sinks, L, op.args[2])
            end
        end
    end
    nret = 0
    allfresh = true
    res = 0x00
    for b = 1:length(p.blocks)
        st.returns[b] || continue
        E = BitRows(1, u)
        bcopy!(E, 1, st.Ein, b)
        for j in p.blocks[b]
            op = p.ops[j]
            if op.kind === OP_STORE
                w, x = op.args[1], op.args[2]
                a = bnext(L, w, 2)
                if a != 0 && a < fs
                    fl = S_MUT
                    if !bisempty(L, x)
                        self = st.self[j]
                        # Amendment 4: fresh memory must have one owner
                        fresh = true
                        t = bnext(L, x, 1)
                        while t != 0
                            if t < fs
                                t == self || (fresh = false)
                            elseif sinks[t] != 1
                                fresh = false
                            end
                            t = bnext(L, x, t + 1)
                        end
                        # one object, or executed at most once
                        fresh &= bck_rootarg(p, w) != 0 || !bck_in_cycle(p, b)
                        self != 0 && !st.selfok[j] && (fl |= S_TAINT)
                        if !fresh
                            fl |= S_EXT
                            p.vbuf[x] && (fl |= S_TAINT)
                        end
                    end
                    while a != 0 && a < fs
                        flags[a-1] |= fl
                        a = bnext(L, w, a + 1)
                    end
                end
            elseif op.kind === OP_CALL
                for i = 1:length(op.args)
                    f = op.aflags[i] & (S_EXT | S_TAINT | S_MUT)
                    f == 0x00 && continue
                    a = bnext(L, op.args[i], 2)
                    while a != 0 && a < fs
                        flags[a-1] |= f
                        a = bnext(L, op.args[i], a + 1)
                    end
                end
            elseif op.kind === OP_RET
                nret += 1
                for i = 1:p.nargs
                    btest(E, 1, 1 + i) && (flags[i] |= S_ESC)
                end
                if isempty(op.args) || !p.vref[op.args[1]]
                    allfresh = false
                    continue
                end
                v = op.args[1]
                t = bnext(L, v, 1)
                while t != 0
                    if t == EXT || btest(E, 1, t) && t >= fs
                        res |= R_EXT
                    elseif t < fs
                        flags[t-1] |= S_RET
                    end
                    t = bnext(L, v, t + 1)
                end
                a = bnext(D, v, 1)
                a == 0 && (allfresh = false)
                while a != 0
                    if a < fs || btest(E, 1, a) || !p.sitedrop[a - fs + 1]
                        allfresh = false
                        break
                    end
                    c = bnext(B, a, 1)
                    while c != 0
                        (c < fs || btest(E, 1, c)) && (res |= R_TAINT)
                        c = bnext(B, a, c + 1)
                    end
                    a = bnext(D, v, a + 1)
                end
                # `B` describes the object that an allocation defines, not others with the same loan
                bck_only_copies(p, v) || (res |= R_TAINT)
                # new objects in something that is not itself a fresh object
                t = bnext(L, v, fs)
                t != 0 && (res |= 0x80)
            end
            bck_escape_op!(st, E, j)
        end
    end
    if nret > 0 && allfresh
        res |= R_FRESH
    else
        res & 0x80 != 0x00 && (res |= R_EXT)
        res &= ~R_TAINT
    end
    return BorrowSummary(flags, res & 0x7f)
end

# Is the value of `v` exactly the result of an allocation, on every path?
function bck_only_copies(p::BProgram, v::Int)
    seen = BitSet()
    work = Int[v]
    def = fill!(Vector{Int}(undef, p.nvars), 0)
    for j = 1:length(p.ops)
        op = p.ops[j]
        op.dst == 0 || (def[op.dst] = def[op.dst] == 0 ? j : -1)
    end
    while !isempty(work)
        x = pop!(work)
        x in seen && continue
        push!(seen, x)
        def[x] > 0 || return false
        op = p.ops[def[x]]
        if op.kind === OP_COPY || op.kind === OP_PHI
            append!(work, op.args)
        elseif p.siteof[x] == 0
            return false
        end
    end
    return true
end

function bck_count!(sinks::Vector{Int}, L::BitRows, x::Int)
    t = bnext(L, x, 1)
    while t != 0
        sinks[t] += 1
        t = bnext(L, x, t + 1)
    end
end

###################
# drop placement  #
###################

struct BDrop
    site::Int  # variable of the allocation
    deep::Bool
    pos::Int   # after statement `pos`, or if negative, at the entry of block `-pos` (after its phi nodes)
end

# For each statement after which some site has no live loan any more: that statement and the sites that
# are live after it.
struct BLiveness
    entry::BitRows          # block -> sites with a live loan after the phi nodes
    cand::Vector{Vector{Int}} # statement -> sites that it uses for the last time
    after::BitRows
    afteridx::Vector{Int}   # statement -> row of `after`
end

function bck_op_uses(op::BOp)
    return op.kind === OP_PHI ? NO_VARS : op.args
end

function bck_liveness(st::BState)
    (; p, L) = st
    u = universe(p)
    fs = firstsite(p)
    blocks = p.ir.cfg.blocks
    nb = length(blocks)
    # only variables with a loan on a site matter
    track = fill!(Vector{Int}(undef, p.nvars), 0)
    vars = Int[]
    for v = 1:p.nvars
        if bnext(L, v, fs) != 0
            push!(vars, v)
            track[v] = length(vars)
        end
    end
    nt = length(vars)
    (nb * 2 + 2) * ((nt + 63) >> 6) > BCK_MAX_WORDS && return nothing
    livephi = BitRows(nb, max(nt, 1)) # live after the phi nodes
    liveout = BitRows(nb, max(nt, 1))
    row = BitRows(1, max(nt, 1))
    ch = true
    while ch
        ch = false
        for b = nb:-1:1
            st.reach[b] || continue
            for s in blocks[b].succs
                s == 0 && continue
                bcopy!(row, 1, livephi, s)
                for j in p.blocks[s]
                    op = p.ops[j]
                    op.kind === OP_PHI || break
                    track[op.dst] == 0 || bclr!(row, 1, track[op.dst])
                end
                for j in p.blocks[s]
                    op = p.ops[j]
                    op.kind === OP_PHI || break
                    for k = 1:length(op.args)
                        op.edges[k] == b && track[op.args[k]] != 0 && bset!(row, 1, track[op.args[k]])
                    end
                end
                bor!(liveout, b, row, 1)
            end
            bcopy!(row, 1, liveout, b)
            for j in reverse(p.blocks[b])
                op = p.ops[j]
                op.kind === OP_PHI && break
                op.dst == 0 || track[op.dst] == 0 || bclr!(row, 1, track[op.dst])
                for x in op.args
                    track[x] == 0 || bset!(row, 1, track[x])
                end
            end
            ch |= bor!(livephi, b, row, 1)
        end
    end
    # second walk, now counting loans
    entry = BitRows(nb, u)
    cand = Vector{Vector{Int}}(undef, p.nstmts)
    for i = 1:p.nstmts
        cand[i] = NO_VARS
    end
    afteridx = fill!(Vector{Int}(undef, p.nstmts), 0)
    afterdata = UInt64[]
    cnt = Vector{Int}(undef, u)
    live = BitRows(1, u)
    add(v) = begin
        track[v] == 0 && return
        btest(row, 1, track[v]) && return
        bset!(row, 1, track[v])
        t = bnext(L, v, fs)
        while t != 0
            (cnt[t] += 1) == 1 && bset!(live, 1, t)
            t = bnext(L, v, t + 1)
        end
    end
    del(v) = begin
        track[v] == 0 && return
        btest(row, 1, track[v]) || return
        bclr!(row, 1, track[v])
        t = bnext(L, v, fs)
        while t != 0
            (cnt[t] -= 1) == 0 && bclr!(live, 1, t)
            t = bnext(L, v, t + 1)
        end
    end
    for b = 1:nb
        st.reach[b] || continue
        fill!(cnt, 0)
        bfillrow!(live, 1, UInt64(0))
        bfillrow!(row, 1, UInt64(0))
        t = bnext(liveout, b, 1)
        while t != 0
            add(vars[t])
            t = bnext(liveout, b, t + 1)
        end
        r = p.blocks[b]
        j = last(r)
        while j >= first(r)
            p.ops[j].kind === OP_PHI && break
            idx = p.ops[j].idx
            # the ops of one statement
            i = j
            while i > first(r) && p.ops[i-1].idx == idx
                i -= 1
            end
            dead = Int[]
            for k = i:j
                op = p.ops[k]
                op.dst == 0 || bck_dead!(dead, st, cnt, op.dst)
                for x in op.args
                    bck_dead!(dead, st, cnt, x)
                end
            end
            if !isempty(dead)
                cand[idx] = dead
                append!(afterdata, live.data)
                afteridx[idx] = length(afterdata) ÷ live.w
            end
            for k = j:-1:i
                op = p.ops[k]
                op.dst == 0 || del(op.dst)
                for x in op.args
                    add(x)
                end
            end
            j = i - 1
        end
        bcopy!(entry, b, live, 1)
    end
    return BLiveness(entry, cand, BitRows(afterdata, live.w), afteridx)
end

function bck_dead!(dead::Vector{Int}, st::BState, cnt::Vector{Int}, v::Int)
    fs = firstsite(st.p)
    t = bnext(st.L, v, fs)
    while t != 0
        if cnt[t] == 0 && st.p.sitedrop[t - fs + 1] && !(t in dead)
            push!(dead, t)
        end
        t = bnext(st.L, v, t + 1)
    end
    nothing
end

mutable struct BPlacer
    const st::BState
    const lv::BLiveness
    const own::BitRows  # one row each
    const deep::BitRows
    const E::BitRows
    drops::Union{Nothing,Vector{BDrop}}
end

# Drop as many of the dead sites `cands` as possible. Live sites are in row `li` of `lr`.
function bck_try_drop!(q::BPlacer, cands::Vector{Int}, lr::BitRows, li::Int, pos::Int)
    (; st) = q
    (; p, B) = st
    fs = firstsite(p)
    u = universe(p)
    # objects that own buffers first, so that those can be dropped along with them
    for pass = 1:2, s in cands
        p.siteown[s - fs + 1] == (pass == 1) || continue
        (btest(q.own, 1, s) && !btest(q.E, 1, s) && !btest(lr, li, s)) || continue
        deep = p.siteown[s - fs + 1] && btest(q.deep, 1, s) && !bmeets(B, s, q.E, 1) &&
               !bmeets(B, s, lr, li) && !bmeets(B, s, st.X, 1)
        bck_apply_drop!(q, s, deep)
        q.drops === nothing || push!(q.drops, BDrop(sitevar(p, s), deep, pos))
    end
    nothing
end

function bck_apply_drop!(q::BPlacer, s::Int, deep::Bool)
    (; p, B) = q.st
    bclr!(q.own, 1, s)
    if deep
        b = bnext(B, s, 1)
        while b != 0
            bclr!(q.own, 1, b)
            b = bnext(B, s, b + 1)
        end
    end
    for d = firstsite(p):universe(p)
        btest(q.deep, 1, d) || continue
        if d == s || btest(B, d, s) || (deep && (btest(B, s, d) || bmeets(B, d, B, s)))
            bclr!(q.deep, 1, d)
        end
    end
    nothing
end

function bck_place_block!(q::BPlacer, b::Int)
    (; st, lv) = q
    (; p) = st
    fs = firstsite(p)
    bcopy!(q.E, 1, st.Ein, b)
    r = p.blocks[b]
    j = first(r)
    if st.returns[b]
        cands = Int[]
        s = bnext(q.own, 1, fs)
        while s != 0
            btest(lv.entry, b, s) || push!(cands, s)
            s = bnext(q.own, 1, s + 1)
        end
        isempty(cands) || bck_try_drop!(q, cands, lv.entry, b, -b)
    end
    while j <= last(r)
        op = p.ops[j]
        if (op.kind === OP_ALLOC || (op.kind === OP_CALL && op.flag & R_FRESH != 0x00)) &&
                p.sitedrop[p.siteof[op.dst] - fs + 1]
            s = p.siteof[op.dst]
            bset!(q.own, 1, s)
            bset!(q.deep, 1, s)
        end
        bck_escape_op!(st, q.E, j)
        if j == last(r) || p.ops[j+1].idx != op.idx
            c = lv.cand[op.idx]
            if !isempty(c) && st.returns[b] && op.kind !== OP_RET &&
                    !isa(p.ir.stmts.stmt[op.idx], Union{GotoIfNot,GotoNode}) # then at the entry of the successors
                bck_try_drop!(q, c, lv.after, lv.afteridx[op.idx], op.idx)
            end
        end
        j += 1
    end
    nothing
end

function bck_place_drops(st::BState)
    (; p) = st
    drops = BDrop[]
    any(p.sitedrop) || return drops
    lv = bck_liveness(st)
    lv === nothing && return drops
    u = universe(p)
    blocks = p.ir.cfg.blocks
    nb = length(blocks)
    ownout = BitRows(nb, u); deepout = BitRows(nb, u)
    for b = 1:nb # optimistic, so that ownership survives loops
        bfillrow!(ownout, b, typemax(UInt64)); bfillrow!(deepout, b, typemax(UInt64))
    end
    q = BPlacer(st, lv, BitRows(1, u), BitRows(1, u), BitRows(1, u), nothing)
    for round = 1:16
        ch = false
        for b = 1:nb
            st.reach[b] || continue
            bck_place_entry!(q, ownout, deepout, b)
            bck_place_block!(q, b)
            ch |= bdiffers(ownout, b, q.own, 1) | bdiffers(deepout, b, q.deep, 1)
            bcopy!(ownout, b, q.own, 1); bcopy!(deepout, b, q.deep, 1)
        end
        if !ch
            q.drops = drops
            for b = 1:nb
                st.reach[b] || continue
                bck_place_entry!(q, ownout, deepout, b)
                bck_place_block!(q, b)
            end
            return drops
        end
    end
    return drops
end

function bck_place_entry!(q::BPlacer, ownout::BitRows, deepout::BitRows, b::Int)
    p = q.st.p
    preds = p.ir.cfg.blocks[b].preds
    if b == 1 || isempty(preds)
        bfillrow!(q.own, 1, UInt64(0)); bfillrow!(q.deep, 1, UInt64(0))
        return
    end
    bfillrow!(q.own, 1, typemax(UInt64)); bfillrow!(q.deep, 1, typemax(UInt64))
    for pred in preds
        pred == 0 && (bfillrow!(q.own, 1, UInt64(0)); continue)
        q.st.reach[pred] || continue
        band!(q.own, 1, ownout, pred); band!(q.deep, 1, deepout, pred)
    end
    # the unused bits of the row were set too
    fs = firstsite(p)
    for s = 1:(fs - 1)
        bclr!(q.own, 1, s); bclr!(q.deep, 1, s)
    end
    for s = (universe(p) + 1):(q.own.w << 6)
        bclr!(q.own, 1, s); bclr!(q.deep, 1, s)
    end
    nothing
end

###########
# checker #
###########

# The validator. It shares no analysis code with the above: it takes the operations and the
# certificate (the sets L, C, D, Cd, B, Ein) as claims, verifies that they satisfy every constraint of
# the contract, computes liveness and ownership itself, and then examines each drop. What it
# trusts is the extraction of the operations, the type facts in `BProgram` (`vbuf`, `sitebuf`,
# `sitestr`, `sitedrop`) and the bit matrix primitives.

chk_subset(a::BitRows, i::Int, b::BitRows, j::Int) = begin
    @inbounds for k = 1:a.w
        a.data[(i - 1) * a.w + k] & ~b.data[(j - 1) * b.w + k] == UInt64(0) || return false
    end
    true
end
function chk_each(f, r::BitRows, i::Int)
    b = bnext(r, i, 1)
    while b != 0
        f(b) || return false
        b = bnext(r, i, b + 1)
    end
    return true
end

function chk_buf(p::BProgram, D::BitRows, Cd::BitRows, B::BitRows, a::Int, x::Int)
    p.vbuf[x] || return true
    fs = 2 + p.nargs
    return chk_each(D, x) do b
        if b < fs
            return btest(B, a, b)
        elseif p.sitestr[b - fs + 1]
            return btest(B, a, EXT)
        end
        return !(p.sitebuf[b - fs + 1] || btest(Cd, b, b)) || btest(B, a, b)
    end
end

# Do the claimed flow-insensitive sets satisfy the constraints?
function chk_sets(p::BProgram, L::BitRows, C::BitRows, D::BitRows, Cd::BitRows, B::BitRows)
    btest(L, p.extv, EXT) && btest(D, p.extv, EXT) && btest(Cd, EXT, EXT) || return false
    for i = 1:p.nargs
        p.vref[i] || continue
        btest(L, i, 1 + i) && btest(D, i, 1 + i) && btest(Cd, 1 + i, 1 + i) || return false
    end
    for v = 1:p.nvars
        chk_each(b -> chk_subset(C, b, L, v), L, v) || return false
    end
    for b = 1:(1 + p.nargs + length(p.sites))
        chk_each(c -> chk_subset(C, c, C, b), C, b) || return false
    end
    for op in p.ops
        k = op.kind
        if k === OP_ALLOC
            s = p.siteof[op.dst]
            btest(L, op.dst, s) && btest(D, op.dst, s) || return false
            for x in op.args
                chk_subset(L, x, C, s) && chk_subset(D, x, Cd, s) && chk_buf(p, D, Cd, B, s, x) || return false
            end
        elseif k === OP_COPY || k === OP_PHI || k === OP_LOAD
            for x in op.args
                chk_subset(L, x, L, op.dst) && chk_subset(D, x, D, op.dst) || return false
                k === OP_LOAD || continue
                chk_each(b -> chk_subset(Cd, b, D, op.dst), D, x) || return false
            end
        elseif k === OP_STORE
            w = op.args[1]; x = op.args[2]
            chk_each(b -> chk_subset(L, x, C, b), L, w) || return false
            chk_each(b -> chk_subset(D, x, Cd, b) && chk_buf(p, D, Cd, B, b, x), D, w) || return false
        elseif k === OP_CALL
            fresh = op.flag & R_FRESH != 0x00
            if op.dst != 0
                s = fresh ? p.siteof[op.dst] : 0
                for i = 1:length(op.args)
                    op.aflags[i] & S_RET != 0x00 || continue
                    x = op.args[i]
                    if fresh
                        chk_subset(L, x, C, s) && chk_subset(L, x, Cd, s) || return false
                    else
                        chk_subset(L, x, L, op.dst) && chk_subset(L, x, D, op.dst) || return false
                    end
                end
                if fresh
                    btest(L, op.dst, s) && btest(D, op.dst, s) && btest(Cd, s, s) || return false
                    op.flag & R_EXT == 0x00 || (btest(C, s, EXT) && btest(Cd, s, EXT)) || return false
                    op.flag & R_TAINT == 0x00 || btest(B, s, EXT) || return false
                else
                    op.flag & R_EXT == 0x00 || (btest(L, op.dst, EXT) && btest(D, op.dst, EXT)) || return false
                end
            end
            for i = 1:length(op.args)
                f = op.aflags[i]
                f & (S_MUT | S_EXT | S_TAINT) == 0x00 && continue
                chk_each(L, op.args[i]) do b
                    return btest(Cd, b, b) &&
                        (f & S_EXT == 0x00 || (btest(C, b, EXT) && btest(Cd, b, EXT))) &&
                        (f & S_TAINT == 0x00 || btest(B, b, EXT))
                end || return false
            end
        end
    end
    return true
end

# `E` after operation `op`. Argument loans are external whether or not they are in `E`.
function chk_escape!(p::BProgram, L::BitRows, E::BitRows, op::BOp)
    if op.kind === OP_ESCAPE
        for x in op.args
            bor!(E, 1, L, x)
        end
    elseif op.kind === OP_STORE
        w = op.args[1]
        local_only = !bisempty(L, w) && chk_each(b -> b > 1 + p.nargs && !btest(E, 1, b), L, w)
        local_only || bor!(E, 1, L, op.args[2])
    end
    nothing
end

function chk_escapes(p::BProgram, L::BitRows, Cd::BitRows, Ein::BitRows, reach::Vector{Bool})
    u = 1 + p.nargs + length(p.sites)
    E = BitRows(1, u); S = BitRows(1, u)
    for s = (2 + p.nargs):u
        bset!(S, 1, s)
    end
    for b = 1:length(p.blocks)
        reach[b] || continue
        btest(Ein, b, EXT) || return false
        bcopy!(E, 1, Ein, b)
        for j in p.blocks[b]
            chk_escape!(p, L, E, p.ops[j])
        end
        chk_each(s -> s < 2 + p.nargs || btest(Cd, s, EXT), E, 1) || return false
        band!(E, 1, S, 1)
        for s in p.ir.cfg.blocks[b].succs
            s == 0 || chk_subset(E, 1, Ein, s) || return false
        end
    end
    return true
end

# Live variables at the end of each block (operands of phi nodes are used on the edge)
function chk_liveout(p::BProgram, reach::Vector{Bool})
    nb = length(p.blocks)
    livein = BitRows(nb, p.nvars) # before the phi nodes
    liveout = BitRows(nb, p.nvars)
    row = BitRows(1, p.nvars)
    work = Int[b for b in 1:nb if reach[b]]
    while !isempty(work)
        b = pop!(work)
        bcopy!(row, 1, liveout, b)
        for j in reverse(p.blocks[b])
            op = p.ops[j]
            op.dst == 0 || bclr!(row, 1, op.dst)
            op.kind === OP_PHI && continue
            for x in op.args
                bset!(row, 1, x)
            end
        end
        bor!(livein, b, row, 1)
        for pred in p.ir.cfg.blocks[b].preds
            (pred == 0 || !reach[pred]) && continue
            ch = bor!(liveout, pred, livein, b)
            for j in p.blocks[b]
                op = p.ops[j]
                op.kind === OP_PHI || break
                for k = 1:length(op.args)
                    if op.edges[k] == pred && !btest(liveout, pred, op.args[k])
                        bset!(liveout, pred, op.args[k])
                        ch = true
                    end
                end
            end
            ch && !(pred in work) && push!(work, pred)
        end
    end
    return liveout
end

"""
    bck_check_drops(p, L, C, D, Cd, B, Ein, reach, drops) -> Vector{Bool} or nothing

Validate `drops` against the certificate. Returns which drops are accepted, or `nothing` if the
certificate itself is invalid, in which case nothing may be dropped.
"""
function bck_check_drops(p::BProgram, L::BitRows, C::BitRows, D::BitRows, Cd::BitRows, B::BitRows,
                         Ein::BitRows, reach::Vector{Bool}, drops::Vector{BDrop})
    chk_sets(p, L, C, D, Cd, B) || return nothing
    reach[1] || return nothing
    for b = 1:length(p.blocks), s in p.ir.cfg.blocks[b].succs # `reach` must be closed
        reach[b] && s != 0 && !reach[s] && return nothing
    end
    chk_escapes(p, L, Cd, Ein, reach) || return nothing
    u = 1 + p.nargs + length(p.sites)
    nb = length(p.blocks)
    ok = fill!(Vector{Bool}(undef, length(drops)), true)
    byblock = Vector{Vector{Int}}(undef, nb) # drops of each block, in the order they are executed
    for b = 1:nb
        byblock[b] = Int[]
    end
    for i = 1:length(drops)
        d = drops[i]
        s = 1 <= d.site <= p.nvars ? p.siteof[d.site] : 0
        if s == 0 || !p.sitedrop[s - 1 - p.nargs]
            ok[i] = false
            continue
        end
        b = d.pos < 0 ? -d.pos : block_for_inst(p.ir.cfg, d.pos)
        if d.pos > 0 && isa(p.ir.stmts.stmt[d.pos], Union{ReturnNode,GotoNode,GotoIfNot,PhiNode})
            ok[i] = false
            continue
        end
        push!(byblock[b], i)
    end
    # the freed sets F
    F = BitRows(length(drops), u)
    for i = 1:length(drops)
        ok[i] || continue
        s = p.siteof[drops[i].site]
        bset!(F, i, s)
        drops[i].deep && bor!(F, i, B, s)
    end
    # liveness
    liveout = chk_liveout(p, reach)
    row = BitRows(1, p.nvars)
    for b = 1:nb
        (reach[b] && !isempty(byblock[b])) || continue
        bcopy!(row, 1, liveout, b)
        chk(pos) = for i in byblock[b]
            if drops[i].pos == pos && ok[i]
                ok[i] = chk_each(v -> !bmeets(L, v, F, i), row, 1)
            end
        end
        last = 0
        for j in reverse(p.blocks[b])
            op = p.ops[j]
            op.kind === OP_PHI && break
            op.idx == last || chk(op.idx)
            last = op.idx
            op.dst == 0 || bclr!(row, 1, op.dst)
            for x in op.args
                bset!(row, 1, x)
            end
        end
        chk(-b)
        # a drop after a statement without operations was not looked at above
        for i in byblock[b]
            pos = drops[i].pos
            pos < 0 && continue
            any(j -> p.ops[j].idx == pos, p.blocks[b]) || (ok[i] = false)
        end
    end
    # ownership, which depends on which drops are executed
    ownout = BitRows(nb, u); deepout = BitRows(nb, u)
    own = BitRows(1, u); deep = BitRows(1, u); E = BitRows(1, u); T = BitRows(1, u)
    for s = (2 + p.nargs):u
        bset!(T, 1, s)
    end
    while true
        for b = 1:nb
            bcopy!(ownout, b, T, 1); bcopy!(deepout, b, T, 1)
        end
        stable = false
        rejected = false
        while !rejected
            final = stable
            stable = true
            for b = 1:nb
                reach[b] || continue
                bfillrow!(own, 1, UInt64(0)); bfillrow!(deep, 1, UInt64(0))
                preds = p.ir.cfg.blocks[b].preds
                if b != 1 && !isempty(preds) && !(0 in preds)
                    bcopy!(own, 1, T, 1); bcopy!(deep, 1, T, 1)
                    for pred in preds
                        reach[pred] || continue
                        band!(own, 1, ownout, pred); band!(deep, 1, deepout, pred)
                    end
                end
                bcopy!(E, 1, Ein, b)
                rejected |= final && !chk_drops_at!(ok, p, B, own, deep, E, F, drops, byblock[b], -b)
                final || chk_apply_at!(ok, p, B, own, deep, F, drops, byblock[b], -b)
                for j in p.blocks[b]
                    op = p.ops[j]
                    if op.kind === OP_ALLOC || (op.kind === OP_CALL && op.flag & R_FRESH != 0x00)
                        bset!(own, 1, p.siteof[op.dst]); bset!(deep, 1, p.siteof[op.dst])
                    end
                    chk_escape!(p, L, E, op)
                    if j == last(p.blocks[b]) || p.ops[j+1].idx != op.idx
                        if final
                            rejected |= !chk_drops_at!(ok, p, B, own, deep, E, F, drops, byblock[b], op.idx)
                        else
                            chk_apply_at!(ok, p, B, own, deep, F, drops, byblock[b], op.idx)
                        end
                    end
                end
                if !final && (bdiffers(ownout, b, own, 1) || bdiffers(deepout, b, deep, 1))
                    stable = false
                    bcopy!(ownout, b, own, 1); bcopy!(deepout, b, deep, 1)
                end
            end
            final && !rejected && return ok
        end
        # Without the rejected drops the other ones see different ownership: start over. Each round
        # rejects at least one drop.
    end
end

function chk_apply_at!(ok::Vector{Bool}, p::BProgram, B::BitRows, own::BitRows, deep::BitRows,
                       F::BitRows, drops::Vector{BDrop}, here::Vector{Int}, pos::Int)
    for i in here
        (drops[i].pos == pos && ok[i]) || continue
        chk_consume!(p, B, own, deep, F, i)
    end
    nothing
end

function chk_consume!(p::BProgram, B::BitRows, own::BitRows, deep::BitRows, F::BitRows, i::Int)
    chk_each(F, i) do s
        bclr!(own, 1, s)
        true
    end
    for d = (2 + p.nargs):(1 + p.nargs + length(p.sites))
        (btest(F, i, d) || bmeets(B, d, F, i)) && bclr!(deep, 1, d)
    end
    nothing
end

function chk_drops_at!(ok::Vector{Bool}, p::BProgram, B::BitRows, own::BitRows, deep::BitRows, E::BitRows,
                       F::BitRows, drops::Vector{BDrop}, here::Vector{Int}, pos::Int)
    allok = true
    for i in here
        (drops[i].pos == pos && ok[i]) || continue
        s = p.siteof[drops[i].site]
        good = btest(own, 1, s) && (!drops[i].deep || btest(deep, 1, s)) &&
            chk_each(b -> b > 1 + p.nargs && !btest(E, 1, b), F, i)
        if good
            chk_consume!(p, B, own, deep, F, i)
        else
            ok[i] = false
            allok = false
        end
    end
    return allok
end

function bck_validated_drops(st::BState, drops::Vector{BDrop})
    isempty(drops) && return drops
    ok = bck_check_drops(st.p, st.L, st.C, st.D, st.Cd, st.B, st.Ein, st.reach, drops)
    if ok === nothing
        BORROWCK_DEBUG[] && throw(ErrorException("borrowck: the certificate is invalid"))
        return BDrop[]
    end
    all(ok) && return drops
    BORROWCK_DEBUG[] && throw(ErrorException("borrowck: the checker rejected a drop"))
    good = BDrop[]
    for i = 1:length(drops)
        ok[i] && push!(good, drops[i])
    end
    return good
end

#############
# insertion #
#############

function bck_drop_expr(mi::MethodInstance, deep::Bool, ssa::SSAValue)
    name = deep ? :jl_own_drop_deep : :jl_own_drop
    return Expr(:foreigncall, Expr(:tuple, QuoteNode(name)), Nothing, Core.svec(Any), 0,
                QuoteNode(Core.svec(mi.def, 1, :ccall)), ssa)
end

function bck_insert_drops!(p::BProgram, mi::MethodInstance, drops::Vector{BDrop})
    ir = p.ir
    isempty(drops) && return ir
    for d in drops
        ssa = SSAValue(d.site - p.nargs)
        newinst = NewInstruction(bck_drop_expr(mi, d.deep, ssa), Nothing, NoCallInfo(), nothing,
                                 IR_FLAG_NOTHROW | IR_FLAG_TERMINATES | IR_FLAG_NOUB | IR_FLAG_NORTCALL)
        if d.pos > 0
            insert_node!(ir, SSAValue(d.pos), newinst, #=attach_after=#true)
        else
            stmts = ir.cfg.blocks[-d.pos].stmts
            at = 0
            for i in stmts
                stmt = ir.stmts.stmt[i]
                if !(stmt isa PhiNode || stmt === nothing)
                    at = i
                    break
                end
            end
            if at == 0
                insert_node!(ir, SSAValue(last(stmts)), newinst, #=attach_after=#true)
            else
                insert_node!(ir, SSAValue(at), newinst)
            end
        end
    end
    return compact!(ir)
end

###############
# annotations #
###############

const M_NONE   = 0x00
const M_BORROW = 0x01
const M_MUT    = 0x02
const M_MOVE   = 0x03
const M_STATIC = 0x04

struct BorrowAnnotation
    args::Vector{UInt8} # `M_*`
    ret::Int            # 0: not stated, -1: fresh, -2: static, n: borrows from argument n
    error::String       # why the annotation makes no sense, or ""
end

struct BorrowViolation
    rule::Symbol
    msg::String
    idx::Int
end

function bck_meta(meta::Vector{Expr}, what::Symbol)
    for m in meta
        for a in m.args
            a === what && return a
            isexpr(a, what) && return a
        end
    end
    return nothing
end

"""
    bck_annotation(meta, slotnames, nargs) -> BorrowAnnotation or nothing

Decode the ownership signature in the `meta` of a method body: `Expr(:meta, :own, name, mode, name, mode, ...)`,
which is what `@own` emits, or `Expr(:meta, Expr(:own, name, mode, ...))`, which JuliaLowering does not accept.
"""
function bck_annotation(meta::Vector{Expr}, slotnames::Vector{Symbol}, nargs::Int)
    parts = nothing
    for m in meta
        for k = 1:length(m.args)
            a = m.args[k]
            isa(a, QuoteNode) && (a = a.value)
            if k == 1 && a === :own
                parts = m.args[2:end]
            elseif isexpr(a, :own)
                parts = a.args
            end
        end
    end
    parts === nothing && return nothing
    args = fill!(Vector{UInt8}(undef, nargs), M_NONE)
    ret = 0
    err = ""
    unq(@nospecialize x) = x isa QuoteNode ? x.value : x
    argnum(@nospecialize name) = begin
        for i = 1:nargs
            slotnames[i] === name && return i
        end
        return 0
    end
    isodd(length(parts)) && (err = "malformed @own signature")
    for k = 1:2:(length(parts) - 1)
        name = unq(parts[k])
        mode = unq(parts[k+1])
        if name === :ret
            if mode === :fresh
                ret = -1
            elseif mode === :static
                ret = -2
            else
                ret = argnum(mode)
                ret == 0 && (err = "@own: `ret` names no argument")
            end
        else
            i = argnum(name)
            m = mode === :borrow ? M_BORROW : mode === :mut ? M_MUT : mode === :move ? M_MOVE :
                mode === :static ? M_STATIC : M_NONE
            if i == 0
                err = "@own names no argument of the method"
            elseif m === M_NONE
                err = "@own: unknown mode"
            else
                args[i] = m
            end
        end
    end
    return BorrowAnnotation(args, ret, err)
end

# What a caller within the same recursive cycle may assume while the cycle is checked
function bck_assumption(a::BorrowAnnotation)
    n = length(a.args)
    flags = Vector{UInt8}(undef, n)
    for i = 1:n
        m = a.args[i]
        f = m === M_BORROW ? 0x00 : m === M_MUT ? S_MUT : m === M_MOVE ? S_ESC | S_MOVE : S_ESC
        # `:fresh` promises nothing about what the new object refers to
        if a.ret == 0 || a.ret == -1 || a.ret == i
            f |= S_RET
        end
        flags[i] = f
    end
    res = a.ret == 0 || a.ret == -2 ? R_EXT : a.ret == -1 ? R_FRESH | R_EXT : 0x00
    return BorrowSummary(flags, res)
end

# Does the body, as summarized, keep the promises of its signature? Must imply that `s` is at least as
# strong as `bck_assumption(a)`.
function bck_check_annotation(a::BorrowAnnotation, s::Union{Nothing,BorrowSummary}, vs::Vector{BorrowViolation})
    if a.error != ""
        push!(vs, BorrowViolation(:own_signature, a.error, 0))
        return false
    end
    if s === nothing
        push!(vs, BorrowViolation(:own_signature,
            "@own: the body cannot be checked, because it has an exception handler or is too large", 0))
        return false
    end
    n = length(vs)
    for i = 1:length(a.args)
        m = a.args[i]
        f = s.args[i]
        if m === M_BORROW || m === M_MUT
            f & S_ESC == 0x00 || push!(vs, BorrowViolation(:own_signature,
                m === M_BORROW ? "@own: a `:borrow` argument escapes" : "@own: a `:mut` argument escapes", i))
            f & (S_EXT | S_TAINT) == 0x00 || push!(vs, BorrowViolation(:own_signature,
                "@own: a reference that is not fresh is stored into a `:borrow` or `:mut` argument", i))
        end
        if m === M_BORROW
            f & S_MUT == 0x00 || push!(vs, BorrowViolation(:own_signature,
                "@own: a reference is stored into a `:borrow` argument", i))
        end
        if a.ret == -2 || (a.ret > 0 && a.ret != i)
            f & S_RET == 0x00 || push!(vs, BorrowViolation(:own_signature,
                "@own: the result may borrow from an argument that `ret` does not name", i))
        end
    end
    if a.ret == -1
        s.res & R_FRESH != 0x00 && s.res & R_TAINT == 0x00 || push!(vs, BorrowViolation(:own_signature,
            "@own: the result is not a fresh, uniquely owned object", 0))
    elseif a.ret > 0
        s.res & (R_EXT | R_FRESH) == 0x00 || push!(vs, BorrowViolation(:own_signature,
            "@own: the result may be something other than a borrow of the argument named by `ret`", 0))
    end
    return length(vs) == n
end

# The summary to publish: what was inferred, but callers lose `:move` and `:static` arguments as stated.
function bck_publish(a::BorrowAnnotation, s::BorrowSummary)
    flags = copy(s.args)
    for i = 1:length(flags)
        a.args[i] === M_MOVE && (flags[i] |= S_ESC | S_MOVE)
        a.args[i] === M_STATIC && (flags[i] |= S_ESC)
    end
    return BorrowSummary(flags, s.res)
end

###############
# strict mode #
###############

# `ops` that use variable `v` after statement `idx`, for messages
function bck_later_use(p::BProgram, v::Int, idx::Int)
    best = 0
    for j = 1:length(p.ops)
        op = p.ops[j]
        v in op.args || continue
        if op.idx > idx
            return j
        elseif best == 0
            best = j
        end
    end
    return best
end

# Call `f(j, live)` for every op with the row of the variables that are live after it.
function bck_each_live(@specialize(f), p::BProgram, reach::Vector{Bool})
    liveout = chk_liveout(p, reach)
    row = BitRows(1, p.nvars)
    for b = 1:length(p.blocks)
        reach[b] || continue
        bcopy!(row, 1, liveout, b)
        for j in reverse(p.blocks[b])
            op = p.ops[j]
            f(j, row)
            op.dst == 0 || bclr!(row, 1, op.dst)
            op.kind === OP_PHI && continue
            for x in op.args
                bset!(row, 1, x)
            end
        end
    end
    nothing
end

function bck_strict(st::BState)
    vs = BorrowViolation[]
    p = st.p
    bck_strict_dead!(vs, st)
    bck_strict_exclusive!(vs, st)
    bck_strict_escape!(vs, st)
    return vs
end

# No use of a value after it was moved or dropped, and only owned values can be dropped.
function bck_strict_dead!(vs::Vector{BorrowViolation}, st::BState)
    (; p, L, D) = st
    any(m -> m.kind === :move || m.kind === :drop!, p.markers) || return
    fs = firstsite(p)
    E = BitRows(1, universe(p))
    for m in p.markers
        m.kind === :drop! || continue
        b = bck_block_of(p, m.idx)
        st.reach[b] || continue
        bcopy!(E, 1, st.Ein, b)
        for j in p.blocks[b]
            p.ops[j].idx > m.idx && break
            bck_escape_op!(st, E, j)
        end
        owned = !bisempty(D, m.var)
        s = bnext(D, m.var, 1)
        while s != 0
            owned &= s >= fs && !btest(E, 1, s) && p.sitedrop[s - fs + 1]
            s = bnext(D, m.var, s + 1)
        end
        owned || push!(vs, BorrowViolation(:drop_not_owned,
            "`drop!` of a value that this function does not exclusively own", m.idx))
    end
    for m in p.markers
        m.kind === :move || m.kind === :drop! || continue
        # What aliases `x`, other than through the new owner? That one may well make it reachable
        # from a global, which can still be used.
        cut = m.kind === :move ? bck_cut_loans(st, m) : L
        cut === nothing && continue
        bck_each_live(p, st.reach) do j, live
            op = p.ops[j]
            # look at the state after the last op of the statement
            m.idx == op.idx && (j == length(p.ops) || p.ops[j+1].idx != op.idx) || return
            v = bnext(live, 1, 1)
            while v != 0
                if v != m.dst && v != p.extv && (bck_meets_local(cut, v, D, m.var, 2) ||
                        # moving a container moves the allocations of this function that are in it
                        (m.kind === :move && bck_meets_local(cut, v, L, m.var, fs)))
                    u = bck_later_use(p, v, m.idx)
                    uop = u == 0 ? op : p.ops[u]
                    if m.kind === :move
                        push!(vs, BorrowViolation(:use_after_move, "value used after it was moved", uop.idx))
                    elseif uop.kind === OP_RET
                        push!(vs, BorrowViolation(:return_of_dropped,
                            "returning a value, or a borrow of a value, that was dropped", uop.idx))
                    elseif any(n -> n.kind === :drop! && n.idx == uop.idx, p.markers)
                        push!(vs, BorrowViolation(:double_drop, "value dropped twice", uop.idx))
                    else
                        push!(vs, BorrowViolation(:use_after_drop, "value used after it was dropped", uop.idx))
                    end
                    return
                end
                v = bnext(live, 1, v + 1)
            end
        end
    end
    nothing
end

# Do the loans of `v` include a site that `x` may directly be?
function bck_meets_local(L::BitRows, v::Int, D::BitRows, x::Int, fs::Int)
    s = bnext(D, x, fs)
    while s != 0
        btest(L, v, s) && return true
        s = bnext(D, x, s + 1)
    end
    return false
end

# The loans if the result of the statement of marker `m` was unrelated to its operand
function bck_cut_loans(st::BState, m::BMarker)
    p = st.p
    ops = BOp[]
    for op in p.ops
        if op.idx != m.idx
            push!(ops, op)
        elseif m.dst != 0 && op.dst == m.dst
            push!(ops, BOp(OP_COPY, 0x00, op.idx, op.dst, Int[p.extv], NO_FLAGS, NO_EDGES))
        elseif op.kind === OP_ESCAPE
            push!(ops, BOp(OP_USE, 0x00, op.idx, 0, op.args, NO_FLAGS, NO_EDGES))
        elseif op.kind === OP_CALL
            vs = Int[]; fl = UInt8[]
            for i = 1:length(op.args)
                op.args[i] == m.var && continue
                push!(vs, op.args[i]); push!(fl, op.aflags[i])
            end
            push!(ops, BOp(op.kind, op.flag, op.idx, op.dst, vs, fl, op.edges))
        else
            push!(ops, op)
        end
    end
    p2 = BProgram(p.ir, p.nargs, p.nstmts, p.extv, p.nvars, ops, p.blocks, p.vref, p.vbuf, p.sites,
                  p.siteof, p.sitedrop, p.sitebuf, p.sitestr, p.siteown, p.markers)
    cut = BState(p2)
    cut === nothing && return nothing
    bck_loans!(cut)
    return cut.L
end

# The variables that hold what came through the borrow of marker `m`
function bck_derived(st::BState, m::BMarker)
    p = st.p
    der = fill!(Vector{Bool}(undef, p.nvars), false)
    m.dst == 0 || (der[m.dst] = true)
    ch = true
    while ch
        ch = false
        for op in p.ops
            if op.kind === OP_STORE && der[op.args[2]]
                # so does whatever it is stored in
                for v = 1:p.nvars
                    if !der[v] && bmeets(st.D, v, st.D, op.args[1])
                        der[v] = ch = true
                    end
                end
            end
            (op.dst == 0 || der[op.dst]) && continue
            if any(x -> der[x], op.args) && bmeets(st.L, op.dst, st.D, m.var)
                der[op.dst] = ch = true
            end
        end
    end
    return der
end

# While the result of `borrow_mut(x)` is live, `x` is only used through it, and no other borrow of `x` is live.
function bck_strict_exclusive!(vs::Vector{BorrowViolation}, st::BState)
    p = st.p
    for m in p.markers
        m.kind === :borrow_mut || continue
        # loans of everything that does not come through this borrow
        cut = bck_cut_loans(st, m)
        cut === nothing && continue
        # everything that does
        der = bck_derived(st, m)
        # other borrows of the same value, apart from those that this one was derived from or that are
        # derived from it
        others = fill!(Vector{Bool}(undef, p.nvars), false)
        for n in p.markers
            (n.kind === :borrow || n.kind === :borrow_mut) && n.idx != m.idx && !der[n.var] &&
                bmeets(st.D, n.var, st.D, m.var) || continue
            nder = bck_derived(st, n)
            nder[m.var] && continue
            for v = 1:p.nvars
                others[v] |= nder[v] && !der[v]
            end
        end
        found = 0
        bck_each_live(p, st.reach) do j, live
            op = p.ops[j]
            op.idx == m.idx && return
            op.kind === OP_PHI && return
            held = false
            v = bnext(live, 1, 1)
            other = false
            while v != 0
                der[v] && v != op.dst && (held = true)
                others[v] && v != op.dst && (other = true)
                v = bnext(live, 1, v + 1)
            end
            held || return
            other && (found = op.idx)
            for x in op.args
                if bck_meets_local(cut, x, st.D, m.var, 2)
                    found = op.idx
                end
            end
        end
        found == 0 || push!(vs, BorrowViolation(:aliased_mut,
            "value used while a mutable borrow of it is live", found))
    end
    nothing
end

# Every allocation of the function is dropped, returned or moved, but not leaked to unknown code.
function bck_strict_escape!(vs::Vector{BorrowViolation}, st::BState)
    (; p, L) = st
    fs = firstsite(p); u = universe(p)
    u < fs && return
    nb = length(p.blocks)
    moved = BitRows(1, u); movedout = BitRows(nb, u); E = BitRows(1, u); new = BitRows(1, u)
    for b = 1:nb
        bfillrow!(movedout, b, typemax(UInt64))
    end
    for final in (false, true)
        ch = true
        while ch
            ch = false
            for b = 1:nb
                st.reach[b] || continue
                preds = p.ir.cfg.blocks[b].preds
                bfillrow!(moved, 1, b == 1 || isempty(preds) ? UInt64(0) : typemax(UInt64))
                for pred in preds
                    pred != 0 && st.reach[pred] && band!(moved, 1, movedout, pred)
                end
                bcopy!(E, 1, st.Ein, b)
                for j in p.blocks[b]
                    op = p.ops[j]
                    if op.dst != 0 && p.siteof[op.dst] != 0
                        bclr!(moved, 1, p.siteof[op.dst])
                    end
                    for m in p.markers # these come before the escape that a `:move` argument implies
                        m.kind === :move && m.idx == op.idx && bor!(moved, 1, L, m.var)
                    end
                    if final && st.returns[b]
                        bcopy!(new, 1, E, 1)
                        bck_escape_op!(st, new, j)
                        s = bnext(new, 1, fs)
                        while s != 0
                            if !btest(E, 1, s) && !btest(moved, 1, s) && sitevar(p, s) != p.nargs + op.idx
                                push!(vs, BorrowViolation(:escape,
                                    "an owned allocation escapes to unknown memory without being returned or moved",
                                    op.idx))
                                break
                            end
                            s = bnext(new, 1, s + 1)
                        end
                    end
                    bck_escape_op!(st, E, j)
                end
                if bdiffers(movedout, b, moved, 1)
                    bcopy!(movedout, b, moved, 1)
                    ch = true
                end
            end
            final && break
        end
    end
    nothing
end

##########
# driver #
##########

mutable struct BFrame
    const mi::MethodInstance
    const src::CodeInfo
    const result::Union{Nothing,InferenceResult}
    const opt::Union{Nothing,OptimizationState} # where to store the changed IR
    ir::IRCode
    const strict::Bool
    const annot::Union{Nothing,BorrowAnnotation}
    st::Union{Nothing,BState}
    summary::Union{Nothing,BorrowSummary}
    violations::Vector{BorrowViolation}
    done::Bool
end

function BFrame(mi::MethodInstance, src::CodeInfo, ir::IRCode, result=nothing, opt=nothing)
    nargs = Int(src.nargs)
    return BFrame(mi, src, result, opt, ir, bck_meta(ir.meta, :borrowck) !== nothing,
                  bck_annotation(ir.meta, src.slotnames, nargs), nothing, nothing, BorrowViolation[], false)
end

bck_frame_ci(fr::BFrame) =
    (r = fr.result; r isa InferenceResult && isdefined(r, :ci) ? r.ci : nothing)

struct BLookup
    known::IdDict{CodeInstance,BorrowSummary}
end
function (lk::BLookup)(ci::CodeInstance)
    s = get(lk.known, ci, nothing)
    s === nothing || return s
    return bck_cached_summary(ci)
end

function bck_analyze(fr::BFrame, lookup::BLookup)
    p = bck_extract(fr.ir, Int(fr.src.nargs), lookup)
    p === nothing && return nothing
    st = BState(p)
    st === nothing && return nothing
    return bck_solve!(st)
end

function bck_analyze!(fr::BFrame, lookup::BLookup)
    fr.st = st = bck_analyze(fr, lookup)
    fr.summary = st === nothing ? nothing : bck_summarize(st)
    empty!(fr.violations)
    a = fr.annot
    if a !== nothing
        if bck_check_annotation(a, fr.summary, fr.violations)
            fr.summary = bck_publish(a, fr.summary::BorrowSummary)
        else
            fr.summary = nothing # no summary: everything escapes
        end
    end
    nothing
end

"""
    borrowck_frames!(frames::Vector{BFrame}, cycle::Bool)

Check the bodies in `frames`, attach a summary to each, insert drops, and replace the bodies of
`@borrowck` methods that are in violation. If `cycle`, the frames may call each other recursively.
"""
function borrowck_frames!(frames::Vector{BFrame}, cycle::Bool)
    known = IdDict{CodeInstance,BorrowSummary}()
    if cycle
        # Assume the signatures of the annotated methods, and commit if all bodies keep them. The
        # summaries that are then inferred are at least as strong. This is an induction over the
        # depth of the recursion.
        assumed = IdDict{CodeInstance,BorrowSummary}()
        for fr in frames
            ci = bck_frame_ci(fr)
            a = fr.annot
            (a === nothing || ci === nothing || a.error != "") && continue
            assumed[ci] = bck_assumption(a)
        end
        if !isempty(assumed)
            allok = true
            for fr in frames
                fr.annot === nothing && continue
                bck_analyze!(fr, BLookup(assumed))
                if !isempty(fr.violations)
                    allok = false
                    break
                end
            end
            for fr in frames
                fr.annot === nothing && continue
                if allok
                    fr.done = true
                    ci = bck_frame_ci(fr); s = fr.summary
                    ci === nothing || s === nothing || (known[ci] = s)
                else
                    fr.st = nothing
                    fr.summary = nothing
                    empty!(fr.violations)
                end
            end
        end
    end
    # Everything else is processed in order, using only facts that are already established.
    lookup = BLookup(known)
    for fr in frames
        fr.done && continue
        bck_analyze!(fr, lookup)
        fr.done = true
        ci = bck_frame_ci(fr); s = fr.summary
        ci === nothing || s === nothing || (known[ci] = s)
    end
    for fr in frames
        st = fr.st
        if fr.strict && bck_reject_if_violated!(fr)
            continue
        end
        s = fr.summary; r = fr.result
        s === nothing || r === nothing || stack_analysis_result!(r, s)
        if st !== nothing && (BORROWCK_INSERT[] || BORROWCK_DEBUG[])
            drops = bck_validated_drops(st, bck_place_drops(st))
            if BORROWCK_INSERT[] && !isempty(drops)
                fr.ir = bck_insert_drops!(st.p, fr.mi, drops)
                bck_set_ir!(fr)
            end
        end
    end
    nothing
end

function bck_set_ir!(fr::BFrame)
    opt = fr.opt
    opt === nothing && return
    res = opt.optresult
    res === nothing || (res.ir = fr.ir)
    nothing
end

function bck_line(ir::IRCode, idx::Int)
    1 <= idx <= length(ir.stmts) || return 0
    return source_location(ir.debuginfo, idx).line
end

function bck_all_violations(fr::BFrame)
    vs = copy(fr.violations)
    for i = 1:length(vs) # `idx` is an argument number for these
        vs[i] = BorrowViolation(vs[i].rule, vs[i].msg, 0)
    end
    st = fr.st
    if st === nothing
        push!(vs, BorrowViolation(:unsupported,
            "cannot check a function that has an exception handler or is too large", 0))
    else
        append!(vs, bck_strict(st))
    end
    return vs
end

# A program that violates the rules of `@borrowck` does not run.
function bck_reject_if_violated!(fr::BFrame)
    vs = bck_all_violations(fr)
    isempty(vs) && return false
    v = vs[1]
    if v.idx != 0
        line = bck_line(fr.ir, v.idx)
    else
        m = fr.mi.def
        line = m isa Method ? Int(m.line) : 0
    end
    err = isdefined(Base, :BorrowCheckError) ? Base.BorrowCheckError(v.rule, v.msg, line) : ErrorException(v.msg)
    old = fr.ir
    # attribute it to the offending statement
    di = copy(old.debuginfo)
    at = v.idx == 0 ? 1 : v.idx
    locs = zeros(Int32, 6)
    for k = 1:3
        locs[k] = locs[k+3] = old.debuginfo.codelocs[3 * (at - 1) + k]
    end
    di.codelocs = locs
    stmts = InstructionStream(Any[Expr(:call, GlobalRef(Core, :throw), QuoteNode(err)), ReturnNode()],
        Any[Union{}, Union{}], CallInfo[NoCallInfo(), NoCallInfo()], locs, UInt32[IR_FLAG_NULL, IR_FLAG_NULL])
    cfg = CFG(BasicBlock[BasicBlock(StmtRange(1, 2), Int[0], Int[])], Int[]) # 0 is the entry, for inlining
    fr.ir = IRCode(stmts, cfg, di, old.argtypes, old.meta, old.sptypes, old.valid_worlds)
    fr.summary = nothing
    bck_set_ir!(fr)
    return true
end

function borrowck_results!(results::Vector{InferenceResult}, cycle::Bool)
    BORROWCK_ANALYSIS[] || return nothing
    frames = BFrame[]
    for r in results
        opt = r.src
        opt isa OptimizationState || continue
        res = opt.optresult
        res === nothing && continue
        push!(frames, BFrame(r.linfo, opt.src, res.ir, r, opt))
    end
    isempty(frames) || borrowck_frames!(frames, cycle)
    return nothing
end

##############
# reflection #
##############

function bck_reflect(interp::AbstractInterpreter, mi::MethodInstance)
    frame = typeinf_frame(interp, mi, false)
    frame === nothing && return nothing
    opt = OptimizationState(frame, interp)
    ir = strip_own_drops!(run_passes_ipo_safe(opt.src, opt, nothing))
    fr = BFrame(mi, opt.src, ir)
    bck_analyze!(fr, BLookup(IdDict{CodeInstance,BorrowSummary}()))
    return fr
end

# How does site `s` first become reachable from outside of the frame?
function bck_escape_reason(st::BState, s::Int)
    p = st.p
    E = BitRows(1, universe(p))
    first_ = (0, "")
    for b = 1:length(p.blocks)
        st.reach[b] || continue
        bcopy!(E, 1, st.Ein, b)
        bclr!(E, 1, s) # in a loop, it may have come from below
        for j in p.blocks[b]
            op = p.ops[j]
            had = btest(E, 1, s)
            bck_escape_op!(st, E, j)
            if !had && btest(E, 1, s)
                why = op.kind === OP_STORE ? "stored into an object that may be reachable from elsewhere" :
                    bck_escape_kind(p.ir.stmts.stmt[op.idx])
                (first_[1] == 0 || st.returns[b]) && (first_ = (op.idx, why))
                st.returns[b] && return first_
            end
        end
    end
    return first_
end

function bck_escape_kind(@nospecialize stmt)
    isexpr(stmt, :invoke) && return "passed to a callee that may keep it"
    isexpr(stmt, :foreigncall) && return "passed as an object to C code"
    isexpr(stmt, :new) && return "an object of a type that is never freed"
    isexpr(stmt, :call) && return "passed to a dynamic call, or a builtin that may keep it"
    return "used by a statement that is not understood"
end

"""
    borrowck_report(interp, mi) -> (sites, violations, args, res) or nothing

`sites` has a tuple `(stmt, line, type, status, reason)` per allocation site, where `status` is one of
`:dropped`, `:dropped_deep`, `:returned`, `:escaped`, `:leaked`; `violations` has a tuple
`(rule, msg, line)` per violation of the rules of `@borrowck`; `args` and `res` are the
bits of the [`BorrowSummary`](@ref), or `nothing` if there is no summary.
"""
function borrowck_report(interp::AbstractInterpreter, mi::MethodInstance)
    fr = bck_reflect(interp, mi)
    fr === nothing && return nothing
    violations = Any[]
    for v in bck_all_violations(fr)
        push!(violations, (v.rule, v.msg, bck_line(fr.ir, v.idx)))
    end
    sites = Any[]
    st = fr.st
    if st !== nothing
        p = st.p
        drops = bck_validated_drops(st, bck_place_drops(st))
        for s = firstsite(p):universe(p)
            v = sitevar(p, s)
            idx = v - p.nargs
            t = widenconst_split(p.ir.stmts.type[idx])
            where_ = Int[]
            deep = false
            for d in drops
                if d.site == v
                    push!(where_, d.pos)
                    deep |= d.deep
                elseif d.deep && btest(st.B, p.siteof[d.site], s)
                    push!(where_, d.pos)
                end
            end
            returned = false
            for op in p.ops
                op.kind === OP_RET && any(x -> btest(st.L, x, s), op.args) && (returned = true)
            end
            eidx, why = bck_escape_reason(st, s)
            if !isempty(where_)
                w = where_[1]
                l = bck_line(p.ir, w > 0 ? w : first(p.ir.cfg.blocks[-w].stmts))
                why = string(w > 0 ? "after statement %" : "at the start of block #", abs(w), l == 0 ? "" : string(", line ", l),
                             length(where_) > 1 ? string(" (and ", length(where_) - 1, " more)") : "")
                status = deep ? :dropped_deep : :dropped
            elseif eidx != 0
                status = :escaped
                l = bck_line(p.ir, eidx)
                why = string(why, " at %", eidx, l == 0 ? "" : string(", line ", l))
            elseif returned
                status = :returned
                why = "ownership passes to the caller"
            else
                status = :leaked
                why = "no point where every path owns it and nothing refers to it, or only reached when throwing"
            end
            push!(sites, (idx, bck_line(p.ir, idx), t, status, why))
        end
    end
    s = fr.summary
    return (sites, violations, s === nothing ? nothing : s.args, s === nothing ? 0x00 : s.res)
end

borrowck_report(interp::AbstractInterpreter, match::MethodMatch) = borrowck_report(interp, specialize_method(match))

"""
    export_certificate(io, f, types; interp, link=false)

Write the abstract operations of the method of `f` for `types`, with all analysis results and the drops,
in the format described in `Compiler/src/ssair/borrowck_format.md`. Returns the number of methods written.
With `link`, calls name their callee, so that its signature can be checked if its certificate is in the
same file. That needs the cached summary of the callee to be the same as the one inferred by exporting
it, which can be more precise for a recursive method.
"""
function export_certificate(io, @nospecialize(f), @nospecialize(types);
                            interp::AbstractInterpreter=_default_interp(get_world_counter()), link::Bool=false)
    tt = Base.signature_type(f, types)
    matches = _findall_matches(interp, tt)
    matches === nothing && throw(ArgumentError("no matching method"))
    n = 0
    for match in matches.matches
        fr = bck_reflect(interp, specialize_method(match::MethodMatch))
        (fr === nothing || fr.st === nothing) && continue
        st = fr.st::BState
        export_certificate(io, st, bck_validated_drops(st, bck_place_drops(st)), fr.mi, fr.summary, link)
        n += 1
    end
    return n
end

bck_export_name(mi::MethodInstance) = Base.join(Base.split(Base.string(mi)), "_")

function bck_export_flags(f::UInt8, esc::Bool)
    s = Base.string(esc && f & S_ESC != 0x00 ? "e" : "", f & S_RET != 0x00 ? "r" : "", f & S_EXT != 0x00 ? "x" : "",
               f & S_TAINT != 0x00 ? "t" : "", f & S_MUT != 0x00 ? "m" : "")
    return isempty(s) ? "-" : s
end

function export_certificate(io, st::BState, drops::Vector{BDrop}, mi::MethodInstance, summary::Union{Nothing,BorrowSummary},
                            link::Bool=false)
    p = st.p
    fs = firstsite(p); u = universe(p)
    var(v) = v == p.extv ? 0 : v
    # loans: 0 for everything external, else the variable of the allocation
    loan(b) = b < fs ? 0 : sitevar(p, b)
    row(what, i, r, j) = begin
        Base.print(io, what, " ", i)
        zero_ = false
        b = bnext(r, j, 1)
        while b != 0
            b < fs ? (zero_ = true) : Base.print(io, " ", loan(b))
            b = bnext(r, j, b + 1)
        end
        Base.println(io, zero_ ? " 0" : "")
    end
    list(xs) = for x in xs
        Base.print(io, " ", var(x))
    end
    Base.println(io, "borrowck 1")
    Base.println(io, "name ", bck_export_name(mi))
    Base.println(io, "nargs ", p.nargs)
    if summary !== nothing
        Base.print(io, "sig ", summary.res & R_FRESH != 0x00 ? "fresh" : "alias", " ext=", Int(summary.res & R_EXT != 0x00),
                   " taint=", Int(summary.res & R_TAINT != 0x00))
        for f in summary.args
            Base.print(io, " ", bck_export_flags(f, true))
        end
        Base.println(io)
    end
    Base.println(io, "nvars ", p.nvars + 1)
    Base.print(io, "maybuf 0"); list(v for v in 1:p.nvars if p.vref[v] && p.vbuf[v] && v != p.extv); Base.println(io)
    for s = fs:u
        i = s - fs + 1
        Base.println(io, "site ", loan(s), " drop=", Int(p.sitedrop[i]), " buf=", Int(p.sitebuf[i]),
                " str=", Int(p.sitestr[i]))
    end
    at(pos) = for d in drops
        d.pos == pos && Base.println(io, "drop ", d.site, d.deep ? " deep" : " shallow")
    end
    for b = 1:length(p.blocks)
        Base.print(io, "block ", b, " reach=", Int(st.reach[b]), " succs"); list(p.ir.cfg.blocks[b].succs); Base.println(io)
        entry = true
        r = p.blocks[b]
        for j in r
            op = p.ops[j]
            if entry && op.kind !== OP_PHI
                at(-b)
                entry = false
            end
            k = op.kind
            if k === OP_RET && !isempty(op.args) && !p.vref[op.args[1]]
                # bits, which only matter as far as they may be an address
                Base.print(io, "use"); list(op.args); Base.println(io)
                Base.println(io, "ret")
            elseif k === OP_ALLOC
                Base.print(io, "alloc ", op.dst, " ", Int(op.flag)); list(op.args); Base.println(io)
            elseif k === OP_COPY
                Base.print(io, "copy ", op.dst); list(op.args); Base.println(io)
            elseif k === OP_LOAD
                Base.print(io, "load ", op.dst); list(op.args); Base.println(io)
            elseif k === OP_STORE
                Base.print(io, "store"); list(op.args); Base.println(io)
            elseif k === OP_USE || k === OP_ESCAPE || k === OP_RET
                Base.print(io, k === OP_USE ? "use" : k === OP_ESCAPE ? "escape" : "ret"); list(op.args); Base.println(io)
            elseif k === OP_PHI
                Base.print(io, "phi ", op.dst)
                for i = 1:length(op.args)
                    Base.print(io, " ", op.edges[i], ":", var(op.args[i]))
                end
                Base.println(io)
            elseif k === OP_CALL
                Base.print(io, "call ", op.dst == 0 ? p.nvars + 1 : op.dst, op.flag & R_FRESH != 0x00 ? " fresh" : " alias",
                      " ext=", Int(op.flag & R_EXT != 0x00), " taint=", Int(op.flag & R_TAINT != 0x00))
                stmt = p.ir.stmts.stmt[op.idx]
                callee = link && isexpr(stmt, :invoke) && stmt.args[1] isa CodeInstance ? stmt.args[1]::CodeInstance : nothing
                s = callee === nothing ? nothing : bck_cached_summary(callee)
                if s isa BorrowSummary && length(s.args) == length(stmt.args) - 1
                    # list all arguments, so that they can be matched with the callee's own certificate
                    Base.print(io, " fn=", bck_export_name(get_ci_mi(callee::CodeInstance)))
                    for i = 1:length(s.args)
                        v = bck_var(p, stmt.args[i+1])
                        Base.print(io, " ", v == 0 ? p.nvars + 3 : var(v), ":", bck_export_flags(s.args[i], false))
                    end
                else
                    for i = 1:length(op.args)
                        Base.print(io, " ", var(op.args[i]), ":", bck_export_flags(op.aflags[i], false))
                    end
                end
                Base.println(io)
            end
            j != last(r) && p.ops[j+1].idx == op.idx || at(op.idx)
        end
        entry && at(-b)
    end
    for v = 1:p.nvars
        bisempty(st.L, v) || row("loans", var(v), st.L, v)
        bisempty(st.D, v) || row("direct", var(v), st.D, v)
    end
    for s = fs:u
        bisempty(st.C, s) || row("contents", loan(s), st.C, s)
        bisempty(st.Cd, s) || row("dcontents", loan(s), st.Cd, s)
        bisempty(st.B, s) || row("bufs", loan(s), st.B, s)
    end
    for b = 1:length(p.blocks)
        st.reach[b] && row("escaped", b, st.Ein, b)
    end
    Base.println(io, "end")
    return nothing
end

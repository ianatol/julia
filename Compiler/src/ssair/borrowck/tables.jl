# The accepted language, as data. What is not in one of these lists is refused. gate.jl tests the conditions.
#
# Functions are listed by name in `Core` or `Core.Intrinsics`, and compared by identity. A name that this Julia does not have is left out.

function named(m::Module, names::Vector{Symbol})
    fs = Any[]
    for name in names
        Base.isdefined(m, name) && push!(fs, getglobal(m, name))
    end
    return fs
end

function contains(fs::Vector{Any}, @nospecialize(f))
    for g in fs
        g === f && return true
    end
    return false
end

############
# Builtins #
############

# Conditions. The number of arguments is tested first
const B_ANY       = 0x00    # no other condition
const B_BOOL      = 0x01    # argument 1 is a `Bool`
const B_GETFIELD  = 0x02    # the field may be read
const B_SETFIELD  = 0x03    # the field may be written
const B_ISDEFINED = 0x04    # argument 1 has a concrete type and is not a module, argument 2 is a constant name
const B_TYPE      = 0x05    # the inferred result is a type that is known
const B_SIZEOF    = 0x06    # argument 1 is a type or a plain value
const B_GLOBAL    = 0x07    # a constant global of a module that is known
const B_BARRIER   = 0x08    # argument 1 is a constant `Symbol`
const B_TEST      = 0x09    # argument 2 is a type that is known. The compiler can find out later which type it is, and give argument 1 a smaller type that nobody has looked at

struct BuiltinRule
    f::Any
    min::Int
    max::Int
    condition::UInt8
end

const BUILTINS = BuiltinRule[
    BuiltinRule(===, 2, 2, B_ANY),
    BuiltinRule(isa, 2, 2, B_TEST),
    BuiltinRule(<:, 2, 2, B_ANY),
    BuiltinRule(typeof, 1, 1, B_ANY),
    BuiltinRule(nfields, 1, 1, B_ANY),
    BuiltinRule(Core.ifelse, 3, 3, B_BOOL),
    BuiltinRule(typeassert, 2, 2, B_TEST),
    BuiltinRule(tuple, 0, typemax(Int), B_ANY),
    BuiltinRule(getfield, 2, 3, B_GETFIELD),
    BuiltinRule(setfield!, 3, 3, B_SETFIELD),
    BuiltinRule(isdefined, 2, 2, B_ISDEFINED),
    BuiltinRule(Core.apply_type, 1, typemax(Int), B_TYPE),
    BuiltinRule(fieldtype, 2, 2, B_TYPE),
    BuiltinRule(Core.sizeof, 1, 1, B_SIZEOF),
    BuiltinRule(Core.bitsizeof, 1, 1, B_SIZEOF),
    BuiltinRule(getglobal, 2, 2, B_GLOBAL),
    BuiltinRule(throw, 1, 1, B_ANY),
    BuiltinRule(Core.donotdelete, 0, typemax(Int), B_ANY),
    BuiltinRule(Core.compilerbarrier, 2, 2, B_BARRIER)]

# Fields of mutable types of Julia that can be read and written
const MUTABLE_FIELDS = Any[(Base.RefValue, :x), (Core.Box, :contents)]

##############
# Intrinsics #
##############

const PlainInt = Base.BitInteger
const PlainFloat = Base.IEEEFloat

# Conditions. All operands have to have one concrete type, unless something else is said
const I_INT   = 0x00        # integers
const I_LOGIC = 0x01        # integers, or `Bool`
const I_SHIFT = 0x02        # integers. The second one may have another type
const I_DIV   = 0x03        # integers. The second one is a constant, and neither 0 nor -1
const I_FLOAT = 0x04        # floating point numbers

struct IntrinsicRule
    f::Any
    nargs::Int
    condition::UInt8
end

const INTRINSICS = IntrinsicRule[]
for (nargs, condition, names) in Any[
    (1, I_INT, Symbol[:neg_int, :bswap_int, :ctpop_int, :ctlz_int, :cttz_int]),
    (2, I_INT, Symbol[:add_int, :sub_int, :mul_int, :slt_int, :sle_int, :ult_int, :ule_int, :flipsign_int,
        :checked_sadd_int, :checked_uadd_int, :checked_ssub_int, :checked_usub_int, :checked_smul_int, :checked_umul_int,
        :checked_sdiv_int, :checked_udiv_int, :checked_srem_int, :checked_urem_int]),
    (1, I_LOGIC, Symbol[:not_int]),
    (2, I_LOGIC, Symbol[:and_int, :or_int, :xor_int, :eq_int, :ne_int]),
    (2, I_SHIFT, Symbol[:shl_int, :lshr_int, :ashr_int]),
    (2, I_DIV, Symbol[:sdiv_int, :udiv_int, :srem_int, :urem_int]),
    (1, I_FLOAT, Symbol[:neg_float, :abs_float, :ceil_llvm, :floor_llvm, :trunc_llvm, :rint_llvm, :sqrt_llvm]),
    (2, I_FLOAT, Symbol[:add_float, :sub_float, :mul_float, :div_float, :copysign_float, :max_float, :min_float,
        :eq_float, :ne_float, :lt_float, :le_float, :fpiseq]),
    (3, I_FLOAT, Symbol[:fma_float, :muladd_float])]
    for f in named(Core.Intrinsics, names)
        push!(INTRINSICS, IntrinsicRule(f, nargs, condition))
    end
end

# Conversions `f(T, x)`: `T` is a constant type
const S_ANY     = 0x00
const S_SMALLER = 0x01      # `T` is smaller than the type of `x`
const S_EQUAL   = 0x02
const S_LARGER  = 0x03

struct ConversionRule
    f::Any
    to::Any
    from::Any
    size::UInt8
end

const CONVERSIONS = ConversionRule[
    ConversionRule(Core.Intrinsics.sitofp, PlainFloat, PlainInt, S_ANY),
    ConversionRule(Core.Intrinsics.uitofp, PlainFloat, PlainInt, S_ANY),
    ConversionRule(Core.Intrinsics.fptosi, PlainInt, PlainFloat, S_ANY),
    ConversionRule(Core.Intrinsics.fptoui, PlainInt, PlainFloat, S_ANY),
    ConversionRule(Core.Intrinsics.fptrunc, PlainFloat, PlainFloat, S_SMALLER),
    ConversionRule(Core.Intrinsics.fpext, PlainFloat, PlainFloat, S_LARGER),
    ConversionRule(Core.Intrinsics.trunc_int, PlainInt, PlainInt, S_SMALLER),
    ConversionRule(Core.Intrinsics.sext_int, PlainInt, PlainInt, S_LARGER),
    ConversionRule(Core.Intrinsics.zext_int, PlainInt, Union{PlainInt,Bool}, S_LARGER),
    ConversionRule(Core.Intrinsics.bitcast, Union{PlainInt,PlainFloat}, Union{PlainInt,PlainFloat,Bool}, S_EQUAL),
    ConversionRule(Core.Intrinsics.bitcast, Char, UInt32, S_EQUAL),
    ConversionRule(Core.Intrinsics.bitcast, UInt32, Char, S_EQUAL)]

################################
# Functions the compiler knows #
################################

# For these functions the compiler does not always run the method that dispatch finds. The first two are statement forms, if dispatch finds the
# method that is listed. The others are refused. A test compares this list with the code of the compiler.
const EXACT_FORMS = Any[
    (Core.:(!==), Compiler._findsup(Tuple{typeof(Core.:(!==)),Any,Any}, nothing, Base.get_world_counter())[1].method),
    (Core.:(>:), Compiler._findsup(Tuple{typeof(Core.:(>:)),Any,Any}, nothing, Base.get_world_counter())[1].method)]
# `M.x` calls this method, if `M` is a module. It does what a `GlobalRef` does, so with a constant module and name the call is the same as one
const MODULE_GETPROPERTY = Compiler._findsup(Tuple{typeof(Base.getproperty),Module,Symbol}, nothing, Base.get_world_counter())[1].method
const COMPILER_KNOWS = Any[UnionAll, TypeVar, Tuple, Core.typename, Core._hasmethod, Core.OptimizedGenerics.KeyValue.get,
    Core.OptimizedGenerics.KeyValue.set]        # and `return_type`, see `Compiler.is_return_type`

###################################
# Statements inside audited code  #
###################################

# `closed` does not judge statements, but it has to follow all calls. These run no Julia code
const QUIET_HEADS = Symbol[:new, :splatnew, :static_parameter, :leave, :pop_exception, :throw_undef_if_not, :the_exception, :boundscheck,
    :meta, :code_coverage_effect, :loopinfo, :gc_preserve_begin, :gc_preserve_end, :isdefined, :inbounds, :aliasscope, :popaliasscope, :copyast]

const QUIET_BUILTINS = named(Core, Symbol[:(===), :isa, :(<:), :typeof, :nfields, :ifelse, :typeassert, :tuple, :getfield, :setfield!, :isdefined,
    :apply_type, :fieldtype, :sizeof, :getglobal, :throw, :donotdelete, :compilerbarrier,
    :bitsizeof, :isdefinedglobal, :get_binding_type, :current_scope, :svec, :_svec_len, :_svec_ref, :_typevar, :has_free_typevars, :throw_methoderror,
    :swapfield!, :replacefield!, :setfieldonce!, :memorynew, :memoryrefnew, :memoryrefget, :const_memoryrefget, :memoryrefset!, :memoryrefoffset,
    :memoryref_isassigned, :memoryrefunset!, :memoryrefswap!, :memoryrefreplace!, :memoryrefsetonce!])

const QUIET_INTRINSICS = named(Core.Intrinsics, Symbol[:add_float_fast, :sub_float_fast, :mul_float_fast, :div_float_fast, :neg_float_fast,
    :sqrt_llvm_fast, :max_float_fast, :min_float_fast, :eq_float_fast, :ne_float_fast, :lt_float_fast, :le_float_fast, :have_fma, :cpu_supports, :add_ptr, :sub_ptr,
    :pointerref, :pointerset, :atomic_fence, :atomic_pointerref, :atomic_pointerset, :atomic_pointerswap, :atomic_pointerreplace])

# These call one of their operands, and find the method like any call does. Only for the code below a trusted method. (Not `invoke`, which can get a `Method`)
const CALLING_BUILTINS = named(Core, Symbol[:invokelatest, :finalizer, :modifyfield!, :memoryrefmodify!])

# C functions that run no Julia code, whatever they get
const QUIET_C_FUNCTIONS = Any[:memcpy, :memmove, :memset, :memcmp, :memchr, :strlen, :abs, :labs, :srand, :rand, :time, :clock, :getpid, :malloc, :calloc, :realloc, :free,
    # of the runtime
    :jl_stored_inline, :jl_alloc_string, :jl_pchar_to_string, :jl_object_id, :jl_genericmemory_copyto, :jl_get_current_task, :jl_get_tls_world_age, :jl_rethrow, :jl_rethrow_other]

##########
# Limits #
##########

const MAX_BODIES = 3000             # in a program
const MAX_BODIES_OF_METHOD = 200
const MAX_REACHED = 32              # methods at one call in audited code

# This file is a part of Julia. License is MIT: https://julialang.org/license

# The user-facing side of the borrow checker. The analysis is in Compiler/src/ssair/borrowck.jl, and the
# rules in doc/src/devdocs/borrowck.md.

"""
    BorrowCheckError(rule::Symbol, msg::String, line::Int)

Thrown by a method that was defined with [`@borrowck`](@ref) and violates its rules. The body of such a
method does not run at all.
"""
struct BorrowCheckError <: Exception
    rule::Symbol
    msg::String
    line::Int
end

function showerror(io::IO, e::BorrowCheckError)
    print(io, "BorrowCheckError: ", e.msg, " [", e.rule, "]")
    e.line > 0 && print(io, " at line ", e.line)
    nothing
end

# These are recognized by identity in the compiler, so they must remain calls: `donotdelete` keeps them
# from being removed when their result is unused.

"""
    move(x)

Return `x`, giving up the ownership of it. In a [`@borrowck`](@ref) method, `x` must not be used again, nor
may any object that the method allocated and stored in `x`, and the result may be passed to code that keeps it.
"""
@noinline move(x) = (donotdelete(x); x)

"""
    drop!(x)

End the lifetime of `x`. In a [`@borrowck`](@ref) method, `x` must be an object that the method exclusively
owns, and neither it nor a borrow of it may be used again. This is optional: the compiler drops every owned
object after its last use anyway. Elsewhere, `drop!` has no effect.
"""
@noinline drop!(x) = (donotdelete(x); nothing)

"""
    borrow(x)

Return `x`, as a shared borrow. This documents intent; every alias is a shared borrow.
"""
@noinline borrow(x) = (donotdelete(x); x)

"""
    borrow_mut(x)

Return `x`, as an exclusive borrow. In a [`@borrowck`](@ref) method, `x` may only be used through the result
for as long as the result is in use.
"""
@noinline borrow_mut(x) = (donotdelete(x); x)

@noinline _borrowck_unchecked() = throw(BorrowCheckError(:unchecked, "the method was not checked", 0))

"""
    @borrowck function f(args...) ... end

Define a method whose body must pass the borrow checker. If its optimized code violates one of the following
rules, then the whole body is replaced by `throw(::BorrowCheckError)`.

- `:use_after_move`, `:use_after_drop`, `:double_drop`, `:return_of_dropped`: a value, or a borrow of it, is
  used after [`move`](@ref) or [`drop!`](@ref).
- `:drop_not_owned`: `drop!` of an argument or of something that may be reachable from elsewhere.
- `:escape`: an object allocated by the method is passed to code that may keep it, without `move`.
- `:aliased_mut`: a value is used, or another [`borrow`](@ref) of it is still needed, while the result of
  [`borrow_mut`](@ref) of it is in use.
- `:own_signature`: the body does not keep the promises of its `@own` signature.
- `:unsupported`: the body has an exception handler, or is too large.

The check applies to each compiled specialization. Code that is removed by the optimizer is not checked, and
neither are paths that throw.

See also [`code_borrowck`](@ref).
"""
macro borrowck(ex)
    while true
        if isexpr(ex, :escape) && length(ex.args) == 1
            ex = ex.args[1]
        elseif isexpr(ex, :macrocall)
            ex = macroexpand(__module__, ex; recursive=false)
        else
            break
        end
    end
    is_function_def(ex) || throw(ArgumentError("@borrowck: expected a method definition"))
    body = ex.args[end]
    # Inference must not conclude that the method cannot throw, or callers would lose their handlers.
    # The compiler replaces the body after inference if it is rejected.
    guard = :($(GlobalRef(Core, :compilerbarrier))(:type, true)::$(GlobalRef(Core, :Bool)) || $(GlobalRef(Base, :_borrowck_unchecked))())
    ex.args[end] = Expr(:block, __source__, Expr(:meta, :borrowck, :noinline), guard, body)
    return esc(ex)
end

"""
    BorrowCheckReport

The result of [`code_borrowck`](@ref) for one method. `sites` lists each allocation as a named tuple
`(; stmt, line, type, status, reason)`, and `violations` each violation of the rules of [`@borrowck`](@ref) as a
[`BorrowCheckError`](@ref), whether or not the method was defined with it.
"""
struct BorrowCheckReport
    mi::Core.MethodInstance
    sites::Vector{@NamedTuple{stmt::Int, line::Int, type::Any, status::Symbol, reason::String}}
    violations::Vector{BorrowCheckError}
    args::Union{Nothing,Vector{UInt8}}
    res::UInt8
end

function show(io::IO, ::MIME"text/plain", r::BorrowCheckReport)
    print(io, "BorrowCheckReport for ", r.mi)
    if r.args === nothing
        print(io, "\n  no summary: everything passed to this method escapes")
    else
        m = r.mi.def
        names = m isa Method ? method_argnames(m) : Symbol[]
        for i in 2:length(r.args)
            f = r.args[i]
            what = String[]
            f & 0x01 == 0 || push!(what, "escapes")
            f & 0x02 == 0 || push!(what, "may be aliased by the result")
            f & 0x04 == 0 || push!(what, "may be given external references")
            f & 0x08 == 0 || push!(what, "may be given shared buffers")
            isempty(what) && push!(what, f & 0x10 == 0 ? "borrowed" : "borrowed, given fresh references")
            print(io, "\n  argument ", i <= length(names) ? names[i] : i, ": ", join(what, ", "))
        end
        print(io, "\n  result: ", r.res & 0x01 == 0 ? "" : "fresh",
              r.res & 0x04 == 0 ? "" : ", with possibly shared buffers",
              r.res & 0x01 == 0 ? (r.res & 0x02 == 0 ? "not external" : "may be external") : "")
    end
    isempty(r.sites) && print(io, "\n  no allocations")
    for s in r.sites
        print(io, "\n  %", s.stmt, " ", s.type, s.line > 0 ? " (line $(s.line))" : "", ": ", s.status, ", ", s.reason)
    end
    for v in r.violations
        print(io, "\n  @borrowck would reject this: ", v.msg, " [", v.rule, "]", v.line > 0 ? " at line $(v.line)" : "")
    end
    nothing
end

"""
    code_borrowck(f, types; world, interp) -> Vector{BorrowCheckReport}

Report what the borrow checker finds out about each method of `f` that matches `types`: for each allocation,
whether it is dropped, returned (moved to the caller) or escapes, and why.
"""
function code_borrowck(@nospecialize(f), @nospecialize(types = default_tt(f));
                       world::UInt=get_world_counter(), interp=nothing)
    (ccall(:jl_is_in_pure_context, Bool, ()) || world == typemax(UInt)) &&
        error("code reflection cannot be used from generated functions")
    passed_interp = interp
    interp = passed_interp === nothing ? invoke_default_compiler(:_default_interp, world) : interp
    tt = signature_type(f, types)
    matches = invoke_interp_compiler(passed_interp, :_findall_matches, interp, tt)
    matches === nothing && raise_match_failure(:code_borrowck, tt)
    reports = BorrowCheckReport[]
    for match in matches.matches
        match = match::Core.MethodMatch
        r = invoke_interp_compiler(passed_interp, :borrowck_report, interp, match)
        r === nothing && continue
        sites, violations, args, res = r
        push!(reports, BorrowCheckReport(specialize_method(match),
            [(; stmt, line, type, status, reason) for (stmt, line, type, status, reason) in sites],
            [BorrowCheckError(rule, msg, line) for (rule, msg, line) in violations], args, res))
    end
    return reports
end

# Whether the runtime that we run on can free objects. A stock runtime cannot.
function _runtime_has_drop()
    # `jl_dlsym` only reports a symbol as found if this very library defines it, so the handle of the program
    # would not do.
    h = unsafe_load(cglobal(:jl_libjulia_handle, Ptr{Cvoid}))
    h == C_NULL && return false
    for name in ("jl_own_drop", "jl_own_drop_deep")
        val = Ref(C_NULL)
        found = ccall(:jl_dlsym, Cint, (Ptr{Cvoid}, Ptr{UInt8}, Ref{Ptr{Cvoid}}, Cint, Cint), h, name, val, 0, 0)
        (found == 0 || val[] == C_NULL) && return false
    end
    return true
end

# Base is loaded: start to insert drops into the code that is compiled from now on. The setting is saved in
# the system image, so the environment variable only matters while that is built.
if get(ENV, "JULIA_BORROWCK_DROPS", "1") != "0" && _runtime_has_drop()
    Compiler.borrowck_insert_drops!(true)
end

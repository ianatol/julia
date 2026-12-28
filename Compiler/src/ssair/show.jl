# This file is a part of Julia. License is MIT: https://julialang.org/license

# This file does not participate in bootstrapping, but is included in the system image by
# being loaded from `base/show.jl`. Compiler.jl as the standard library will simply include
# this file in the context of `Compiler.IRShow`.

using Base, Core.IR

import Base: show
using Base: isexpr, prec_decl, show_tuple_as_call, show_unquoted, with_output_color
using .Compiler: ALWAYS_FALSE, ALWAYS_TRUE, BasicBlock, CFG, CachedMethodTable,
    DebugInfoStream, EMPTY_SPTYPES, Effects, IRCode, IR_FLAG_CONSISTENT, IR_FLAG_EFFECT_FREE,
    IR_FLAG_EFIIMO, IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM, IR_FLAG_INBOUNDS, IR_FLAG_INLINE, IR_FLAG_NOINLINE,
    IR_FLAG_NORTCALL, IR_FLAG_NOTHROW, IR_FLAG_NOUB, IR_FLAG_REFINED, IR_FLAG_RESET_SAFE, IR_FLAG_RSIIMO,
    IR_FLAG_TERMINATES, IR_FLAG_UNUSED, IncrementalCompact, InferenceResult,
    InferenceState, InstructionStream, InvalidIRError, LimitedAccuracy, NativeInterpreter,
    NewNodeInfo, NewNodeStream, NewSSAValue, OldSSAValue, Refined, StmtRange,
    Timings, VarState, argextype, block_for_inst, compute_basic_blocks, edge_debuginfo,
    flags_for_effects, get_ci_abi, get_ci_mi, has_prev_debuginfo, ipo_effects, new_node_order, prev_debuginfo, scan_ssa_use!,
    singleton_type, source_location, sptypes_from_meth_instance, widenconst

@nospecialize

function Base.show(io::IO, cfg::CFG)
    print(io, "CFG with $(length(cfg.blocks)) blocks:")
    for (idx, block) in enumerate(cfg.blocks)
        print(io, "\n  bb ", idx)
        if block.stmts.start == block.stmts.stop
            print(io, " (stmt ", block.stmts.start, ")")
        else
            print(io, " (stmts ", block.stmts.start, ":", block.stmts.stop, ")")
        end
        if !isempty(block.succs)
            print(io, " → bb ")
            join(io, block.succs, ", ")
        end
    end
end

function maybe_argextype(
    @nospecialize(x),
    src::Union{IRCode,IncrementalCompact,CodeInfo},
    sptypes::Vector{VarState},
)
    # `argextype` prints an error for any other expression, which are not valid as an argument
    isa(x, Expr) && !(x.head in (:static_parameter, :boundscheck, :copyast)) && return nothing
    return try
        argextype(x, src, sptypes)
    catch err
        !(err isa InvalidIRError) && rethrow()
        nothing
    end
end

const inlined_apply_iterate_types = Union{Array,Memory,Tuple,NamedTuple,Core.SimpleVector}

# There is no @enum at this level of bootstrapping yet, so we use plain constants instead.
const SSAWarnTypeClass = UInt8
const SSA_WARN_TYPE_STABLE = SSAWarnTypeClass(0)
const SSA_WARN_TYPE_MILD = SSAWarnTypeClass(1)
const SSA_WARN_TYPE_STRONG = SSAWarnTypeClass(2)

function ssa_warn_type_class(io::IO, idx::Int)
    levels = get(io, :ssa_warn_levels, nothing)
    if levels isa AbstractVector{SSAWarnTypeClass} && isassigned(levels, idx)
        return levels[idx]
    end
    return SSA_WARN_TYPE_STABLE
end

function builtin_call_has_dispatch(
    @nospecialize(f),
    args::Vector{Any},
    src::Union{IRCode,IncrementalCompact,CodeInfo},
    sptypes::Vector{VarState},
)
    if f === Core._apply_iterate && length(args) >= 3
        # The implementation of _apply_iterate has hand-inlined implementations
        # for <builtin>(v::Union{Tuple,NamedTuple,Memory,Array,SimpleVector}...)
        # which perform no dynamic dispatch
        constructort = maybe_argextype(args[3], src, sptypes)
        if constructort === nothing || !(widenconst(constructort) <: Core.Builtin)
            return true
        end
        for arg in args[4:end]
            argt = maybe_argextype(arg, src, sptypes)
            if argt === nothing || !(widenconst(argt) <: inlined_apply_iterate_types)
                return true
            end
        end
    elseif (f === Core.invoke_in_world || f === Core._call_in_world_total || f === Core.invokelatest)
        # These apply-like builtins are effectively dynamic calls
        return true
    end
    return false
end

# Classify what is statically known about the callee of a `:call` expression
function call_kind(stmt::Expr, code::Union{IRCode,CodeInfo,IncrementalCompact}, sptypes::Vector{VarState})
    ft = maybe_argextype(stmt.args[1], code, sptypes)
    f = singleton_type(ft)
    if isa(f, Core.IntrinsicFunction)
        return :intrinsic
    elseif isa(f, Core.Builtin)
        return builtin_call_has_dispatch(f, stmt.args, code, sptypes) ? :dynamic_builtin : :builtin
    elseif ft === nothing
        # This should only happen when, e.g., printing a call that targets
        # an out-of-bounds SSAValue or similar
        # (i.e. under normal circumstances, dead code)
        return :unknown
    elseif widenconst(ft) <: Core.Builtin
        return :dynamic_builtin
    else
        return :dynamic
    end
end

function print_stmt(io::IO, idx::Int, @nospecialize(stmt), code::Union{IRCode,CodeInfo,IncrementalCompact},
                    sptypes::Vector{VarState}, used::BitSet, maxlength_idx::Int, color::Bool, show_type::Bool, label_dynamic_calls::Bool, color_warntype::Bool)
    if idx in used
        idx_s = string(idx)
        pad = " "^(maxlength_idx - length(idx_s) + 1)
        cls = ssa_warn_type_class(io, idx)
        if color && color_warntype && cls === SSA_WARN_TYPE_STRONG
            printstyled(io, "%", idx_s; color=:light_red, bold=true)
        elseif color && color_warntype && cls === SSA_WARN_TYPE_MILD
            printstyled(io, "%", idx_s; color=Base.warn_color(), bold=true)
        else
            print(io, "%", idx_s)
        end
        print(io, pad, "= ")
    else
        print(io, " "^(maxlength_idx + 4))
    end
    # TODO: `indent` is supposed to be the full width of the leader for correct alignment
    indent = 16
    io = color_warntype ? io : Base.IOContext(io, :ssa_warn_levels => nothing)
    if !color && stmt isa PiNode
        # when the outer context is already colored (green, for pending nodes), don't use the usual coloring printer
        print(io, "π (")
        show_unquoted(io, stmt.val, indent)
        print(io, ", ")
        print(io, stmt.typ)
        print(io, ")")
    elseif isexpr(stmt, :invoke) && length(stmt.args) >= 2 && isa(stmt.args[1], Union{MethodInstance,CodeInstance})
        stmt = stmt::Expr
        # TODO: why is this here, and not in Base.show_unquoted
        ci = stmt.args[1]
        if ci isa Core.CodeInstance
            printstyled(io, "   invoke "; color = :light_black)
            abi = get_ci_abi(ci)
        else
            printstyled(io, "dynamic invoke "; color = :yellow)
            abi = (ci::Core.MethodInstance).specTypes
        end
        # XXX: this is wrong if `sig` is not a concretetype method
        # more correct would be to use `fieldtype(sig, i)`, but that would obscure / discard Varargs information in show
        sig = abi == Tuple ? Core.svec() : Base.unwrap_unionall(abi).parameters::Core.SimpleVector
        f = stmt.args[2]
        ft = maybe_argextype(f, code, sptypes)

        # We can elide the type for arg0 if it...
        skip_ftype = (length(sig) == 0) # doesn't exist...
        skip_ftype = skip_ftype || (
            # ... or, f prints as a user-accessible value...
            (f isa GlobalRef || f isa Core.BindingPartition) &&
            # ... and matches the value of the singleton type of the invoked MethodInstance
            (singleton_type(ft) === singleton_type(sig[1]) !== nothing)
        )
        if skip_ftype
            show_unquoted(io, f, indent)
        else
            print(io, "(")
            show_unquoted(io, f, indent)
            print(io, "::", sig[1], ")")
        end

        # Print the remaining arguments (with type annotations from the invoked MethodInstance)
        print(io, "(")
        print_arg(i) = sprint(; context=io) do io
            show_unquoted(io, stmt.args[i], indent)
            if (i - 1) <= length(sig)
                print(io, "::", sig[i - 1])
            end
        end
        join(io, (print_arg(i) for i = 3:length(stmt.args)), ", ")
        print(io, ")")
        # TODO: if we have a CodeInstance, should we print that rettype info here, which may differ (wider or narrower than the ssavaluetypes)
    elseif isexpr(stmt, :call) && length(stmt.args) >= 1 && label_dynamic_calls
        kind = call_kind(stmt, code, sptypes)
        if kind === :intrinsic
            printstyled(io, "intrinsic "; color = :light_black)
        elseif kind === :builtin
            printstyled(io, "  builtin "; color = :light_black)
        elseif kind === :dynamic_builtin
            printstyled(io, "dynamic builtin "; color = :yellow)
        elseif kind === :unknown
            printstyled(io, "  unknown "; color = :light_black)
        else
            printstyled(io, "  dynamic "; color = :yellow)
        end
        show_unquoted(io, stmt, indent, show_type ? prec_decl : 0)
    # given control flow information, we prefer to print these with the basic block #, instead of the ssa %
    elseif isa(stmt, EnterNode)
        print(io, "enter #", stmt.catch_dest, "")
        if isdefined(stmt, :scope)
            print(io, " with scope ")
            show_unquoted(io, stmt.scope, indent)
        end
    elseif stmt isa GotoNode
        print(io, "goto #", stmt.label)
    elseif stmt isa PhiNode
        Base.show_unquoted_phinode(io, stmt, indent, "#")
    elseif stmt isa GotoIfNot
        Base.show_unquoted_gotoifnot(io, stmt, indent, "#")
    # everything else in the IR, defer to the generic AST printer
    else
        show_unquoted(io, stmt, indent, show_type ? prec_decl : 0)
    end
    nothing
end

function should_print_ssa_type(@nospecialize node)
    if isa(node, Expr)
        return !(node.head in (:gc_preserve_begin, :gc_preserve_end, :meta, :leave))
    end
    return !isa(node, PiNode)   && !isa(node, GotoIfNot) &&
           !isa(node, GotoNode) && !isa(node, ReturnNode) &&
           !isa(node, QuoteNode) && !isa(node, EnterNode)
end

function default_expr_type_printer(io::IO; @nospecialize(type), used::Bool, show_type::Bool=true, _...)
    show_type || return nothing
    (used || type !== Any) || return nothing
    printstyled(io, "::", type, color=(used ? :cyan : :light_black))
    return nothing
end

function method_name(@nospecialize m)
    if m isa LineInfoNode
        m = m.method
    end
    if m isa MethodInstance
        m = m.def
    end
    if m isa Method
        m = m.name
    end
    if m isa Module
        return :var"top-level scope"
    end
    if m isa Symbol
        return m
    end
    return :var""
end
@noinline function normalize_method_name(@nospecialize m)
    name = method_name(m)
    return name === :var"" ? :none : name
end

"""
    Compute line number annotations for an IRCode or CodeInfo.

This function computes three sets of annotations for each IR line. Take the following
example (taken from `@code_typed sin(1.0)`):

```
    **                                                    ***         **********
    35 6 ── %10  = :(Base.mul_float)(%%2, %%2)::Float64   │╻╷         sin_kernel
       │    %11  = :(Base.mul_float)(%10, %10)::Float64   ││╻          *
```

The three annotations are indicated with `*`. The first one is the line number of the
active function (printed once whenever the outer most line number changes). The second
is the inlining indicator. The number of lines indicate the level of nesting, with a
half-size line (╷) indicating the start of a scope and a full size line (│) indicating
a continuing scope. The last annotation is the most complicated one. It is a heuristic
way to print the name of the entered scope. What it attempts to do is print the outermost
scope that hasn't been printed before. Let's work a number of examples to see the impacts
and tradeoffs involved.

```
f() = leaf_function() # Deliberately not defined to end up in the IR verbatim
g() = f()
h() = g()
top_function() = h()
```

After inlining, we end up with:
```
1 1 ─ %1 = :(Main.leaf_function)()::Any   │╻╷╷ h
  └──      return %1                      │
```

We see that the only function printed is the outermost function. This certainly loses
some information, but the idea is that the outermost function would have the most
semantic meaning (in the context of the function we're looking at).

On the other hand, let's see what happens when we redefine f:
```
function f()
    leaf_function()
    leaf_function()
    leaf_function()
end
```

We get:
```
1 1 ─      :(Main.leaf_function)()::Any   │╻╷╷ h
  │        :(Main.leaf_function)()::Any   ││┃│  g
  │   %3 = :(Main.leaf_function)()::Any   │││┃   f
  └──      return %3                      │
```

Even though we were in the `f` scope since the first statement, it took us two statements
to catch up and print the intermediate scopes. Which scope is printed is indicated both
by the indentation of the method name and by an increased thickness of the appropriate
line for the scope.
"""
function compute_ir_line_annotations(code::Union{IRCode,CodeInfo})
    loc_annotations = String[]
    loc_methods = String[]
    loc_lineno = String[]
    last_lineno = 0
    last_stack = LineInfoNode[] # nb. only file, line, and method are populated in this
    last_printed_depth = 0
    debuginfo = code.debuginfo
    def = :var"unknown scope"
    n = isa(code, IRCode) ? length(code.stmts) : length(code.code)
    for idx in 1:n
        buf = IOBuffer()
        print(buf, "│")
        stack = buildLineInfoNode(debuginfo, def, idx)
        lineno::Int = 0
        loc_method = ""
        isempty(stack) && (stack = last_stack)
        if !isempty(stack)
            lineno = stack[1].line
            x = min(length(last_stack), length(stack))
            depth = length(stack) - 1
            # Compute the last depth that was in common
            first_mismatch = let last_stack=last_stack, stack=stack
                findfirst(i->last_stack[i] != stack[i], 1:x)
            end
            # If the first mismatch is the last stack frame, that might just
            # be a line number mismatch in inner most frame. Ignore those
            if length(last_stack) == length(stack) && first_mismatch == length(stack)
                last_entry, entry = last_stack[end], stack[end]
                if method_name(last_entry) === method_name(entry) && last_entry.file === entry.file
                    first_mismatch = nothing
                end
            end
            last_depth = something(first_mismatch, x+1)-1
            if min(depth, last_depth) > last_printed_depth
                printing_depth = min(depth, last_printed_depth + 1)
                last_printed_depth = printing_depth
            elseif length(stack) > length(last_stack) || first_mismatch !== nothing
                printing_depth = min(depth, last_depth + 1)
                last_printed_depth = printing_depth
            else
                printing_depth = 0
            end
            stole_one = false
            if printing_depth != 0
                for _ in 1:(printing_depth-1)
                    print(buf, "│")
                end
                if printing_depth <= last_depth-1 && first_mismatch === nothing
                    print(buf, "┃")
                    for _ in printing_depth+1:min(depth, last_depth)
                        print(buf, "│")
                    end
                else
                    stole_one = true
                    print(buf, "╻")
                end
            else
                for _ in 1:min(depth, last_depth)
                    print(buf, "│")
                end
            end
            print(buf, "╷"^max(0, depth - last_depth - stole_one))
            if printing_depth != 0
                loc_method = normalize_method_name(stack[printing_depth + 1])
            end
            loc_method = string(" "^printing_depth, loc_method)
            last_stack = stack
        end
        push!(loc_annotations, takestring!(buf))
        push!(loc_lineno, (lineno != 0 && lineno != last_lineno) ? string(lineno) : "")
        push!(loc_methods, loc_method)
        (lineno != 0) && (last_lineno = lineno)
        nothing
    end
    return (loc_annotations, loc_methods, loc_lineno)
end

function Base.show(io::IO, code::Union{IRCode, IncrementalCompact})
    if irformat(io) === :explicit
        show_ir_explicit(io, code)
    else
        show_ir(io, code)
    end
end

# A line_info_preprinter for disabling line info printing
lineinfo_disabled(::IO, _linestart::String, _idx::Int) = ""

# utility function to extract the file name from a DebugInfo object
function debuginfo_file1(debuginfo::Union{DebugInfo,DebugInfoStream})
    def = debuginfo.def
    if def isa MethodInstance
        def = def.def
    end
    if def isa Method
        def = def.file
    end
    if def isa Symbol
        return def
    end
    return :var"<unknown>"
end

function debuginfo_file(di::Union{DebugInfo,DebugInfoStream})
    while di.linetable isa DebugInfo
        di = di.linetable
    end
    return debuginfo_file1(di)
end

# utility function to extract the first line number and file of a block of code
function debuginfo_firstline(di::DebugInfoStream)
    if di.linetable isa DebugInfo
        di = di.linetable
        debuginfo_firstline(di)
    else
        # likely doesn't contain any usable provenance
        debuginfo_file1(di), di.firstline
    end
end
function debuginfo_firstline(di::DebugInfo)
    firstline = ccall(:jl_cdi_firstline_all, Int32, (Any,), di)
    debuginfo_file(di), firstline
end

struct LineInfoNode
    method # ::Union{Method,MethodInstance,Symbol}
    file::Symbol
    line::Int32
end

# utility function for converting a debuginfo object at a particular pc to a list of LineInfoNodes representing the inlining info at that pc for function `def`
# which is either `nothing` (macro-expand), a module (top-level), a Method (unspecialized code) or a MethodInstance (specialized code)
# Returns `false` if the line info should not be updated with this info because this
# statement has no effect on the line numbers. The `scopes` will still be populated however
# with as much information as was available about the inlining at that statement.
function append_scopes!(scopes::Vector{LineInfoNode}, pc::Int, di, @nospecialize(def))
    doupdate = true
    while di !== nothing
        di.def isa Symbol || (def = di.def)
        if pc <= 0
            # TODO: assert false
            return false
        elseif !has_prev_debuginfo(di, pc)
            line = source_location(di, pc).line # TODO: column ignored here
            (line <= 0) && (doupdate = false; line = 0) # broken debug info
            push!(scopes, LineInfoNode(def, debuginfo_file1(di), Int32(line)))
        else
            di2, pc2 = prev_debuginfo(di, pc)
            doupdate &= append_scopes!(scopes, pc2, di2, def)
        end
        def = :var"macro expansion"
        di, pc = edge_debuginfo(di, pc)
        doupdate |= di !== nothing
    end
    return doupdate
end

# utility wrapper around `append_scopes!` that returns an empty list instead of false
# when there is no applicable line update
function buildLineInfoNode(debuginfo, @nospecialize(def), pc::Int)
    DI = LineInfoNode[]
    append_scopes!(DI, pc, debuginfo, def) || empty!(DI)
    return DI
end

# A default line_info_preprinter for printing accurate line number information
function DILineInfoPrinter(debuginfo, def, showtypes::Bool=false)
    context = LineInfoNode[]
    context_depth = Ref(0)
    indent(s::String) = s^(max(context_depth[], 1) - 1)
    function emit_lineinfo_update(io::IO, linestart::String, pc::Int)
        # internal configuration options:
        linecolor = :yellow
        collapse = showtypes ? false : true
        indent_all = true
        # convert pc to a vector
        if pc == 0
            # sentinel value: reset internal (and external) state
            pops = indent("└")
            if !isempty(pops)
                print(io, linestart)
                printstyled(io, pops; color=linecolor)
                println(io)
            end
            empty!(context)
            context_depth[] = 0
            return ""
        end
        DI = reverse!(buildLineInfoNode(debuginfo, def, pc))
        if !isempty(DI)
            # FOR DEBUGGING, or if you just like very excessive output:
            # this prints out the context in full for every statement
            #empty!(context)
            #context_depth[] = 0
            nframes = length(DI)
            nctx::Int = 0
            # compute the size of the matching prefix in the inlining information stack
            for i = 1:min(length(context), nframes)
                CtxLine = context[i]
                FrameLine = DI[nframes - i + 1]
                CtxLine === FrameLine || break
                nctx = i
            end
            update_line_only::Bool = false
            if collapse
                if nctx > 0
                    # check if we're adding more frames with the same method name,
                    # if so, drop all existing calls to it from the top of the context
                    # AND check if instead the context was previously printed that way
                    # but now has removed the recursive frames
                    let method = method_name(context[nctx]) # last matching frame
                        if (nctx < nframes && method_name(DI[nframes - nctx]) === method) ||
                           (nctx < length(context) && method_name(context[nctx + 1]) === method)
                            update_line_only = true
                            while nctx > 0 && method_name(context[nctx]) === method
                                nctx -= 1
                            end
                        end
                    end
                end
                # look at the first non-matching element to see if we are only changing the line number
                if !update_line_only && nctx < length(context) && nctx < nframes
                    let CtxLine = context[nctx + 1],
                        FrameLine = DI[nframes - nctx]
                        if method_name(CtxLine) === method_name(FrameLine)
                            update_line_only = true
                        end
                    end
                end
            elseif nctx < length(context) && nctx < nframes
                # look at the first non-matching element to see if we are only changing the line number
                let CtxLine = context[nctx + 1],
                    FrameLine = DI[nframes - nctx]
                    if CtxLine.file === FrameLine.file &&
                            method_name(CtxLine) === method_name(FrameLine)
                        update_line_only = true
                    end
                end
            end
            # examine what frames we're returning from
            if nctx < length(context)
                # compute the new inlining depth
                if collapse
                    npops = 1
                    let Prev = method_name(context[nctx + 1])
                        for i = (nctx + 2):length(context)
                            Next = method_name(context[i])
                            Prev === Next || (npops += 1)
                            Prev = Next
                        end
                    end
                else
                    npops = length(context) - nctx
                end
                resize!(context, nctx)
                update_line_only && (npops -= 1)
                if npops > 0
                    context_depth[] -= npops
                    print(io, linestart)
                    printstyled(io, indent("│"), "└"^npops; color=linecolor)
                    println(io)
                end
            end
            # now print the new frames
            while nctx < nframes
                frame::LineInfoNode = DI[nframes - nctx]
                nctx += 1
                started::Bool = false
                if !update_line_only && showtypes && !isa(frame.method, Symbol) && nctx != 1
                    print(io, linestart)
                    printstyled(io, indent("│"), color=linecolor)
                    printstyled(io, "┌ invoke ", frame.method, color=linecolor)
                    println(io)
                    started = true
                end
                print(io, linestart)
                printstyled(io, indent("│"), color=linecolor)
                push!(context, frame)
                if update_line_only
                    update_line_only = false
                else
                    context_depth[] += 1
                    nctx != 1 && printstyled(io, started ? "│" : "┌", color=linecolor)
                end
                printstyled(io, " @ ", Base.fixup_stdlib_path(String(frame.file)), color=linecolor)
                if frame.line != typemax(frame.line) && frame.line != 0
                    printstyled(io, ":", frame.line, color=linecolor)
                end
                printstyled(io, " within `", method_name(frame), "`", color=linecolor)
                if collapse
                    method = method_name(frame)
                    while nctx < nframes
                        frame = DI[nframes - nctx]
                        method_name(frame) === method || break
                        nctx += 1
                        push!(context, frame)
                        printstyled(io, " @ ", Base.fixup_stdlib_path(String(frame.file)), ":", frame.line, color=linecolor)
                    end
                end
                println(io)
            end
            # FOR DEBUGGING `collapse`:
            # this double-checks the computation of context_depth
            #let Prev = method_name(context[1]),
            #    depth2 = 1
            #    for i = 2:nctx
            #        Next = method_name(context[i])
            #        (collapse && Prev === Next) || (depth2 += 1)
            #        Prev = Next
            #    end
            #    @assert context_depth[] == depth2
            #end
        end
        indent_all || return ""
        context_depth[] <= 1 && return ""
        return sprint(io -> printstyled(io, indent("│"), color=linecolor), context=io)
    end
    return emit_lineinfo_update
end

"""
    IRShowConfig

- `line_info_preprinter(io::IO, indent::String, idx::Int)`` may print relevant info
  at the beginning of the line, and should at least print `indent`. It returns a
  string that will be printed after the final basic-block annotation.
- `line_info_postprinter(io::IO; type, used::Bool, show_type::Bool, idx::Int)` prints
  relevant information like type-annotation at the end of the statement
- `should_print_stmt(idx::Int) -> Bool`: whether the statement at index `idx` should be
  printed as part of the IR or not
- `bb_color`: color used for printing the basic block brackets on the left
- `label_dynamic_calls`: whether to label calls as dynamic / builtin / intrinsic
- `color_warntype`: whether to color the SSA value index based on the stability of its type
"""
struct IRShowConfig
    line_info_preprinter
    line_info_postprinter
    should_print_stmt
    bb_color::Symbol
    label_dynamic_calls::Bool
    color_warntype::Bool

    IRShowConfig(
        line_info_preprinter,
        line_info_postprinter=default_expr_type_printer;
        should_print_stmt=Returns(true),
        bb_color::Symbol=:light_black,
        label_dynamic_calls=true,
        color_warntype=false
    ) = new(
        line_info_preprinter,
        line_info_postprinter,
        should_print_stmt,
        bb_color,
        label_dynamic_calls,
        color_warntype
    )
end

struct _UNDEF
    global const UNDEF = _UNDEF.instance
end

_stmt(stmts::InstructionStream, idx::Int) = isassigned(stmts.stmt, idx) ? stmts.stmt[idx] : UNDEF
_stmt(code::IRCode, idx::Int) = _stmt(code.stmts, idx)
_stmt(compact::IncrementalCompact, idx::Int) = _stmt(compact.result, idx)
function _stmt(code::CodeInfo, idx::Int)
    code = code.code
    return isassigned(code, idx) ? code[idx] : UNDEF
end

_type(stmts::InstructionStream, idx::Int) = isassigned(stmts.type, idx) ? stmts.type[idx] : UNDEF
_type(code::IRCode, idx::Int) = _type(code.stmts, idx)
_type(compact::IncrementalCompact, idx::Int) = _type(compact.result, idx)
function _type(code::CodeInfo, idx::Int)
    types = code.ssavaluetypes
    types isa Vector{Any} || return nothing
    return isassigned(types, idx) ? types[idx] : UNDEF
end

function statement_indices_to_labels(stmt, cfg::CFG)
    # convert statement index to labels, as expected by print_stmt
    if stmt isa EnterNode
        stmt = EnterNode(stmt, stmt.catch_dest == 0 ? 0 : block_for_inst(cfg, stmt.catch_dest))
    elseif isa(stmt, GotoIfNot)
        stmt = GotoIfNot(stmt.cond, block_for_inst(cfg, stmt.dest))
    elseif stmt isa GotoNode
        stmt = GotoNode(block_for_inst(cfg, stmt.label))
    elseif stmt isa PhiNode
        e = stmt.edges
        stmt = PhiNode(Int32[block_for_inst(cfg, Int(e[i])) for i in 1:length(e)], stmt.values)
    end
    return stmt
end

# Show a single statement, code.stmts[idx]/code.code[idx], in the context of the whole IRCode/CodeInfo.
# Returns the updated value of bb_idx.
# pop_new_node!(idx::Int; attach_after=false) -> (node_idx, new_node_inst, new_node_type)
#   may return a new node at the current index `idx`, which is printed before the statement
#   at index `idx`. This function is repeatedly called until it returns `nothing`.
#   to iterate nodes that are to be inserted after the statement, set `attach_after=true`.
function show_ir_stmt(io::IO, code::Union{IRCode, CodeInfo, IncrementalCompact}, idx::Int, config::IRShowConfig,
                      sptypes::Vector{VarState}, used::BitSet, cfg::CFG, bb_idx::Int; pop_new_node! = Returns(nothing), only_after::Bool=false)
    return show_ir_stmt(io, code, idx, config.line_info_preprinter, config.line_info_postprinter,
                        sptypes, used, cfg, bb_idx; pop_new_node!, only_after, config.bb_color, config.label_dynamic_calls, config.color_warntype)
end

function _print_ir_indentation(io::IO, cfg::CFG, bb_idx::Int, max_bb_idx_size::Int, bb_color,
                               line_info_preprinter, idx::Int, i::Int; final::Bool=true)
    # Compute BB guard rail
    if bb_idx > length(cfg.blocks)
        # If invariants are violated, print a special leader
        linestart = " "^(max_bb_idx_size + 2) # not inside a basic block bracket
        inlining_indent = line_info_preprinter(io, linestart, i == 1 ? idx : 0)
        printstyled(io, "!!! ", "─"^max_bb_idx_size, color=bb_color)
    else
        bbrange = cfg.blocks[bb_idx].stmts
        # Print line info update
        linestart = idx == first(bbrange) ? "  " : sprint(io -> printstyled(io, "│ ", color=bb_color), context=io)
        linestart *= " "^max_bb_idx_size
        # idx == 0 means only indentation is printed, so we don't print linfos
        # multiple times if the are new nodes
        inlining_indent = line_info_preprinter(io, linestart, i == 1 ? idx : 0)

        if i == 1 && idx == first(bbrange)
            bb_idx_str = string(bb_idx)
            bb_pad = max_bb_idx_size - length(bb_idx_str)
            bb_type = length(cfg.blocks[bb_idx].preds) <= 1 ? "─" : "┄"
            printstyled(io, bb_idx_str, " ", bb_type, "─"^bb_pad, color=bb_color)
        elseif final && idx == last(bbrange) # print separator
            printstyled(io, "└", "─"^(1 + max_bb_idx_size), color=bb_color)
        else
            printstyled(io, "│ ", " "^max_bb_idx_size, color=bb_color)
        end
    end
    print(io, inlining_indent, " ")
    return nothing
end

function _print_ir_new_node(io::IO, node, code, sptypes::Vector{VarState}, used::BitSet, maxlength_idx::Int,
                            label_dynamic_calls::Bool, line_info_postprinter, cfg::CFG, bb_idx::Int,
                            max_bb_idx_size::Int, bb_color, line_info_preprinter, idx::Int, i::Int; final::Bool=true)
    _print_ir_indentation(io, cfg, bb_idx, max_bb_idx_size, bb_color, line_info_preprinter, idx, i; final)

    node_idx, new_node_inst, new_node_type = node
    @assert new_node_inst !== UNDEF # we filtered these out earlier
    show_type = should_print_ssa_type(new_node_inst)
    with_output_color(:green, io) do io′
        print_stmt(io′, node_idx, new_node_inst, code, sptypes, used, maxlength_idx, false, show_type, label_dynamic_calls, false)
    end

    if new_node_type === UNDEF
        # Try to be robust against errors
        printstyled(io, "::#UNDEF", color=:red)
    else
        line_info_postprinter(io; type = new_node_type, used = node_idx::Int in used, show_type, idx = node_idx)
    end
    println(io)
    return nothing
end

function show_ir_stmt(io::IO, code::Union{IRCode, CodeInfo, IncrementalCompact}, idx::Int, line_info_preprinter, line_info_postprinter,
                      sptypes::Vector{VarState}, used::BitSet, cfg::CFG, bb_idx::Int; pop_new_node! = Returns(nothing), only_after::Bool=false,
                      bb_color=:light_black, label_dynamic_calls::Bool=true, color_warntype::Bool=false)
    stmt = _stmt(code, idx)
    type = _type(code, idx)
    max_bb_idx_size = length(string(length(cfg.blocks)))

    if isempty(used)
        maxlength_idx = 0
    else
        maxused = maximum(used)
        maxlength_idx = length(string(maxused))
    end

    if stmt === UNDEF
        # This is invalid, but do something useful rather
        # than erroring, to make debugging easier
        printstyled(io, "#UNDEF\n", color=:red)
        return bb_idx
    end

    i = 1
    # first, print new nodes that are to be inserted before the current statement
    while (next = pop_new_node!(idx)) !== nothing
        only_after || _print_ir_new_node(io, next, code, sptypes, used, maxlength_idx, label_dynamic_calls,
                                         line_info_postprinter, cfg, bb_idx, max_bb_idx_size, bb_color,
                                         line_info_preprinter, idx, i; final=false)
        i += 1
    end

    # peek at the nodes to be inserted after the current statement
    # (to determine of the statement itself is the final one)
    next = pop_new_node!(idx; attach_after=true)

    # then, print the current statement
    # FIXME: `only_after` is hack so that we can call this function to print uncompacted
    #        attach-after nodes when the current node has already been compated already
    if !only_after
        _print_ir_indentation(io, cfg, bb_idx, max_bb_idx_size, bb_color, line_info_preprinter, idx, i; final=next===nothing)
        if code isa CodeInfo
            stmt = statement_indices_to_labels(stmt, cfg)
        end
        show_type = type !== nothing && should_print_ssa_type(stmt)
        print_stmt(io, idx, stmt, code, sptypes, used, maxlength_idx, true, show_type, label_dynamic_calls, color_warntype)
        if type !== nothing # ignore types for pre-inference code
            if type === UNDEF
                # This is an error, but can happen if passes don't update their type information
                printstyled(io, "::#UNDEF", color=:red)
            else
                line_info_postprinter(io; type, used = idx in used, show_type, idx)
            end
        end
        println(io)
    end
    i += 1

    # finally, print new nodes that are to be inserted after the current statement
    while next !== nothing
        _print_ir_new_node(io, next, code, sptypes, used, maxlength_idx, label_dynamic_calls,
                           line_info_postprinter, cfg, bb_idx, max_bb_idx_size, bb_color,
                           line_info_preprinter, idx, i)
        i += 1
        next = pop_new_node!(idx; attach_after=true)
    end

    # increment the basic block counter
    if bb_idx <= length(cfg.blocks)
        bbrange = cfg.blocks[bb_idx].stmts
        if bb_idx <= length(cfg.blocks) && idx == last(bbrange)
            bb_idx += 1
        end
    end

    return bb_idx
end

function sorted_new_nodes(new_nodes)
    (; stmts, info) = new_nodes
    perm = filter(i -> isassigned(stmts.stmt, i), 1:length(stmts))
    return sort!(perm, by = i -> new_node_order(info[i], stmts.stmt[i], i))
end

function _new_nodes_iter(stmts, new_nodes, new_nodes_info, new_nodes_perm, new_nodes_idx)
    # separate iterators for the nodes that are inserted before resp. after each statement
    before_iter = Ref(1)
    after_iter = Ref(1)

    function get_new_node(idx::Int; attach_after=false)
        iter = attach_after ? after_iter : before_iter
        iter[] <= length(new_nodes_perm) || return nothing
        node_idx = new_nodes_perm[iter[]]

        # skip nodes
        while iter[] < new_nodes_idx ||                             # already compacted
              idx > new_nodes_info[node_idx].pos ||                 # not interested in
              new_nodes_info[node_idx].attach_after != attach_after
            iter[] += 1
            iter[] > length(new_nodes_perm) && return nothing
            node_idx = new_nodes_perm[iter[]]
        end

        if new_nodes_info[node_idx].pos != idx ||
           new_nodes_info[node_idx].attach_after != attach_after
            return nothing
        end

        iter[] += 1
        new_node = new_nodes[node_idx]
        new_node_inst = isassigned(new_nodes.stmt, node_idx) ? new_node[:stmt] : UNDEF
        new_node_type = isassigned(new_nodes.type, node_idx) ? new_node[:type] : UNDEF
        node_idx += length(stmts)
        return node_idx, new_node_inst, new_node_type
    end
    return get_new_node
end

function new_nodes_iter(ir::IRCode, new_nodes_perm=sorted_new_nodes(ir.new_nodes), new_nodes_idx=1)
    stmts = ir.stmts
    new_nodes = ir.new_nodes.stmts
    new_nodes_info = ir.new_nodes.info
    return _new_nodes_iter(stmts, new_nodes, new_nodes_info, new_nodes_perm, new_nodes_idx)
end

function new_nodes_iter(compact::IncrementalCompact)
    stmts = compact.result
    new_nodes = compact.new_new_nodes.stmts
    new_nodes_info = compact.new_new_nodes.info
    return _new_nodes_iter(stmts, new_nodes, new_nodes_info, sorted_new_nodes(compact.new_new_nodes), 1)
end

# print only line numbers on the left, some of the method names and nesting depth on the right
function inline_linfo_printer(code::Union{IRCode,CodeInfo})
    loc_annotations, loc_methods, loc_lineno = compute_ir_line_annotations(code)
    max_loc_width = maximum(length, loc_annotations)
    max_lineno_width = maximum(length, loc_lineno)
    max_method_width = maximum(length, loc_methods)

    function (io::IO, _indent::String, idx::Int)
        cols = (displaysize(io)::Tuple{Int,Int})[2]

        if idx == 0
            annotation = ""
            loc_method = ""
            lineno = ""
        elseif idx <= length(loc_annotations)
            # N.B.: The line array length not matching is invalid,
            # but let's be robust here
            annotation = loc_annotations[idx]
            loc_method = loc_methods[idx]
            lineno = loc_lineno[idx]
        else
            annotation = "!"
            loc_method = ""
            lineno = ""
        end
        # Print location information right aligned. If the line below is too long, it'll overwrite this,
        # but that's what we want.
        if get(io, :color, false)::Bool
            method_start_column = cols - max_method_width - max_loc_width - 2
            filler = " "^(max_loc_width-length(annotation))
            printstyled(io, "\e[$(method_start_column)G$(annotation)$(filler)$(loc_method)\e[1G", color = :light_black)
        end
        printstyled(io, lineno, " "^(max_lineno_width - length(lineno) + 1); color = :light_black)
        return ""
    end
end

statementidx_lineinfo_printer(f, code::IRCode) = f(code.debuginfo, :var"unknown scope")
statementidx_lineinfo_printer(f, code::CodeInfo) = f(code.debuginfo, :var"unknown scope")
statementidx_lineinfo_printer(code) = statementidx_lineinfo_printer(DILineInfoPrinter, code)

function stmts_used(io::IO, code::IRCode, warn_unset_entry=true)
    insts = code.stmts
    used = BitSet()
    for inst in insts
        scan_ssa_use!(push!, used, inst[:stmt])
    end
    new_nodes = code.new_nodes.stmts
    for nn in 1:length(new_nodes)
        if isassigned(new_nodes.stmt, nn)
            scan_ssa_use!(push!, used, new_nodes[nn][:stmt])
        elseif warn_unset_entry
            printstyled(io, "ERROR: New node array has unset entry\n", color=:red)
            warn_unset_entry = false
        end
    end
    return used
end

function stmts_used(::IO, code::CodeInfo)
    stmts = code.code
    used = BitSet()
    for stmt in stmts
        scan_ssa_use!(push!, used, stmt)
    end
    return used
end

function default_config(code::IRCode; debuginfo = :source_inline)
    return IRShowConfig(get_debuginfo_printer(code, debuginfo); bb_color=:normal)
end
default_config(code::CodeInfo; debuginfo = :source) = IRShowConfig(get_debuginfo_printer(code, debuginfo))
function default_config(io::IO, src)
    debuginfo = get(io, :debuginfo, nothing)
    debuginfo !== nothing && return default_config(src; debuginfo)
    return default_config(src)
end

function show_ir_stmts(io::IO, ir::Union{IRCode, CodeInfo, IncrementalCompact}, inds, config::IRShowConfig,
                       sptypes::Vector{VarState}, used::BitSet, cfg::CFG, bb_idx::Int; pop_new_node! = Returns(nothing))
    for idx in inds
        if config.should_print_stmt(ir, idx, used)
            bb_idx = show_ir_stmt(io, ir, idx, config, sptypes, used, cfg, bb_idx; pop_new_node!)
        elseif bb_idx <= length(cfg.blocks) && idx == cfg.blocks[bb_idx].stmts.stop
            bb_idx += 1
        end
    end
    return bb_idx
end

function finish_show_ir(io::IO, cfg::CFG, config::IRShowConfig)
    max_bb_idx_size = length(string(length(cfg.blocks)))
    config.line_info_preprinter(io, " "^(max_bb_idx_size + 2), 0)
    return nothing
end

function show_ir(io::IO, ir::IRCode, config::IRShowConfig=default_config(io, ir); pop_new_node! = new_nodes_iter(ir))
    used = stmts_used(io, ir)
    cfg = ir.cfg
    maxssaid = length(ir.stmts) + length(ir.new_nodes)
    let io = IOContext(io, :maxssaid=>maxssaid)
        show_ir_stmts(io, ir, 1:length(ir.stmts), config, ir.sptypes, used, cfg, 1; pop_new_node!)
    end
    finish_show_ir(io, cfg, config)
end

function warntype_type_class(@nospecialize(type))
    if type isa Union && is_expected_union(type)
        return SSA_WARN_TYPE_MILD
    elseif type isa Type && (!Base.isdispatchelem(type) || type == Core.Box)
        return SSA_WARN_TYPE_STRONG
    else
        return SSA_WARN_TYPE_STABLE
    end
end

function ssa_warntype_class(code::CodeInfo, idx::Int)
    types = code.ssavaluetypes
    types isa Vector || return SSA_WARN_TYPE_STABLE
    isassigned(types, idx) || return SSA_WARN_TYPE_STABLE
    return warntype_type_class(types[idx])
end

function show_ir(io::IO, ci::CodeInfo, config::IRShowConfig=default_config(io, ci);
                 pop_new_node! = Returns(nothing))
    used = stmts_used(io, ci)
    cfg = compute_basic_blocks(ci.code)
    parent = ci.parent
    sptypes = if parent isa MethodInstance
        sptypes_from_meth_instance(parent)
    else EMPTY_SPTYPES end
    ssa_warn_levels = fill(SSA_WARN_TYPE_STABLE, length(ci.code))
    for idx in used
        checkbounds(Bool, ssa_warn_levels, idx) || continue
        ssa_warn_levels[idx] = ssa_warntype_class(ci, idx)
    end
    let io = IOContext(io, :maxssaid=>length(ci.code), :ssa_warn_levels=>ssa_warn_levels)
        show_ir_stmts(io, ci, 1:length(ci.code), config, sptypes, used, cfg, 1; pop_new_node!)
    end
    finish_show_ir(io, cfg, config)
end

# Whether the statement or new node `id`, in the numbering of `compact.ir`, has been compacted already
# N.B.: `already_inserted` only considers the position of new nodes, not whether they were reached yet
function is_compacted(compact::IncrementalCompact, id::Int)
    nstmts, nnew = length(compact.ir.stmts), length(compact.ir.new_nodes)
    1 <= id <= nstmts && return id < compact.idx
    id -= nstmts
    1 <= id <= nnew && return id in compacted_new_nodes(compact)
    id -= nnew
    return 1 <= id <= length(compact.pending_nodes) && !(id in compact.pending_perm)
end

# The indices into `compact.ir.new_nodes` of the nodes that have been compacted already
compacted_new_nodes(compact::IncrementalCompact) = @view compact.perm[1:min(compact.new_nodes_idx-1, end)]

# What the compacted statement `id`, in the numbering of `compact.ir`, has been replaced by
function renamed_value(compact::IncrementalCompact, id::Int)
    isassigned(compact.ssa_rename, id) || return UNDEF
    val = compact.ssa_rename[id]
    return isa(val, Refined) ? val.val : val
end

function show_ir(io::IO, compact::IncrementalCompact, config::IRShowConfig=default_config(io, compact.ir))
    cfg = compact.ir.cfg


    # First print everything that has already been compacted

    # merge uses in uncompacted region into compacted uses
    used_compacted = BitSet(i for (i, x) in pairs(compact.used_ssas) if x != 0)
    used_uncompacted = stmts_used(io, compact.ir)
    for id in used_uncompacted
        is_compacted(compact, id) || continue
        ssa = renamed_value(compact, id)
        isa(ssa, SSAValue) && push!(used_compacted, ssa.id)
    end

    # while compacting, the end of the active result bb will not have been determined
    # (this is done post-hoc by `finish_current_bb!`), so determine it here from scratch.
    result_bbs = copy(compact.cfg_transform.result_bbs)
    if compact.active_result_bb <= length(result_bbs)
        # count the total number of nodes we'll add to this block
        input_bb_idx = block_for_inst(compact.ir.cfg, compact.idx)
        input_bb = compact.ir.cfg.blocks[input_bb_idx]
        count = 0
        for input_idx in input_bb.stmts.start:input_bb.stmts.stop
            pop_new_node! = new_nodes_iter(compact.ir)
            while pop_new_node!(input_idx) !== nothing
                count += 1
            end
            while pop_new_node!(input_idx; attach_after=true) !== nothing
                count += 1
            end
        end

        still_to_be_inserted = (last(input_bb.stmts) - compact.idx) + count

        result_bb = result_bbs[compact.active_result_bb]
        result_bbs[compact.active_result_bb] = BasicBlock(result_bb,
            StmtRange(first(result_bb.stmts), compact.result_idx+still_to_be_inserted))
    end
    compact_cfg = CFG(result_bbs, Int[first(result_bbs[i].stmts) for i in 2:length(result_bbs)])

    pop_new_node! = new_nodes_iter(compact)
    maxssaid = length(compact.result) + length(compact.new_new_nodes)
    bb_idx = let io = IOContext(io, :maxssaid=>maxssaid)
        show_ir_stmts(io, compact, 1:compact.result_idx-1, config, compact.ir.sptypes,
                      used_compacted, compact_cfg, 1; pop_new_node!)
    end


    # Print uncompacted nodes from the original IR

    # print a separator
    (_, width) = displaysize(io)
    stmts = compact.ir.stmts
    indent = length(string(length(stmts)))
    # config.line_info_preprinter(io, "", compact.idx)
    printstyled(io, "─"^(width-indent-1), '\n', color=:red)

    # while compacting, the start of the active uncompacted bb will have been overwritten.
    # this manifests as a stmt range end that is less than the start, so correct that.
    inputs_bbs = copy(cfg.blocks)
    for (i, bb) in enumerate(inputs_bbs)
        if bb.stmts.stop < bb.stmts.start
            inputs_bbs[i] = BasicBlock(bb,
                StmtRange(last(bb.stmts), last(bb.stmts)))
            # this is not entirely correct, and will result in the bb starting again,
            # but is the best we can do without changing how `finish_current_bb!` works.
        end
    end
    uncompacted_cfg = CFG(inputs_bbs, Int[first(inputs_bbs[i].stmts) for i in 2:length(inputs_bbs)])

    # sorting again could give another order, if a statement was changed in the meantime
    pop_new_node! = new_nodes_iter(compact.ir, compact.perm, compact.new_nodes_idx)
    maxssaid = length(compact.ir.stmts) + length(compact.ir.new_nodes)
    let io = IOContext(io, :maxssaid=>maxssaid)
        # first show any new nodes to be attached after the last compacted statement
        if compact.idx > 1
            show_ir_stmt(io, compact.ir, compact.idx-1, config, compact.ir.sptypes,
                         used_uncompacted, uncompacted_cfg, bb_idx; pop_new_node!, only_after=true)
        end

        # then show the actual uncompacted IR
        show_ir_stmts(io, compact.ir, compact.idx:length(stmts), config, compact.ir.sptypes,
                      used_uncompacted, uncompacted_cfg, bb_idx; pop_new_node!)
    end

    finish_show_ir(io, uncompacted_cfg, config)
end

## Explicit IR format ##

# The default (`:pretty`) format relies on alignment, box-drawing characters and color to
# convey information, which makes it hard to consume for anything but a human looking at a
# terminal. The `:explicit` format instead spells out everything as plain text, with one
# self-contained line per statement. See "Printing IR in an explicit format" in
# `doc/src/devdocs/ssair.md` for a description.

const irformat_modes = [:pretty, :explicit]
const default_irformat = Ref{Symbol}(:pretty)

function irformat(io::IO)
    format = get(io, :irformat, :default)
    format === :default && (format = default_irformat[])
    format in irformat_modes && return format::Symbol
    throw(ArgumentError("`irformat` must be one of the following: $(join([repr(mode) for mode in irformat_modes], ", "))"))
end

# The printer is used to debug the compiler, so it has to cope with IR that is broken: It must
# neither throw nor leave out anything, and point out what is invalid instead.

# Evaluate `f`, or describe the error if it throws
function explicit_guard(f, what)
    try
        return f()
    catch err
        err isa InterruptException && rethrow()
        return string("<", what, " failed: ", nameof(typeof(err)), ">")
    end
end

# The maximum length of a single value in the output, unless `:limit => false` is set
const EXPLICIT_VALUE_LIMIT = 1000

function print_explicit_text(io::IO, str::String)
    len = length(str)
    if get(io, :limit, false)::Bool && len > EXPLICIT_VALUE_LIMIT
        print(io, first(str, EXPLICIT_VALUE_LIMIT), "<+", len - EXPLICIT_VALUE_LIMIT, " characters>")
    else
        print(io, str)
    end
end

# Environment variables are not part of the code, and often contain secrets, but any object that
# contains `ENV` would show all of them
explicit_sprint(f, io::IO, @nospecialize(x)) =
    Base.ScopedValues.with(() -> sprint(f, x; context=io), Base.redact_env => true)

explicit_error(@nospecialize(x)) = "showing a $(nameof(typeof(x)))"

# How a value is shown is up to its type, so make sure that it can neither break the structure
# of the output nor terminate it.
function explicit_value(f, io::IO, @nospecialize(x))
    str = explicit_guard(() -> explicit_sprint(f, io, x), explicit_error(x))
    all(isprint, str) && return str
    # control characters, line separators, invalid characters, etc.
    return escape_string(str, (); keep='\\')
end

print_explicit_value(f, io::IO, @nospecialize(x)) = print_explicit_text(io, explicit_value(f, io, x))
print_explicit_const(io::IO, @nospecialize(x)) =
    print_explicit_text(io, sprint(show_explicit_const, x, Any[]; context=io))
print_explicit_type(io::IO, @nospecialize(x)) =
    print_explicit_text(io, sprint(show_explicit_type, x, Any[]; context=io))

# Print the elements of a list, any of which may be undefined
function print_explicit_list(print_item, io::IO, xs, start::Int=1)
    for i = start:length(xs)
        i == start || print(io, ", ")
        isassigned(xs, i) ? print_item(io, xs[i]) : print(io, "undef")
    end
end

# Print a list of names as a note, unless it is empty
print_explicit_note(io::IO, note::String, names::Vector{String}) =
    isempty(names) || print(io, " ; ", note, "=[", join(names, ", "), "]")

# Whether the output `str` for `x` identifies its type, unlike e.g. that of a `BigInt`
function has_identifying_show(@nospecialize(x), str::String)
    isa(x, Union{Module,Method,MethodInstance,CodeInstance,LineNumberNode,GlobalRef,Array,Memory}) && return true
    m = which(show, Tuple{IO, typeof(x)})
    return (Base.unwrap_unionall(m.sig)::DataType).parameters[3] === Any ||
        (m.module === Base && (isa(x, Function) ||
            (isempty(typeof(x).parameters) && startswith(str, string(nameof(typeof(x)), "(")))))
end

# Print a constant such that it can neither be mistaken for a constant of another type, nor for
# a reference or any other part of the output.
function show_explicit_const(io::IO, @nospecialize(x), ancestors::Vector{Any})
    show_const(io, x) = show_explicit_const(io, x, ancestors)
    if isa(x, Union{Int8,Int16,Int32,Int64,Int128}) && !isa(x, Int)
        print(io, typeof(x), "(", x, ")")
    elseif isa(x, Union{Float16,Float32,Float64}) && isnan(x) && x !== typeof(x)(NaN)
        bits = reinterpret(Base.uinttype(typeof(x)), x)
        print(io, "reinterpret(", typeof(x), ", ", repr(bits), ")")
    elseif isa(x, Union{Nothing,Missing,Bool,Int,UInt8,UInt16,UInt32,UInt64,UInt128,Float16,Float32,Float64,Char,String,Symbol})
        print(io, explicit_value(show, io, x))
    elseif isa(x, Union{Type,Core.TypeofVararg,Core.Const,Core.PartialStruct})
        # inference replaces unreachable statements by a `Core.Const` of the statement
        show_explicit_type(io, x, ancestors)
    elseif isa(x, Union{SSAValue,SlotNumber,Argument})
        print(io, "Core.", nameof(typeof(x)), "(", getfield(x, 1), ")")
    elseif isa(x, QuoteNode)
        print(io, "QuoteNode(")
        show_const(io, x.value)
        print(io, ")")
    elseif isa(x, Union{GotoNode,GotoIfNot,ReturnNode,EnterNode,PhiNode,PhiCNode,PiNode,UpsilonNode,NewvarNode})
        # as a constant, this does not refer to the statements and basic blocks of the surrounding code
        enter_explicit(io, x, ancestors) || return nothing
        print(io, "Core.", nameof(typeof(x)), "(")
        for i = 1:nfields(x)
            i == 1 || print(io, ", ")
            if !isdefined(x, i)
                print(io, "undef")
                continue
            end
            val = getfield(x, i)
            if isa(val, Vector{Any})
                print(io, "Any[")
                print_explicit_list(show_const, io, val)
                print(io, "]")
            else
                show_const(io, val)
            end
        end
        print(io, ")")
        pop!(ancestors)
    elseif isa(x, Base.EnvDict)
        print(io, "<Base.EnvDict>") # see `explicit_sprint`
    elseif isa(x, Expr)
        print_explicit_expr(show_const, io, x, ancestors)
    elseif isa(x, Tuple)
        print(io, "(")
        print_explicit_list(show_const, io, x)
        print(io, length(x) == 1 ? ",)" : ")")
    elseif isa(x, Core.SimpleVector)
        print(io, "svec(")
        print_explicit_list(show_const, io, x)
        print(io, ")")
    else
        shown = explicit_guard(() -> Some(explicit_sprint(show, io, x)), explicit_error(x))
        shown isa String && return print(io, shown) # the error
        str = something(shown)
        if all(isprint, str) && !occursin(r"%-?\d| ; ", str) &&
           explicit_guard(() -> has_identifying_show(x, str), "") === true
            print(io, str)
        else
            print(io, "<")
            show_explicit_type(io, typeof(x), ancestors)
            print(io, " ", repr(str), ">")
        end
    end
    nothing
end

# This is limited to not overflow the stack
const EXPLICIT_MAX_DEPTH = 1000

# Whether `x` can be visited. If so, it is added to `ancestors`.
function enter_explicit(io::Union{IO,Nothing}, @nospecialize(x), ancestors::Vector{Any})
    msg = any(y -> y === x, ancestors) ? "<cyclic expression>" :
          length(ancestors) >= EXPLICIT_MAX_DEPTH ? "<expression nested too deeply>" : nothing
    msg === nothing && return (push!(ancestors, x); true)
    io === nothing || print(io, msg)
    return false
end

function print_explicit_expr(print_arg, io::IO, ex::Expr, ancestors::Vector{Any})
    enter_explicit(io, ex, ancestors) || return nothing
    print(io, "Expr(", explicit_value(show, io, ex.head))
    isempty(ex.args) || print(io, ", ")
    print_explicit_list(print_arg, io, ex.args)
    print(io, ")")
    pop!(ancestors)
    nothing
end

function show_explicit_type(io::IO, @nospecialize(type), ancestors::Vector{Any})
    if type === UNDEF
        print(io, "undef")
    elseif isa(type, Core.Const)
        print(io, "Core.Const(")
        show_explicit_const(io, type.val, ancestors)
        print(io, ")")
    elseif isa(type, Core.PartialStruct) && !any(x -> x === type, ancestors)
        push!(ancestors, type)
        print(io, "Core.PartialStruct(")
        show_explicit_type(io, type.typ, ancestors)
        print(io, ", ", explicit_value(show, io, type.undefs), ", Any[")
        print_explicit_list((io, x) -> show_explicit_type(io, x, ancestors), io, type.fields)
        print(io, "])")
        pop!(ancestors)
    elseif isa(type, Union{Type,TypeVar,Core.TypeofVararg,Core.PartialStruct,Core.PartialOpaque,Core.InterConditional}) ||
           typeof(type).name.module === parentmodule(IRCode)
        print(io, explicit_value(print, io, type))
    else # not a valid type
        show_explicit_const(io, type, ancestors)
    end
    nothing
end

# These are printed even if they are not defined
const UNDEF_BLOCK = BasicBlock(StmtRange(1, 0))

explicit_cfg(blocks::Vector{BasicBlock}) =
    CFG(BasicBlock[isassigned(blocks, i) ? blocks[i] : UNDEF_BLOCK for i in 1:length(blocks)], Int[])

struct ExplicitNewNode
    idx::Int                    # the number of the node
    info::NewNodeInfo
    stream::InstructionStream   # `stream[stream_idx]` is the node itself
    stream_idx::Int
    pending::Bool               # whether this is from `compact.pending_nodes`
end

# Append the nodes `inds` of `nodes`, which are numbered starting from `offset + 1`, and in the order in
# which they are placed among those with the same position
function add_explicit_new_nodes!(list::Vector{ExplicitNewNode}, nodes::NewNodeStream, inds, offset::Int, pending::Bool=false)
    for i in inds
        push!(list, ExplicitNewNode(offset + i, nodes.info[i], nodes.stmts, i, pending))
    end
    # N.B.: this is stable
    return sort!(list, by = node -> (node.info.pos, node.info.attach_after))
end

# The indices of all new nodes, also of those that are undefined, in the order in which they are placed
ordered_new_nodes((; stmts, info)::NewNodeStream) =
    sort!(collect(1:length(info)), by = i -> new_node_order(info[i], _stmt(stmts, i), i))

mutable struct ExplicitIRPrinter
    const code::Union{IRCode,CodeInfo,IncrementalCompact}
    # An `IncrementalCompact` has two sections, `:compacted` and `:uncompacted`, which number their
    # statements and basic blocks independently. Otherwise, there only is a `:main` section.
    const section::Symbol
    const cfg::CFG
    const sptypes::Vector{VarState}
    const nvars::Int
    const new_nodes::Vector{ExplicitNewNode}
    const debuginfo # ::Union{Nothing,DebugInfo,DebugInfoStream}
    const label_dynamic_calls::Bool
    const warntype::Bool
    const used::BitSet
    const files::Vector{Pair{Symbol,String}} # the paths in locations and how these are shortened
    const types::IdDict{Any,String} # how types are shown, since most of them occur many times
    # the statement that is currently printed
    pending::Bool
    const invalid::Vector{String}
    const ancestors::Vector{Any}
end
function ExplicitIRPrinter(code, section::Symbol, cfg::CFG, sptypes::Vector{VarState}, nvars::Int,
                           new_nodes::Vector{ExplicitNewNode}, debuginfo;
                           label_dynamic_calls::Bool=true, warntype::Bool=false,
                           files::Vector{Pair{Symbol,String}}=Pair{Symbol,String}[],
                           types::IdDict{Any,String}=IdDict{Any,String}())
    return ExplicitIRPrinter(code, section, cfg, sptypes, nvars, new_nodes, debuginfo,
                             label_dynamic_calls, warntype, BitSet(), files, types, false, String[], Any[])
end
ExplicitIRPrinter(code, section::Symbol, cfg::CFG, ir::IRCode, new_nodes::Vector{ExplicitNewNode}, debuginfo; kwargs...) =
    ExplicitIRPrinter(code, section, cfg, ir.sptypes, length(ir.argtypes), new_nodes, debuginfo; kwargs...)

# What the statements that are printed in this section belong to
section_code(p::ExplicitIRPrinter) = p.section === :uncompacted ? p.code.ir : p.code

print_explicit_type(io::IO, p::ExplicitIRPrinter, @nospecialize(x)) =
    print_explicit_text(io, get!(() -> sprint(show_explicit_type, x, Any[]; context=io), p.types, x))

# Determine the section and number that a reference refers to. If it refers to a statement that
# has been compacted into something else, return the replacement instead.
function resolve_explicit_ref(p::ExplicitIRPrinter, @nospecialize(ref::Union{SSAValue,OldSSAValue,NewSSAValue}))
    compact = p.code
    if !isa(compact, IncrementalCompact)
        return isa(ref, SSAValue) ? (:main, ref.id) : (:unknown, ref.id)
    end
    if isa(ref, NewSSAValue)
        return (:compacted, ref.id < 0 ? length(compact.result) - ref.id : ref.id)
    elseif isa(ref, SSAValue) && (p.section === :compacted || p.pending)
        # N.B.: The nodes in `compact.pending_nodes` already use the new numbering
        return (:compacted, ref.id)
    end
    is_compacted(compact, ref.id) || return (:uncompacted, ref.id)
    val = renamed_value(compact, ref.id)
    if isa(val, SSAValue)
        return (:compacted, val.id)
    elseif isa(val, NewSSAValue)
        return resolve_explicit_ref(p, val)
    elseif isa(val, OldSSAValue) || val === UNDEF
        return (:uncompacted, ref.id)
    end
    return Some{Any}(val)
end

function is_valid_explicit_ref(p::ExplicitIRPrinter, section::Symbol, id::Int)
    code = p.code
    if section === :main
        return 1 <= id <= _nstmts(code) + length(p.new_nodes)
    elseif section === :compacted
        nresult = length(code.result)
        return 1 <= id < code.result_idx || nresult < id <= nresult + length(code.new_new_nodes)
    elseif section === :uncompacted
        return !is_compacted(code, id) &&
            1 <= id <= length(code.ir.stmts) + length(code.ir.new_nodes) + length(code.pending_nodes)
    end
    return false
end

function print_explicit_ref(io::IO, p::ExplicitIRPrinter, valid::Bool, ref::String)
    valid || ref in p.invalid || push!(p.invalid, ref)
    print(io, ref)
end

# This follows the Julia syntax: In a call, `:x` is a symbol, which is a `QuoteNode` in the IR,
# while an `Expr` is written like a call to its constructor, where `:x` is a plain `Symbol`.
function print_explicit_operand(io::IO, p::ExplicitIRPrinter, @nospecialize(x), in_expr::Bool=false)
    if isa(x, Expr)
        print_explicit_expr((io, x) -> print_explicit_operand(io, p, x, true), io, x, p.ancestors)
        if isexpr(x, :static_parameter, 1) && isassigned(x.args, 1) && has_sptypes(p.code)
            i = x.args[1]
            i isa Int && 1 <= i <= length(p.sptypes) || push!(p.invalid, i isa Int ? "static_parameter $i" : "static_parameter")
        end
    elseif isa(x, Union{SSAValue,OldSSAValue,NewSSAValue})
        ref = resolve_explicit_ref(p, x)
        if ref isa Some
            print_explicit_operand(io, p, ref.value, in_expr)
        else
            section, id = ref
            str = section === p.section ? "%$id" : "$section.%$id"
            print_explicit_ref(io, p, is_valid_explicit_ref(p, section, id), str)
        end
    elseif isa(x, SlotNumber)
        print_explicit_ref(io, p, 1 <= x.id <= p.nvars, "_$(x.id)")
    elseif isa(x, Argument)
        print_explicit_ref(io, p, 1 <= x.n <= p.nvars, "_$(x.n)")
    elseif isa(x, Core.BindingPartition) || (isa(x, GlobalRef) && all(isprint, string(x.name)))
        # a `BindingPartition` is what a `GlobalRef` is resolved to
        print_explicit_value((io, x) -> show_unquoted(io, x, 0, 0), io, x)
    elseif isa(x, Symbol) && !in_expr
        print(io, "var", repr(string(x)))
    elseif isa(x, QuoteNode) && isa(x.value, Symbol) && !in_expr
        print_explicit_const(io, x.value)
    else
        print_explicit_const(io, x)
    end
    nothing
end

# There are no static parameters to refer to in lowered code
has_sptypes(code::CodeInfo) = code.parent isa MethodInstance
has_sptypes(::Union{IRCode,IncrementalCompact}) = true

print_explicit_operands(io::IO, p::ExplicitIRPrinter, args::Vector{Any}, start::Int=1) =
    print_explicit_list((io, x) -> print_explicit_operand(io, p, x), io, args, start)

# `dest` is the index of a statement in a `CodeInfo`, and that of a basic block otherwise.
# It has to be one of the `edges` of the current block, otherwise the CFG is inconsistent.
function print_explicit_target(io::IO, p::ExplicitIRPrinter, dest::Int, edges::Vector{Int})
    if p.code isa CodeInfo
        # There is no basic block to refer to if the target does not exist
        1 <= dest <= _nstmts(p.code) || return print_explicit_ref(io, p, false, "%$dest")
        dest = block_for_inst(p.cfg, dest)
    end
    print_explicit_block_ref(io, p, dest, edges)
end

function print_explicit_edge(io::IO, p::ExplicitIRPrinter, edge::Int, preds::Vector{Int})
    if p.code isa CodeInfo
        # This is the index of the statement that ends the basic block
        bb_idx = 1 <= edge <= _nstmts(p.code) ? block_for_inst(p.cfg, edge) : 0
        if bb_idx == 0 || edge != last(p.cfg.blocks[bb_idx].stmts)
            return print_explicit_ref(io, p, false, "%$edge")
        end
    end
    print_explicit_target(io, p, edge, preds)
end

function print_explicit_block_ref(io::IO, p::ExplicitIRPrinter, dest::Int, edges::Vector{Int})
    exists = 1 <= dest <= length(p.cfg.blocks)
    # Edges get removed ahead of time while compacting, the statements only follow later
    is_edge = dest in edges || (p.section === :uncompacted && p.code.cfg_transform.cfg_transforms_enabled)
    print_explicit_ref(io, p, exists && is_edge, "#$dest")
end

function explicit_call_kind(p::ExplicitIRPrinter, call::Expr)
    # The numbering of the arguments has to match what the type is looked up in
    code = p.pending ? p.code : section_code(p)
    isassigned(call.args, 1) || return "unknown"
    kind = explicit_guard(() -> call_kind(call, code, p.sptypes), "call_kind")
    kind isa Symbol || return "unknown"
    p.label_dynamic_calls || kind === :intrinsic || kind === :builtin || return "call"
    return kind === :dynamic_builtin ? "dynamic builtin" : string(kind)
end

function print_explicit_stmt(io::IO, p::ExplicitIRPrinter, @nospecialize(stmt), bb_idx::Int)
    blocks = p.cfg.blocks
    preds, succs = checkbounds(Bool, blocks, bb_idx) ? (blocks[bb_idx].preds, blocks[bb_idx].succs) : (Int[], Int[])
    if isa(stmt, GotoNode)
        print(io, "goto ")
        print_explicit_target(io, p, stmt.label, succs)
    elseif isa(stmt, GotoIfNot)
        print(io, "goto ")
        print_explicit_target(io, p, stmt.dest, succs)
        print(io, " if not ")
        print_explicit_operand(io, p, stmt.cond)
        print(io, " else ")
        # N.B.: this always is a basic block, even in a `CodeInfo`
        print_explicit_block_ref(io, p, bb_idx + 1, succs)
    elseif isa(stmt, ReturnNode)
        if isdefined(stmt, :val)
            print(io, "return ")
            print_explicit_operand(io, p, stmt.val)
        else
            print(io, "unreachable")
        end
    elseif isa(stmt, EnterNode)
        print(io, "enter catch=")
        stmt.catch_dest == 0 ? print(io, "none") : print_explicit_target(io, p, stmt.catch_dest, succs)
        if isdefined(stmt, :scope)
            print(io, " scope=")
            print_explicit_operand(io, p, stmt.scope)
        end
    elseif isa(stmt, PhiNode)
        print(io, "phi(")
        # These should have the same length
        for i = 1:max(length(stmt.edges), length(stmt.values))
            i == 1 || print(io, ", ")
            edge = i <= length(stmt.edges) ? Int(stmt.edges[i]) : nothing
            edge === nothing ? print_explicit_ref(io, p, false, "missing edge") :
            edge == 0 ? print(io, "entry") : print_explicit_edge(io, p, edge, preds)
            print(io, " => ")
            i <= length(stmt.values) || print_explicit_ref(io, p, false, "missing value")
            i <= length(stmt.values) || continue
            isassigned(stmt.values, i) ? print_explicit_operand(io, p, stmt.values[i]) : print(io, "undef")
        end
        print(io, ")")
    elseif isa(stmt, PhiCNode)
        print(io, "phic(")
        print_explicit_operands(io, p, stmt.values)
        print(io, ")")
    elseif isa(stmt, UpsilonNode)
        print(io, "upsilon(")
        isdefined(stmt, :val) ? print_explicit_operand(io, p, stmt.val) : print(io, "undef")
        print(io, ")")
    elseif isa(stmt, PiNode)
        print(io, "pi(")
        print_explicit_operand(io, p, stmt.val)
        print(io, ", ")
        print_explicit_type(io, p, stmt.typ)
        print(io, ")")
    elseif isexpr(stmt, :(=), 2) && isassigned(stmt.args, 1) && isassigned(stmt.args, 2)
        print(io, "assign ")
        print_explicit_operand(io, p, stmt.args[1])
        print(io, " = ")
        rhs = stmt.args[2]
        # there is no control flow and only a single assignment within a statement
        isa(rhs, Expr) && !isexpr(rhs, :(=)) ? print_explicit_stmt(io, p, rhs, bb_idx) :
                                               print_explicit_operand(io, p, rhs)
    elseif isexpr(stmt, :call) && length(stmt.args) >= 1
        print(io, explicit_call_kind(p, stmt), " ")
        isassigned(stmt.args, 1) ? print_explicit_operand(io, p, stmt.args[1]) : print(io, "undef")
        print(io, "(")
        print_explicit_operands(io, p, stmt.args, 2)
        print(io, ")")
    elseif explicit_invokee(stmt) !== nothing && length(stmt.args) >= 2 && isassigned(stmt.args, 2)
        print(io, isa(stmt.args[1], CodeInstance) ? "invoke " : "dynamic invoke ")
        print_explicit_operand(io, p, stmt.args[2])
        print(io, "(")
        print_explicit_operands(io, p, stmt.args, 3)
        print(io, ")")
    else
        print_explicit_operand(io, p, stmt)
    end
    nothing
end

function explicit_invokee(@nospecialize(stmt))
    isexpr(stmt, :invoke) && isassigned(stmt.args, 1) || return nothing
    callee = stmt.args[1]
    return isa(callee, Union{MethodInstance,CodeInstance}) ? callee : nothing
end

# Whether the statement can be used as a value, i.e. whether its type is of any interest
function has_ssa_value(@nospecialize stmt)
    if isa(stmt, Expr)
        return !(stmt.head in (:gc_preserve_end, :meta, :leave, :pop_exception, :latestworld))
    end
    return !isa(stmt, Union{GotoNode, GotoIfNot, ReturnNode, EnterNode})
end

# Call `f` on every reference to a statement. Other than `userefs`, this tolerates any malformed
# statement, and considers all expressions since all of them are printed.
function foreach_explicit_ref(f, @nospecialize(stmt))
    if isa(stmt, Union{PhiNode,PhiCNode})
        foreach_explicit_operands(f, stmt.values)
    elseif isa(stmt, GotoIfNot)
        foreach_explicit_operand(f, stmt.cond)
    elseif isa(stmt, EnterNode)
        isdefined(stmt, :scope) && foreach_explicit_operand(f, stmt.scope)
    elseif isa(stmt, Union{ReturnNode,UpsilonNode,PiNode})
        isdefined(stmt, :val) && foreach_explicit_operand(f, stmt.val)
    else
        foreach_explicit_operand(f, stmt)
    end
    nothing
end
# N.B.: Any of the above are constants if they are an operand, see `show_explicit_const`
function foreach_explicit_operand(f, @nospecialize(x), ancestors::Vector{Any}=Any[])
    if isa(x, Union{SSAValue,OldSSAValue,NewSSAValue})
        f(x)
    elseif isa(x, Expr)
        enter_explicit(nothing, x, ancestors) || return nothing
        foreach_explicit_operands(f, x.args, ancestors)
        pop!(ancestors)
    end
    nothing
end
function foreach_explicit_operands(f, args::Vector{Any}, ancestors::Vector{Any}=Any[])
    for i = 1:length(args)
        isassigned(args, i) && foreach_explicit_operand(f, args[i], ancestors)
    end
end

# Record what is used by the statements in `inds` and the new nodes of `p` in the printers for
# the sections that these uses refer to.
function record_explicit_uses!(printers, p::ExplicitIRPrinter, inds::UnitRange{Int})
    function record(@nospecialize ref)
        target = resolve_explicit_ref(p, ref)
        target isa Some && return
        section, id = target
        for q in printers
            q.section === section && is_valid_explicit_ref(q, section, id) && push!(q.used, id)
        end
    end
    code = section_code(p)
    for idx in inds
        foreach_explicit_ref(record, _stmt(code, idx))
    end
    for node in p.new_nodes
        p.pending = node.pending
        foreach_explicit_ref(record, _stmt(node.stream, node.stream_idx))
    end
    p.pending = false
    nothing
end

function explicit_warntype_note(@nospecialize(type))
    cls = warntype_type_class(type)
    return cls === SSA_WARN_TYPE_STRONG ? "unstable" :
           cls === SSA_WARN_TYPE_MILD ? "small-union" : nothing
end

# Paths are long and the same for most statements, so only print the last part of them, and list
# the whole paths at the end. This has to remain unique.
function explicit_file_name!(files::Vector{Pair{Symbol,String}}, file::Symbol)
    for (path, name) in files
        path === file && return name
    end
    path = string(file)
    is_unique(name) = !any(((_, other),) -> other == name, files)
    dir, name = splitdir(path)
    isempty(name) && (name = path)
    while !is_unique(name)
        parent, last_dir = splitdir(dir)
        (isempty(last_dir) || parent == dir) && break
        dir, name = parent, joinpath(last_dir, name)
    end
    unique_name, n = name, 1
    while !is_unique(unique_name)
        n += 1
        unique_name = "$name<$n>"
    end
    push!(files, file => unique_name)
    return unique_name
end

function explicit_location(p::ExplicitIRPrinter, @nospecialize(debuginfo), pc::Int)
    scopes = buildLineInfoNode(debuginfo, :var"unknown scope", pc)
    isempty(scopes) && return nothing
    return "loc=" * join(("$(normalize_method_name(s))@$(explicit_file_name!(p.files, s.file)):$(s.line)" for s in scopes), " -> ")
end

function print_explicit_files(io::IO, p::ExplicitIRPrinter)
    for (path, name) in p.files
        path = Base.fixup_stdlib_path(string(path))
        path == name && continue
        print_explicit_value(print, io, string("file ", repr(name), " = ", repr(path)))
        println(io)
    end
end

const EXPLICIT_EFFECT_FLAG_NAMES = Pair{UInt32,String}[
    IR_FLAG_CONSISTENT  => "consistent",
    IR_FLAG_EFFECT_FREE => "effect_free",
    IR_FLAG_NOTHROW     => "nothrow",
    IR_FLAG_TERMINATES  => "terminates",
    IR_FLAG_NOUB        => "noub",
    IR_FLAG_NORTCALL    => "nortcall",
    IR_FLAG_RESET_SAFE  => "reset_safe"]

const EXPLICIT_FLAG_NAMES = Pair{UInt32,String}[
    IR_FLAG_INBOUNDS    => "inbounds",
    IR_FLAG_INLINE      => "inline",
    IR_FLAG_NOINLINE    => "noinline",
    IR_FLAG_REFINED     => "refined",
    # N.B.: This can be out of date, so do not confuse it with the note `unused`
    IR_FLAG_UNUSED      => "marked_unused",
    IR_FLAG_EFIIMO      => "effect_free_if_inaccessiblememonly",
    IR_FLAG_INACCESSIBLEMEM_OR_ARGMEM => "inaccessiblemem_or_argmemonly",
    IR_FLAG_RSIIMO      => "reset_safe_if_inaccessiblememonly"]

const EXPLICIT_KNOWN_FLAGS = mapreduce(first, |, [EXPLICIT_EFFECT_FLAG_NAMES; EXPLICIT_FLAG_NAMES])

flag_names(flag::UInt32, names::Vector{Pair{UInt32,String}}) = String[name for (bit, name) in names if !iszero(flag & bit)]

# The effects that inference found for the function that an `invoke` calls
function explicit_callee_flags(@nospecialize(callee))
    # N.B.: The effects are not set before inference has finished
    callee isa CodeInstance && isdefined(callee, :rettype) && !iszero(callee.ipo_purity_bits) || return UInt32(0)
    return flags_for_effects(ipo_effects(callee))
end

# Most statements have most of the effects, and those they do not have are what prevents an
# optimization. So list these, but any other flag only if it is set.
function print_explicit_flags(io::IO, @nospecialize(stmt), flag::Union{Nothing,UInt32}, callee_flag::UInt32)
    flag === nothing && return print(io, " ; flags=undef")
    unproven = ~flag
    if isa(stmt, Union{GotoNode,GotoIfNot,ReturnNode,EnterNode})
        # The optimizer only determines these for control flow, see `stmt_effect_flags`
        unproven &= IR_FLAG_CONSISTENT | IR_FLAG_NOTHROW | IR_FLAG_NOUB
        flag &= ~IR_FLAG_UNUSED # there is no value
    elseif isa(stmt, Union{PhiNode,PiNode})
        # These only matter for calls, but e.g. a phi node that is not known to be consistent keeps
        # the whole function from being so, see `ScanStmt`
        unproven &= ~(IR_FLAG_NORTCALL | IR_FLAG_RESET_SAFE)
    end
    names = flag_names(unproven, EXPLICIT_EFFECT_FLAG_NAMES)
    if length(names) == length(EXPLICIT_EFFECT_FLAG_NAMES)
        print(io, " ; unproven=all")
    else
        print_explicit_note(io, "unproven", names)
    end
    # The optimizer does not always make use of what is known about the function that is called
    print_explicit_note(io, "unrecorded", flag_names(unproven & callee_flag, EXPLICIT_EFFECT_FLAG_NAMES))
    names = flag_names(flag, EXPLICIT_FLAG_NAMES)
    unknown = flag & ~EXPLICIT_KNOWN_FLAGS
    iszero(unknown) || push!(names, repr(unknown))
    print_explicit_note(io, "flags", names)
    return nothing
end

function print_explicit_line(io::IO, p::ExplicitIRPrinter, idx::Int, @nospecialize(stmt), @nospecialize(type),
                             bb_idx::Int, note::Union{Nothing,String}, @nospecialize(debuginfo), pc::Int,
                             flag::Union{Nothing,UInt32})
    print(io, "  %", idx)
    if stmt === UNDEF
        print(io, " = undef")
        note === nothing || print(io, " ; ", note)
        println(io)
        return nothing
    end
    has_value = has_ssa_value(stmt)
    is_used = idx in p.used
    if type !== nothing && has_value # there are no types in pre-inference code
        print(io, " :: ")
        print_explicit_type(io, p, type)
    end
    empty!(p.invalid)
    empty!(p.ancestors)
    # N.B.: This is not expected to fail, but losing a single statement is better than losing all
    print(io, " = ", explicit_guard("printing this statement") do
        sprint((io, stmt) -> print_explicit_stmt(io, p, stmt, bb_idx), stmt; context=io)
    end)

    if p.warntype && is_used && type !== nothing && has_value
        warning = explicit_warntype_note(type)
        warning === nothing || print(io, " ; ", warning)
    end
    if isa(stmt, Core.Const) && type === Union{}
        # inference replaces the statements it never reaches
        print(io, " ; unreached")
    elseif has_value && !is_used && !isexpr(stmt, :(=))
        print(io, " ; unused")
        # see `widen_call_result`
        type === Any && isexpr(stmt, (:call, :invoke)) && print(io, " ; type may be widened")
    end
    note === nothing || print(io, " ; ", note)
    print_explicit_note(io, "invalid", p.invalid)
    callee = explicit_invokee(isexpr(stmt, :(=), 2) && isassigned(stmt.args, 2) ? stmt.args[2] : stmt)
    if callee !== nothing
        print(io, " ; sig=")
        print_explicit_type(io, p, callee isa CodeInstance ? get_ci_abi(callee) : callee.specTypes)
    end
    get(io, :irflags, false)::Bool && print_explicit_flags(io, stmt, flag, explicit_callee_flags(callee))
    if debuginfo !== nothing
        loc = explicit_guard(() -> explicit_location(p, debuginfo, pc), "looking up the location")
        if loc !== nothing
            print(io, " ; ")
            print_explicit_value(print, io, loc)
        end
    end
    println(io)
    return nothing
end

_nstmts(code::IRCode) = length(code.stmts)
_nstmts(code::IncrementalCompact) = length(code.result)
_nstmts(code::CodeInfo) = length(code.code)

function print_explicit_new_node(io::IO, p::ExplicitIRPrinter, node::ExplicitNewNode, bb_idx::Int)
    (; stream, stream_idx, info) = node
    p.pending = node.pending
    print_explicit_line(io, p, node.idx, _stmt(stream, stream_idx), _type(stream, stream_idx), bb_idx,
                        string("new=", info.attach_after ? "after" : "before", " %", info.pos),
                        explicit_codelocs(p.debuginfo, stream), stream_idx, get(stream.flag, stream_idx, nothing))
    p.pending = false
    nothing
end

# An `IRCode` stores the locations of its statements separately from what they refer to.
# N.B.: `ir.debuginfo.codelocs` is only correct for `ir.stmts` if it is not being compacted
explicit_codelocs(debuginfo, ::InstructionStream) = debuginfo
function explicit_codelocs(debuginfo::DebugInfoStream, stream::InstructionStream)
    debuginfo = copy(debuginfo)
    debuginfo.codelocs = stream.line
    return debuginfo
end

function print_explicit_block(io::IO, p::ExplicitIRPrinter, bb_idx::Int)
    blocks = p.cfg.blocks
    bb = blocks[bb_idx]
    bb === UNDEF_BLOCK && return println(io, "#", bb_idx, ": undef")
    # Predecessor 0 is a virtual edge from outside of the function
    pred(i) = i == 0 ? (bb_idx == 1 ? "entry" : "exception") : "#$i"
    print(io, "#", bb_idx, ": preds=[", join((pred(i) for i in bb.preds), ", "),
              "] succs=[", join(("#$i" for i in bb.succs), ", "), "]")
    # Every edge has to be stored in both blocks
    invalid = String[]
    for i in bb.preds
        i == 0 || (checkbounds(Bool, blocks, i) && bb_idx in blocks[i].succs) || push!(invalid, "#$i")
    end
    for i in bb.succs
        (checkbounds(Bool, blocks, i) && bb_idx in blocks[i].preds) || push!(invalid, "#$i")
    end
    print_explicit_note(io, "invalid", unique!(invalid))
    # The blocks have to cover all statements in order. This is only restored after compaction.
    if p.section === :main
        start = bb_idx == 1 ? 1 : last(blocks[bb_idx-1].stmts) + 1
        stop = bb_idx == length(blocks) ? _nstmts(p.code) : max(start, last(bb.stmts))
        (first(bb.stmts), last(bb.stmts)) == (start, stop) ||
            print(io, " ; invalid range=%", first(bb.stmts), ":%", last(bb.stmts))
    end
    println(io)
end

# Print the statements `inds` and all new nodes, starting with the basic block `first_bb`.
# There are no statements in the blocks after `last_bb` yet.
function print_explicit_stmts(io::IO, p::ExplicitIRPrinter, inds::UnitRange{Int}, first_bb::Int, last_bb::Int)
    (; cfg, new_nodes) = p
    nblocks = min(last_bb, length(cfg.blocks))
    bb_idx = Ref(first_bb - 1)
    # N.B.: While compacting, only the end of a block is reliable
    ends_before(bb, idx) = bb < first_bb || idx > last(cfg.blocks[bb].stmts)
    function enter_block(idx)
        while bb_idx[] < nblocks && ends_before(bb_idx[], idx)
            bb_idx[] += 1
            print_explicit_block(io, p, bb_idx[])
        end
    end
    code = section_code(p)
    stream = code isa IRCode ? code.stmts : code isa IncrementalCompact ? code.result : nothing
    debuginfo = stream === nothing ? p.debuginfo : explicit_codelocs(p.debuginfo, stream)
    flags = stream === nothing ? code.ssaflags : stream.flag
    next = Ref(1)
    # Print all nodes up to those before resp. after `idx`, including any with an invalid position
    function flush_new_nodes(idx, attach_after)
        while next[] <= length(new_nodes)
            node = new_nodes[next[]]
            (node.info.pos, node.info.attach_after) <= (idx, attach_after) || break
            enter_block(node.info.pos)
            print_explicit_new_node(io, p, node, bb_idx[])
            next[] += 1
        end
    end
    for idx in inds
        flush_new_nodes(idx, false)
        enter_block(idx)
        outside = bb_idx[] < first_bb || (bb_idx[] < last_bb && ends_before(bb_idx[], idx))
        print_explicit_line(io, p, idx, _stmt(code, idx), _type(code, idx), bb_idx[],
                            outside ? "outside of any block" : nothing, debuginfo, idx, get(flags, idx, nothing))
        flush_new_nodes(idx, true)
    end
    flush_new_nodes(typemax(Int), true)
    last_bb == typemax(Int) && enter_block(typemax(Int))
    nothing
end

function print_explicit_variable(io::IO, name::String, @nospecialize(type); is_local::Bool=false, warntype::Bool=false)
    print(io, name)
    if type !== nothing
        print(io, " :: ")
        print_explicit_type(io, type)
        note = is_local && type === Union{} ? "never assigned" :
               warntype ? explicit_warntype_note(type) : nothing
        note === nothing || print(io, " ; ", note)
    end
    println(io)
end

function print_explicit_sptypes(io::IO, sptypes::Vector{VarState}, @nospecialize(sig=nothing))
    for i = 1:length(sptypes)
        name = "static_parameter $i"
        if sig isa UnionAll
            name = string(name, " ", repr(string(sig.var.name)))
            sig = sig.body
        end
        print_explicit_variable(io, name, sptypes[i].typ)
    end
end

# The output must not depend on where it is shown
function explicit_iocontext(io::IO)
    # N.B.: `:compact => false` is not the default, it also disables the use of type aliases
    get(io, :compact, false)::Bool && (io = IOContext(io, :compact=>false))
    # Constants can be arbitrarily large, so shorten them unless told otherwise
    return IOContext(io, :limit=>get(io, :limit, true), :displaysize=>(24, 80), :color=>false, :SOURCE_SLOTNAMES=>false, :ssa_warn_levels=>nothing, :typeinfo=>Any)
end

function explicit_debuginfo(io::IO, code::Union{IRCode,CodeInfo}, mode::Union{Nothing,Symbol}=nothing)
    mode === nothing && (mode = get(io, :debuginfo, :source)::Symbol)
    return expand_debuginfo_mode(mode) === :none ? nothing : code.debuginfo
end

function print_explicit_ir_header(io::IO, ir::IRCode)
    for i = 1:length(ir.argtypes)
        print_explicit_variable(io, "_$i arg", isassigned(ir.argtypes, i) ? ir.argtypes[i] : UNDEF)
    end
    print_explicit_sptypes(io, ir.sptypes)
end

function show_ir_explicit(io::IO, ir::IRCode)
    debuginfo = explicit_debuginfo(io, ir)
    io = explicit_iocontext(io)
    println(io, "IRCode(")
    print_explicit_ir_header(io, ir)
    nodes = add_explicit_new_nodes!(ExplicitNewNode[], ir.new_nodes, ordered_new_nodes(ir.new_nodes), length(ir.stmts))
    p = ExplicitIRPrinter(ir, :main, explicit_cfg(ir.cfg.blocks), ir, nodes, debuginfo)
    inds = 1:length(ir.stmts)
    record_explicit_uses!((p,), p, inds)
    print_explicit_stmts(io, p, inds, 1, typemax(Int))
    print_explicit_files(io, p)
    print(io, ")")
end

# `compute_basic_blocks` requires that all statements are defined and all targets exist. Keep
# the structure of the control flow, but without the edges to targets that do not.
function explicit_basic_blocks(code::Vector{Any})
    n = length(code)
    exists(dest::Int) = 1 <= dest <= n
    valid = Vector{Any}(undef, n)
    for i = 1:n
        stmt = isassigned(code, i) ? code[i] : nothing
        if isa(stmt, GotoNode) && !exists(stmt.label)
            stmt = ReturnNode()
        elseif isa(stmt, GotoIfNot) && !exists(stmt.dest)
            stmt = i < n ? GotoIfNot(stmt.cond, i + 1) : ReturnNode()
        elseif isa(stmt, EnterNode) && stmt.catch_dest != 0 && !exists(stmt.catch_dest)
            stmt = EnterNode(0)
        end
        valid[i] = stmt
    end
    # any `nothing` at the end is not part of a block otherwise, even if it is a target
    n > 0 && valid[n] === nothing && (valid[n] = ReturnNode())
    return compute_basic_blocks(valid)
end

function show_ir_explicit(io::IO, ci::CodeInfo;
                          debuginfo::Union{Nothing,Symbol}=nothing,
                          rettype=ci.rettype,
                          label_dynamic_calls::Bool=ci.ssavaluetypes isa Vector{Any},
                          warntype::Bool=false)
    di = explicit_debuginfo(io, ci, debuginfo)
    io = explicit_iocontext(io)
    parent = ci.parent
    sptypes = parent isa MethodInstance ? sptypes_from_meth_instance(parent) : EMPTY_SPTYPES
    println(io, "CodeInfo(")
    if parent isa MethodInstance
        print(io, "parent: ")
        print_explicit_type(io, parent)
        println(io)
    end
    slotnames, slottypes = ci.slotnames, ci.slottypes
    for i = 1:length(slotnames)
        name = isassigned(slotnames, i) ? repr(string(slotnames[i])) : "undef"
        is_local = i > ci.nargs
        print_explicit_variable(io, string("_", i, is_local ? " local " : " arg ", name),
                                slottypes isa Vector{Any} && isassigned(slottypes, i) ? slottypes[i] : nothing;
                                is_local, warntype)
    end
    def = parent isa MethodInstance ? parent.def : nothing
    print_explicit_sptypes(io, sptypes, def isa Method ? def.sig : nothing)
    if ci.ssavaluetypes isa Vector{Any}
        print_explicit_variable(io, "return", rettype; warntype)
    end
    p = ExplicitIRPrinter(ci, :main, explicit_basic_blocks(ci.code), sptypes, length(slotnames), ExplicitNewNode[], di;
                          label_dynamic_calls, warntype)
    inds = 1:length(ci.code)
    record_explicit_uses!((p,), p, inds)
    print_explicit_stmts(io, p, inds, 1, typemax(Int))
    print_explicit_files(io, p)
    print(io, ")")
end

# If CFG transforms are enabled, the edges between the blocks of `compact.ir` are renumbered in
# place as soon as compaction starts, but its statements are not. Undo that.
function uncompacted_cfg(compact::IncrementalCompact)
    cfg = explicit_cfg(compact.ir.cfg.blocks)
    (; cfg_transforms_enabled, bb_rename_succ, result_bbs) = compact.cfg_transform
    cfg_transforms_enabled || return cfg
    old_bb = Dict{Int,Int}(0 => 0)
    for (old, new) in enumerate(bb_rename_succ)
        new > 0 && (old_bb[new] = old)
    end
    blocks = map(enumerate(cfg.blocks)) do (i, bb)
        new = get(bb_rename_succ, i, 0)
        # blocks that are not reachable are not renumbered
        isassigned(result_bbs, new) && result_bbs[new].succs === bb.succs || return bb
        return BasicBlock(bb.stmts, Int[get(old_bb, pred, pred) for pred in bb.preds],
                          Int[get(old_bb, succ, succ) for succ in bb.succs])
    end
    return CFG(blocks, Int[])
end

function show_ir_explicit(io::IO, compact::IncrementalCompact)
    ir = compact.ir
    debuginfo = explicit_debuginfo(io, ir)
    io = explicit_iocontext(io)
    println(io, "IncrementalCompact(")
    print_explicit_ir_header(io, ir)

    nodes = add_explicit_new_nodes!(ExplicitNewNode[], compact.new_new_nodes, ordered_new_nodes(compact.new_new_nodes),
                                    length(compact.result))
    compacted = ExplicitIRPrinter(compact, :compacted, explicit_cfg(compact.cfg_transform.result_bbs), ir, nodes, debuginfo)
    compacted_inds = 1:min(compact.result_idx-1, length(compact.result))

    # Like in `show_ir`, use the order of the compaction, but also show any node that is missing there
    remaining = setdiff(union(compact.perm, 1:length(ir.new_nodes)), compacted_new_nodes(compact))
    nodes = add_explicit_new_nodes!(ExplicitNewNode[], ir.new_nodes, remaining, length(ir.stmts))
    add_explicit_new_nodes!(nodes, compact.pending_nodes, sort(compact.pending_perm),
                            length(ir.stmts) + length(ir.new_nodes), true)
    uncompacted = ExplicitIRPrinter(compact, :uncompacted, uncompacted_cfg(compact), ir, nodes, debuginfo;
                                    compacted.files, compacted.types)
    uncompacted_inds = compact.idx:length(ir.stmts)

    sections = (compacted, uncompacted)
    record_explicit_uses!(sections, compacted, compacted_inds)
    record_explicit_uses!(sections, uncompacted, uncompacted_inds)

    println(io, "compacted:")
    # the end of the active block is not known yet
    print_explicit_stmts(io, compacted, compacted_inds, 1, compact.active_result_bb)
    println(io, "uncompacted:")
    print_explicit_stmts(io, uncompacted, uncompacted_inds, compact.active_bb, typemax(Int))
    print_explicit_files(io, uncompacted)
    print(io, ")")
end

function effectbits_letter(effects::Effects, name::Symbol, suffix::Union{Char, String})
    ft = fieldtype(Effects, name)
    if ft === UInt8
        prefix = getfield(effects, name) === ALWAYS_TRUE ? '+' :
                 getfield(effects, name) === ALWAYS_FALSE ? '!' : '?'
    elseif ft === Bool
        prefix = getfield(effects, name) ? '+' : '!'
    else
        error("unsupported effectbits type given")
    end
    return string(prefix, suffix)
end

function effectbits_color(effects::Effects, name::Symbol)
    ft = fieldtype(Effects, name)
    if ft === UInt8
        color = getfield(effects, name) === ALWAYS_TRUE ? :green :
                getfield(effects, name) === ALWAYS_FALSE ? :red : :yellow
    elseif ft === Bool
        color = getfield(effects, name) ? :green : :red
    else
        error("unsupported effectbits type given")
    end
    return color
end

function Base.show(io::IO, e::Effects)
    print(io, "(")
    printstyled(io, effectbits_letter(e, :consistent,  'c'); color=effectbits_color(e, :consistent))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :effect_free, 'e'); color=effectbits_color(e, :effect_free))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :reset_safe, "re"); color=effectbits_color(e, :reset_safe))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :nothrow,     'n'); color=effectbits_color(e, :nothrow))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :terminates,  't'); color=effectbits_color(e, :terminates))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :notaskstate, 's'); color=effectbits_color(e, :notaskstate))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :inaccessiblememonly, 'm'); color=effectbits_color(e, :inaccessiblememonly))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :noub, 'u'); color=effectbits_color(e, :noub))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :nonoverlayed, 'o'); color=effectbits_color(e, :nonoverlayed))
    print(io, ',')
    printstyled(io, effectbits_letter(e, :nortcall, 'r'); color=effectbits_color(e, :nortcall))
    print(io, ')')
end

function Base.show(io::IO, inferred::InferenceResult)
    mi = inferred.linfo
    tt = mi.specTypes.parameters[2:end]
    tts = join(["::$(t)" for t in tt], ", ")
    rettype = inferred.result
    if isa(rettype, InferenceState)
        rettype = rettype.bestguess
    end
    if isa(mi.def, Method)
        print(io, mi.def.name, "(", tts, " => ", rettype, ")")
    else
        print(io, "Toplevel MethodInstance thunk from ", mi.def, " => ", rettype)
    end
end

Base.show(io::IO, sv::InferenceState) =
    (print(io, "InferenceState for "); show(io, sv.linfo))

Base.show(io::IO, ::NativeInterpreter) =
    print(io, "Compiler.NativeInterpreter(...)")

Base.show(io::IO, cache::CachedMethodTable) =
    print(io, typeof(cache), "(", length(cache.cache), " entries)")

function Base.show(io::IO, limited::LimitedAccuracy)
    print(io, "LimitedAccuracy(")
    show(io, limited.typ)
    print(io, ", #= ", length(limited.causes), " cause(s) =#)")
end

# These sometimes show up as Const-values in InferenceFrameInfo signatures
function Base.show(io::IO, mi_info::Timings.InferenceFrameInfo)
    mi = mi_info.mi
    def = mi.def
    if isa(def, Method)
        if isdefined(def, :generator) && mi === def.generator
            print(io, "InferenceFrameInfo generator for ")
            show(io, def)
        else
            print(io, "InferenceFrameInfo for ")
            argnames = [isa(a, Core.Const) ? (isa(a.val, Type) ? "" : a.val) : "" for a in mi_info.slottypes[1:mi_info.nargs]]
            show_tuple_as_call(io, def.name, mi.specTypes; argnames, qualified=true)
        end
    else
        di = mi.cache.debuginfo
        file, line = debuginfo_firstline(di)
        file = string(file)
        line = isempty(file) || line < 0 ? "<unknown>" : "$file:$line"
        print(io, "Toplevel InferenceFrameInfo thunk from ", def, " starting at ", line)
    end
end

function Base.show(io::IO, tinf::Timings.Timing)
    print(io, "Compiler.Timings.Timing(", tinf.mi_info, ") with ", length(tinf.children), " children")
end

@specialize

const default_debuginfo = Ref{Symbol}(:none)
debuginfo(sym) = sym === :default ? default_debuginfo[] : sym

const __debuginfo = Dict{Symbol, Any}(
    # :full => src -> statementidx_lineinfo_printer(src), # and add variable slot information
    :source => src -> statementidx_lineinfo_printer(src),
    :source_inline => src -> inline_linfo_printer(src),
    # :oneliner => src -> statementidx_lineinfo_printer(PartialLineInfoPrinter, src),
    :none => _src -> lineinfo_disabled,
    )

const debuginfo_modes = [:none, :source, :source_inline]
@assert Set(debuginfo_modes) == Set(keys(__debuginfo))

function validate_debuginfo_mode(mode::Symbol)
    in(mode, debuginfo_modes) && return true
    throw(ArgumentError("`debuginfo` must be one of the following: $(join([repr(mode) for mode in debuginfo_modes], ", "))"))
end

const default_debuginfo_mode = Ref{Symbol}(:none)
function expand_debuginfo_mode(mode::Symbol, default = default_debuginfo_mode[])
    if mode === :default
        mode = default
    end
    validate_debuginfo_mode(mode)
    return mode
end

function get_debuginfo_printer(mode::Symbol)
    mode = expand_debuginfo_mode(mode)
    return __debuginfo[mode]
end

get_debuginfo_printer(src, mode::Symbol) = get_debuginfo_printer(mode)(src)

# True if one can be pretty certain that the compiler handles this union well,
# i.e. must be small with concrete types.
function is_expected_union(u::Union)
    Base.unionlen(u) < 4 || return false
    for x in Base.uniontypes(u)
        if !Base.isdispatchelem(x) || x == Core.Box
            return false
        end
    end
    return true
end

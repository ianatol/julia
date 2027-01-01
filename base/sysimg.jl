# This file is a part of Julia. License is MIT: https://julialang.org/license

Base.include("Base.jl") # finish populating Base (currently just has the Compiler)

# Set up Main module by importing from Base
using .Base
using .Base.MainInclude # ans, err, and sometimes Out

ccall(:jl_init_restored_module, Cvoid, (Any,), Base)

# These definitions calls Base._include rather than Base.include to get
# one-frame stacktraces for the common case of using include(fname) in Main.

"""
    include([mapexpr::Function,] path::AbstractString)

Evaluate the contents of the input source file in the global scope of the containing module.
Every `Module` (except those defined with `baremodule`) has a private 1-argument definition
of `include`, which evaluates the file in that module, for use inside that module.
Returns the result of the last evaluated expression of the input file. During including,
a task-local include path is set to the directory containing the file. Nested calls to
`include` will search relative to that path. This function is typically used to load source
interactively, or to combine files in packages that are broken into multiple source files.
The argument `path` is normalized using [`normpath`](@ref) which will resolve
relative path tokens such as `..` and convert `/` to the appropriate path separator.

The optional first argument `mapexpr` can be used to transform the included code before
it is evaluated: for each parsed expression `expr` in `path`, the `include` function
actually evaluates `mapexpr(expr)`.  If it is omitted, `mapexpr` defaults to [`identity`](@ref).

Use [`Base.include`](@ref) to evaluate a file into another module.

!!! note
    Julia's syntax lowering recognizes an explicit call to a literal `include`
    at top-level and inserts an implicit `@Core.latestworld` to make any include'd
    definitions visible to subsequent code. Note however that this recognition
    is *syntactic*. I.e. assigning `const myinclude = include` may require
    an explicit `@Core.latestworld` call after `myinclude`.

!!! note
    `include` always evaluates the file in global scope, even when called inside a function:
    the included code cannot see or assign the function's local variables, and its new
    definitions are not visible to the rest of the calling function except via
    [`invokelatest`](@ref) (see [the world age mechanism](@ref man-world-age)). Thus,
    `include` should normally only be called at top level.

!!! compat "Julia 1.5"
    Julia 1.5 is required for passing the `mapexpr` argument.
"""
Base.IncludeInto

"""
    eval(expr)

Evaluate an expression in the global scope of the containing module.
Every `Module` (except those defined with `baremodule`) has a private 1-argument definition
of `eval`, which evaluates expressions in that module, for use inside that module.
"""
Core.EvalInto

const include = Base.IncludeInto(Main)
const eval = Core.EvalInto(Main)

# Ensure this file is also tracked
pushfirst!(Base._included_files, (Main, abspath(@__FILE__)))

if Base.is_primary_base_module
isfile("userimg.jl") && error("""
    `base/userimg.jl` is no longer supported. To build a system image that includes \
    additional code, use PackageCompiler.jl, or run a script on top of an existing \
    system image with `julia --sysimage <image> --output-o <file> <script>`.""")

Base.__init_build()

# The second half of the borrow checker, which needs all of Base. It remembers which methods there are now
Base.include(Base.Compiler, string(Base.DATAROOT, "julia/Compiler/src/ssair/borrowck/BorrowCore.jl"))

# What is defined up to here is Julia itself, for the borrow checker. This number is stored in the system image, and does not change in
# an image that is made on top of it.
Base.Compiler.BCK_OWN_WORLD[] = Base.get_world_counter()

# load some stdlib packages but don't put their names in Main
let
    # Stdlibs sorted in dependency, then alphabetical, order by contrib/print_sorted_stdlibs.jl
    # Run with the `--exclude-jlls` option to filter out all JLL packages
    if isdefined(Base.BuildSettings, :INCLUDE_STDLIBS)
        # e.g. INCLUDE_STDLIBS = "FileWatching,Libdl,Artifacts,SHA,Sockets,LinearAlgebra,Random"
        include_stdlibs = Base.BuildSettings.INCLUDE_STDLIBS
        stdlibs = isempty(include_stdlibs) ? Symbol[] : Symbol.(split(include_stdlibs, ","))
    else
        # TODO: this is included for compatibility with PackageCompiler, which looks for it.
        # This should eventually be removed so we only use `BuildSettings`.
        stdlibs = [
            # No dependencies
            :FileWatching, # used by loading.jl -- implicit assumption that init runs
            :Libdl, # Transitive through LinAlg
            :Artifacts, # Transitive through LinAlg
            :SHA, # transitive through Random
            :Sockets, # used by stream.jl

            # Transitive through LinearAlgebra
            # OpenBLAS_jll
            # libblastrampoline_jll

            # 1-depth packages
            :LinearAlgebra, # Commits type-piracy and GEMM
            :Random, # Can't be removed due to rand being exported by Base
        ]
    end
    # PackageCompiler can filter out stdlibs so it can be empty
    maxlen = maximum(textwidth.(string.(stdlibs)); init=0)

    # use a temp module to avoid leaving the type of this closure in Main
    push!(empty!(LOAD_PATH), "@stdlib")
    m = Module()
    GC.@preserve m begin
        print_time = @eval m (mod, t) -> (print(rpad(string(mod) * "  ", $maxlen + 3, "─"));
                                          Base.time_print(stdout, t * 10^9); println())
        print_time(Base, (Base.end_base_include - Base.start_base_include) * 10^(-9))

        Base._track_dependencies[] = true
        tot_time_stdlib = @elapsed for stdlib in stdlibs
            tt = @elapsed Base.require(Base, stdlib)
            print_time(stdlib, tt)
        end
        for dep in Base._require_dependencies
            mod, path, fsize, mtime = dep[1], dep[2], dep[3], dep[5]
            (fsize == 0 || mtime == 0.0) && continue
            push!(Base._included_files, (mod, path))
        end
        empty!(Base._require_dependencies)
        Base._track_dependencies[] = false

        print_time("Stdlibs total", tot_time_stdlib)
    end

    ccall(:jl_clear_implicit_imports, Cvoid, (Any,), Main)

    tot_time_base = (Base.end_base_include - Base.start_base_include) * 10.0^(-9)
    tot_time = tot_time_base + tot_time_stdlib

    println("Sysimage built. Summary:")
    print("Base ──────── "); Base.time_print(stdout, tot_time_base    * 10^9); print(" "); show(IOContext(stdout, :compact=>true), (tot_time_base    / tot_time) * 100); println("%")
    print("Stdlibs ───── "); Base.time_print(stdout, tot_time_stdlib  * 10^9); print(" "); show(IOContext(stdout, :compact=>true), (tot_time_stdlib  / tot_time) * 100); println("%")
    print("Total ─────── "); Base.time_print(stdout, tot_time         * 10^9); println();
end

# The methods of Base that somebody has read, for the borrow checker. This is done after the stdlibs, since they add methods to functions of Base.
# A record that does not fit any more is not used, so that more programs are refused. This is not a reason to stop the build, but should not stay so
@eval Base.Compiler.BorrowCore let file = joinpath($(@__DIR__), "borrowck_audit.jl"), why = Any[]
    set_row_table!(row_table(read_records(file), Base.get_world_counter(), why))
    for (id, text) in why
        Base.println(Base.stderr, "WARNING: borrow checker: the audit record ", id, " is not used: ", text, ". See contrib/borrowck/audit.jl")
    end
end

@eval Base BUILDROOT = ""
Base.Compiler.set_typeinf_world!()

# Compile the borrow checker. This does not depend on JULIA_PRECOMPILE, like that of the rest of the compiler.
let m = Module(:BorrowckWorkload), file = joinpath(@__DIR__, "borrowck_precompile.jl")
    # not with `include`, which would add the file to the sources of Base
    Base.include_string(m, read(file, String), file)
    entries = Base.invokelatest(getglobal, m, :WORKLOAD)
    Base.Compiler.precompile_borrowck!(entries)
    # the second half, and the text of the errors
    for (f, types) in entries
        report = Base.check_program(f, types)
        any(d -> d.kind === :internal, report.diagnostics) && error("the borrow checker has failed for its workload: ", sprint(show, MIME("text/plain"), report))
        sprint(show, MIME("text/plain"), report)
        sprint(show, MIME("text/plain"), report; context = :color => true)
    end
    # Its methods are of no use to anyone. Look for them in the method table, since some belong to functions without a name.
    workload = Method[]
    Base.visit(method -> (method.module === m && push!(workload, method); nothing), Core.methodtable)
    isempty(workload) && error("the methods of the borrow checker's workload were not found")
    foreach(Base.delete_method, workload)
end
let m = Module(:BorrowckAnswers), file = joinpath(@__DIR__, "borrowck_answers.jl")
    Base.include_string(m, read(file, String), file)
    Base.Compiler.keep_borrowck_answers!(Base.invokelatest(getglobal, m, :SIGNATURES))
end
end

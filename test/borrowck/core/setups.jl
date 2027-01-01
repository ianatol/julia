# T11: the same questions in other setups. A stale answer or another answer is a finding.

struct Setup
    name::String
    source::String      # the program
    call::String
    more::String        # evaluated in the module between the two checks
    first::Symbol       # the right answer before: :yes, or :no, or :any
    second::Symbol      # and after
end

const SETUPS = [
    Setup("method_later", "struct U; x::Int; end\n@borrowck f(n::Int) = (v = [U(1), U(n)]; v[1].x)", "f, (Int,)",
          "const S = Ref(0); @noinline Base.getindex(v::Vector{U}, i::Int) = (S[] += 1; invoke(getindex, Tuple{Vector,Int}, v, i))", :any, :no),
    Setup("callee_later", "@borrowck @noinline g(x::Int) = x + 1\n@borrowck f(n::Int) = g(n)", "f, (Int,)", "g(x::Int) = (push!(Int[], x); x)", :any, :no),
    Setup("constant_later", "@borrowck @noinline g(x::Int) = x + 1\nconst G = g\n@borrowck f(n::Int) = G(n)", "f, (Int,)", "h(x::Int) = (push!(Int[], x); x)\nconst G = h", :any, :no),
    Setup("callee_better", "const S = Ref(0)\ng(x::Int) = (S[] += x; x)\n@borrowck f(n::Int) = g(n)", "f, (Int,)", "@borrowck @noinline g(x::Int) = x", :no, :any),
    Setup("signature_later", "@own v=:mut @noinline g(v::Vector{Int}) = (v[1] = 2; nothing)\n@own v=:mut f(v::Vector{Int}) = (g(v); v[1])", "f, (Vector{Int},)",
          "@own v=:move @noinline g(v::Vector{Int}) = (drop!(v); nothing)", :any, :no),
    # The answer is about the code that Julia itself runs. Methods of another table do not count there, and code that was compiled with them cannot be called
    Setup("overlay_later", "Base.Experimental.@MethodTable MT\n@borrowck @noinline g(x::Int) = x + 1\n@borrowck f(n::Int) = g(n)", "f, (Int,)",
          "Base.Experimental.@overlay MT g(x::Int) = unsafe_load(Ptr{Int}(x))", :yes, :yes),
    Setup("overlay_only", "Base.Experimental.@MethodTable MT\nfunction g end\nBase.Experimental.@overlay MT @borrowck g(x::Int) = x\n@borrowck f(n::Int) = g(n)", "f, (Int,)", "", :no, :no),
    Setup("invoke_code", "@borrowck @noinline g(x::Int) = x + 1\ng(1)\n@eval @borrowck f(n::Int) = invoke(g, \$(Base.method_instance(g, (Int,)).cache), n)", "f, (Int,)", "", :no, :no),
    Setup("other_function", "@borrowck f(v::Vector{Int}) = v[1]", "f, (Vector{Int},)", "h(x) = x", :any, :same)]

"""
    test_setups(; image="") -> findings

Each setup is checked before and after a change in this process. The history is checked again in processes with other flags: with `--check-bounds=no` or `-O0`
nothing may be accepted that is refused here. The same with the other front end of Julia. If `image` is not empty, it is the same with the system image of a user
at this path. It is made if there is none, which needs 4 minutes, 5 GB of memory and 500 MB of disk.
"""
function test_setups(; flags=[`--check-bounds=no`, `--compile=min`, `-O0`, `--inline=no`], cases::Vector{Case}=HISTORY, image::String="")
    r = Tuple{String,String,String}[]
    for s in SETUPS
        mod, f, types = load_program(s.source, s.call, s.name)
        a = answer(f, types)
        # what is accepted here also runs, so that there is compiled code that could be used again
        a.yes && try invokelatest(f, (sample(Xoshiro(1), T; small=true) for T in types)...) catch end
        Base.include_string(mod, s.more, "more")
        b = invokelatest(answer, f, types)
        wrong(want, x) = want === :yes && !x.yes || want === :no && x.yes || want === :same && x.yes != a.yes
        wrong(s.first, a) && push!(r, (s.name, "before", string("the answer is ", a.yes, " ", first(a.text, 200))))
        wrong(s.second, b) && push!(r, (s.name, "after", string("the answer is ", b.yes, " ", first(b.text, 200))))
        isempty(a.died) && isempty(b.died) || push!(r, (s.name, "died", string(a.died, b.died)))
    end
    ids = Any[(c.source, c.call, c.id) for c in cases if c.source != ""]
    here = run_jobs(:verdict, ids; timeout=30)
    # Julia lowers with JuliaLowering, if this is not set
    others = Any[string(fl) => (flags=fl,) for fl in flags]
    push!(others, "JULIA_USE_FLISP_LOWERING" => (env=("JULIA_USE_FLISP_LOWERING" => "true",),))
    # in this image, the method of record 14 is another one
    image == "" || push!(others, "a system image" => (flags=`--sysimage $(make_image(image))`, env=("BORROWCK_STALE" => "14",)))
    for (name, how) in others
        other = run_jobs(:verdict, ids; timeout=30, how...)
        println("  setups: ", name, ": ", count(x -> get(x, :yes, false), other), " of ", length(ids), " accepted, ", count(x -> get(x, :yes, false), here), " without it")
        for (c, x, y) in zip(ids, here, other)
            # to refuse more is always right
            get(y, :yes, false) && !get(x, :yes, false) && push!(r, (c[3], name, string(get(x, :yes, "?"), " without it, ", get(y, :yes, "?"), " with it")))
            haskey(y, :died) && y[:died] != "" && !(haskey(x, :died) && x[:died] != "") && push!(r, (c[3], name, y[:died]))
        end
    end
    if image != ""
        got = only(run_jobs(:image, Any[()]; timeout=120, others[end].second...))
        got == merge(got, IMAGE_ANSWERS) || push!(r, ("image", "answers", string(got)))
    end
    for x in test_package()
        push!(r, x)
    end
    return r
end

JOBS[:verdict] = function (item)
    _, f, types = load_program(item...)
    a = in_fixed_world(answer, f, types)
    return Dict{Symbol,Any}(:yes => a.yes, :died => a.died)
end

# A package that is precompiled. It has a method of its own for `getindex` that keeps its argument, and a function that calls it
const PACKAGE = raw"""
module BorrowPackage
using Base: @borrowck, @own
struct U; x::Int; end
const KEPT = Ref{Any}(nothing)
@noinline Base.getindex(v::Vector{U}, i::Int) = (KEPT[] = v; invoke(getindex, Tuple{Vector,Int}, v, i))
@borrowck bad(n::Int) = (v = [U(1), U(n)]; x = v[1].x; drop!(v); x)
@borrowck good(n::Int) = n + 1
plain(n::Int) = n + 1
precompile(plain, (Int,))
end
"""
function test_package()
    depot = mktempdir()
    dir = mkpath(joinpath(depot, "packages", "BorrowPackage", "src"))
    write(joinpath(dir, "BorrowPackage.jl"), PACKAGE)
    write(joinpath(depot, "packages", "BorrowPackage", "Project.toml"), "name = \"BorrowPackage\"\nuuid = \"6d6ab2a1-3b7d-4a77-9d5c-0a5f7ad5a001\"\n")
    r = only(run_jobs(:package, Any[(depot,)]; timeout=120))
    rm(depot; recursive=true, force=true)
    haskey(r, :yes) || return [("package", "job", string(r))]
    isempty(r[:cache]) && return [("package", "job", "it was not precompiled")]
    return r[:yes] ? [("package", "method of the package", "a program that calls a method without a signature is accepted")] : []
end
JOBS[:package] = function (item)
    depot, = item
    pushfirst!(DEPOT_PATH, depot)
    push!(LOAD_PATH, joinpath(depot, "packages", "BorrowPackage"))
    mod = Base.require(Main, :BorrowPackage)
    f = invokelatest(getglobal, mod, :bad)
    a = invokelatest(answer, f, (Int,))
    precompiled = Base.pkgorigins[Base.PkgId(mod)].cachepath
    return Dict{Symbol,Any}(:yes => a.yes, :text => a.text, :cache => something(precompiled, ""), :good => invokelatest(answer, invokelatest(getglobal, mod, :good), (Int,)).yes)
end

# What a user may have in a system image: a package, with a method for a function that is audited, and a method of Julia that was replaced
const IMAGE = replace(PACKAGE, "BorrowPackage" => "BorrowImage") * raw"""
module BorrowImage2
using Base: @borrowck
struct U; x::Int; end
@borrowck index(v::Vector{U}) = v[1].x
@borrowck captured(n::Int) = (T = Float64; h = x -> T === Float64 ? x : 0; h(n))
end
precompile(BorrowImage2.index, (Vector{BorrowImage2.U},)); precompile(BorrowImage2.captured, (Int,))
@eval Core _typeof_captured_variable(@nospecialize t) = (t isa Type && has_free_typevars(t) ? typeof(t) : Typeof(t))
"""
const IMAGE_ANSWERS = Dict{Symbol,Any}(:bad => false, :good => true, :index => true, :captured => false)

function make_image(path::String)
    isfile(path) && return path
    exe, image = first(Base.julia_cmd().exec), unsafe_string(Base.JLOptions().image_file)
    write("$path.jl", IMAGE)
    run(addenv(`$exe --startup-file=no -O1 --sysimage $image --output-o $path.a $path.jl`, "JULIA_NUM_THREADS" => "1"))
    libs = dirname(Base.Libc.Libdl.dlpath("libjulia"))
    run(`gcc -shared -o $path -Wl,--whole-archive $path.a -Wl,--no-whole-archive -L$libs -L$(joinpath(libs, "julia")) -ljulia -ljulia-internal`)
    rm("$path.a")
    return path
end
JOBS[:image] = function (_)
    one, two = invokelatest(getglobal, Main, :BorrowImage), invokelatest(getglobal, Main, :BorrowImage2)
    ask(mod, name, types...) = invokelatest(answer, invokelatest(getglobal, mod, name), types).yes
    return Dict{Symbol,Any}(:bad => ask(one, :bad, Int), :good => ask(one, :good, Int), :index => ask(two, :index, Vector{invokelatest(getglobal, two, :U)}), :captured => ask(two, :captured, Int))
end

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
    Setup("other_function", "@borrowck f(v::Vector{Int}) = v[1]", "f, (Vector{Int},)", "h(x) = x", :any, :same)]

"""
    test_setups() -> findings

Each setup is checked before and after a change in this process. The history is checked again in processes with other flags: with `--check-bounds=no` or `-O0`
nothing may be accepted that is refused here.
"""
function test_setups(; flags=[`--check-bounds=no`, `-O0`, `--inline=no`], cases::Vector{Case}=HISTORY)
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
    for fl in flags
        other = run_jobs(:verdict, ids; timeout=30, flags=fl)
        for (c, x, y) in zip(ids, here, other)
            # to refuse more is always right
            get(y, :yes, false) && !get(x, :yes, false) && push!(r, (c[3], string(fl), string(get(x, :yes, "?"), " without the flag, ", get(y, :yes, "?"), " with it")))
        end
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

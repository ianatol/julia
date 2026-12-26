# T4: a verdict that is out of date. When something changes that a verdict rests on, a new check has to see it, and code that was compiled because of the
# verdict has to be thrown away, with the code of its callers.
#
#     julia test/borrowck/core/stale.jl
#
# The core is not a part of the compiler yet, so nothing is compiled because of a verdict. edges.jl makes what the compiler will have to make.

using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    include("corpus/rows1.jl")
    include("corpus/corpus.jl")
    load_core()
end
@isdefined(Stale) || include("edges.jl")

# (what, entry point, program, a change that has nothing to do with it, the change, the answer after it)
const CHANGES = [
    ("a method of the user", "f, (Int,)", "@borrowck @noinline g(x::Int) = x + 1\n@borrowck f(n::Int) = g(n)", "h(x::Int) = 1", "g(x::Int) = unsafe_load(Ptr{Int}(x))", :refused),
    ("a method two calls below", "f, (Int,)", "@borrowck k(x::Int) = x\n@borrowck g(x::Int) = k(x)\n@borrowck f(n::Int) = g(n)", "k(x::Char) = 1", "k(x::Int) = unsafe_load(Ptr{Int}(x))", :refused),
    ("a signature", "f, (Vector{Int},)", "@own v=:mut g(v::Vector{Int}) = (v[1] = 2; nothing)\n@own v=:mut f(v::Vector{Int}) = (g(v); v[1])", "h(v) = 1",
     "@own v=:move g(v::Vector{Int}) = (drop!(v); nothing)", :violations),
    ("the entry point", "f, (Int,)", "@borrowck f(n::Int) = n", "h(x::Int) = 1", "@borrowck f(n::Int) = unsafe_load(Ptr{Int}(n))", :refused),
    ("a more specific method", "f, (Int,)", "@borrowck g(x) = 1\n@borrowck f(n::Int) = g(n)", "g(x::Char) = 1", "g(x::Int) = unsafe_load(Ptr{Int}(x))", :refused),
    ("a more specific method for a union", "f, (Vector{Union{Nothing,Int}},)", "@borrowck g(x) = 1\n@borrowck f(v::Vector{Union{Nothing,Int}}) = g(v[1])", "g(x::Char) = 1",
     "g(x::Nothing) = unsafe_load(Ptr{Int}(8))", :refused),
    ("a method that is deleted", "f, (Int,)", "@borrowck g(x) = unsafe_load(Ptr{Int}(8))\n@borrowck g(x::Int) = 1\n@borrowck f(n::Int) = g(n)", "h(x::Int) = 1", "Base.delete_method(which(g, (Int,)))", :refused),
    ("a constant function", "f, (Int,)", "@borrowck g(x::Int) = x + 1\nconst G = g\n@borrowck f(n::Int) = G(n)", "const H = 1", "h(x::Int) = unsafe_load(Ptr{Int}(x))\nconst G = h", :refused),
    ("a constant that is only read below", "f, (Int,)", "const X = 1\n@borrowck g(x::Int) = x + X\n@borrowck f(n::Int) = g(n)", "const Y = 1", "const X = [1]", :refused),
    ("a constant of another module", "f, (Int,)", "module A; const X = 1; end\n@borrowck f(n::Int) = n + A.X", "module B; const X = 1; end", "Core.eval(A, :(const X = Main))", :refused),
    ("the name of a module", "f, (Int,)", "module A; const X = 1; end\n@borrowck f(n::Int) = n + A.X", "module B; const X = 1; end", "module A; X = 1; end", :refused),
    ("a type", "f, (Int,)", "struct S; x::Int; end\n@borrowck f(n::Int) = S(n).x", "struct R; x::Int; end", "struct S; x::Int; y::Int; S(n) = unsafe_load(Ptr{S}(n)); end", :refused),
    ("a method for the function of a row", "f, (Vector{S},)", "struct S; x::Int; end\n@borrowck f(v::Vector{S}) = v[1].x", "struct R; x::Int; end\nBase.getindex(v::Vector{R}, i::Int) = 1",
     "Base.getindex(v::Vector{S}, i::Int) = unsafe_load(Ptr{S}(8))", :refused),
    ("a method that audited code calls", "f, (Vector{S}, S)", "struct S; x::Int; end\n@own v=:mut f(v::Vector{S}, s::S) = (v[1] = s; nothing)", "struct R; x::Int; end\nBase.convert(::Type{R}, r::R) = r",
     "Base._setindex!(v::Vector{S}, s::S, i::Int) = unsafe_load(Ptr{Int}(8))", :refused),
    ("a method that a trusted method calls", "f, (Int,)", "@borrowck k(x::Int) = x\n@noinline h(x::Int) = k(x)\n@own trusted=\"test\" g(x::Int) = h(x)\n@borrowck f(n::Int) = g(n)", "k(x::Char) = 1",
     "Base.@assume_effects :effect_free k(x::Int) = x", :refused),
]

@testset "T4: out of date" begin
    @testset "$what" for (what, call, source, other, change, after) in CHANGES
        mi = load_case(Case("stale", :may, 1, call, Symbol[], "", source))
        mod = mi.def.module
        r = run_check(mi, core_table())
        @test r.status === :accepted
        own, caller = invokelatest(Stale.codes, mi, r.ledger)
        @test Stale.valid(own) && Stale.valid(caller)
        Base.include_string(mod, other, "other")
        @test Stale.valid(own) && Stale.valid(caller)
        @test invokelatest(run_check, mi, core_table()).status === :accepted
        Base.include_string(mod, change, "change")
        @test invokelatest(() -> run_check(what == "the entry point" ? invokelatest(entry_instance, mod, call) : mi, core_table()).status) === after
        # the code of the entry point itself stays, if that was replaced, but nobody gets it any more
        @test !Stale.valid(caller) && Stale.valid(own) == (what == "the entry point")
    end

    # The same for audited code: each thing that a record names. This is about methods and globals that are made for it
    define(code) = Base.include_string(Base, code, "bckstale.jl")
    fn(name) = invokelatest(getglobal, Base, name)
    one(name) = only(invokelatest(methods, fn(name)))
    parts = ["const _bcks_limit = 10", "_bcks_below(x::Int) = x + 1", "_bcks_none() = 1", "_bcks_a(x::Int) = (x === 5 && _bcks_none(x); _bcks_below(x) + _bcks_limit)"]
    foreach(define, parts)
    BC = BorrowCoreTest.CORE[]
    # a table as it is made in this world. The gate and the audit of each check have to compare it with what is there now
    function planted()
        ms = Method[one(n) for n in (:_bcks_a, :_bcks_below, :_bcks_none)]
        foreach(m -> m in BC.ACCOUNT_METHODS || push!(BC.ACCOUNT_METHODS, m), ms)
        plus = which(+, (Int, Int))
        row = BC.mkrow(1, ms[1], Tuple{typeof(fn(:_bcks_a)),Int}, BC.L_READ, (:value,), :static; below=Method[ms[2], plus])
        full = core_table()
        return BC.RowTable(BC.Row[row; filter(r -> r.id != 1, full.rows)], full.makers, full.needs)
    end
    @testset "$what" for (what, change, back) in [
            ("the method of a row", "_bcks_a(x::Int) = unsafe_load(Ptr{Int}(x))", parts[4]),
            ("a method below", "_bcks_below(x::Int) = unsafe_load(Ptr{Int}(x))", parts[2]),
            ("a constant", "const _bcks_limit = 11", parts[1]),
            ("a constant that is another type", "const _bcks_limit = 1.0", parts[1]),
            ("a method where there was none", "_bcks_none(x::Int) = unsafe_load(Ptr{Int}(x))", "Base.delete_method(which(_bcks_none, (Int,)))")]
        table = invokelatest(planted)
        mi = load_case(Case("stale_row", :may, 1, "f, (Int,)", Symbol[], "", "@borrowck f(n::Int) = Base._bcks_a(n)"))
        r = run_check(mi, table)
        @test r.status === :accepted
        own, caller = invokelatest(Stale.codes, mi, r.ledger)
        define("_bcks_other(x::Int) = 1; const _bcks_unused = 1")
        @test Stale.valid(own) && Stale.valid(caller) && run_check(mi, table).status === :accepted
        invokelatest(redirect_stderr, () -> define(change), devnull)
        r = run_check(mi, table)
        @test r.status === :refused
        @test !Stale.valid(caller) && !Stale.valid(own)
        define(back)
    end
end

# All parts of the core together:
#
#     julia test/borrowck/core/joined.jl [--measure] [--table=audit|rows1|PATH] [--errors=K/N]
#
# 1. How far each safe program of stage 1 gets: the gate, the solver, `verify` and the accounting audit. A measurement, not a condition: the programs that are
#    refused are listed here with their cause. What must hold is that no program is an internal error, and that the first and the second looks agree.
# 2. For each rule of the audit: an error in the gate or in the lowering, and a program that the first parts would let pass with it. The audit has to find it, with
#    this rule. Without the error the program is refused, or is a violation.
#
# The second part takes about 20 seconds for each error. `--errors=2/4` runs only it, for each fourth error, from the second one on, and `--errors=none` all but this part.
#
# With `--measure`, only the first part, with a table of all programs, and the sizes of the files.
using Test
include("core.jl")
using .BorrowCoreTest
include("corpus/rows1.jl")
include("corpus/corpus.jl")
include("corpus/history.jl")
include("corpus/progs.jl")
include("corpus/examples.jl")
load_core()

const STEPS = (:refused, :violations, :unsolved, :accounting, :accepted, :error)
function measure(io::IO, title::String, cases)
    count_ = Dict(s => 0 for s in STEPS)
    println(io, "\n", title)
    for c in cases
        r = run_check(load_case(c), core_table())
        count_[r.status] += 1
        r.status === :accepted && continue
        why = r.status === :refused ? unique(string(x[1] isa Method ? "$(x[1].name) at $(basename(string(x[1].file))):$(x[1].line): " : "", first(x[3].text, 150)) for x in r.refusals) :
            r.status === :violations ? [string(v[2].rule, ": ", v[2].text) for v in r.violations] : [first(string(r), 400)]
        println(io, "  ", rpad(c.id, 26), rpad(r.status, 12), "stage ", c.stage, "  ", first(why), length(why) > 1 ? " (and $(length(why) - 1) more)" : "")
    end
    println(io, "  ", length(cases), " programs: ", join(("$(count_[s]) $s" for s in STEPS if count_[s] > 0), ", "))
    return count_
end

small(c) = startswith(c.id, "s_")
const EXAMPLES = example_cases(joinpath(@__DIR__, ".."))
if "--measure" in ARGS
    safe(cs) = [c for c in cs if c.expect === :accepted]
    measure(stdout, "small programs of stage 1", [c for c in PROGS if small(c) && c.stage == 1])
    measure(stdout, "all small programs", filter(small, PROGS))
    measure(stdout, "all safe programs of progs.jl", safe(PROGS))
    measure(stdout, "example programs", safe(EXAMPLES))
    println("\nlines: ", join((string(f, " ", countlines(joinpath(BorrowCoreTest.COREDIR, f))) for f in ("tables.jl", "gate.jl", "kinds.jl", "lower.jl")), ", "), ", together ",
        sum(countlines(joinpath(BorrowCoreTest.COREDIR, f)) for f in ("tables.jl", "gate.jl", "kinds.jl", "lower.jl")))
    exit()
end

const PART = (i = findfirst(startswith("--errors="), ARGS); i === nothing ? (1, 1) : ARGS[i] == "--errors=none" ? (1, 0) : (parse.(Int, split(ARGS[i][10:end], '/'))...,))
if PART[2] <= 1
@testset "all parts together" begin
    for c in vcat(PROGS, EXAMPLES, HISTORY)
        c.expect === :elsewhere && continue
        r = run_check(load_case(c), core_table())
        @test (c.id, r.status) == (c.id, r.status in (:error, :unsolved, :accounting) ? :never : r.status)
        c.stage == 1 && c.expect === :accepted || continue
        if haskey(known_refusals(), c.id)
            @test (c.id, [BorrowCoreTest.phrases(r); BorrowCoreTest.rules(r)]) == (c.id, [known_refusals()[c.id][1]])
        else
            @test (c.id, r.status) == (c.id, :accepted)
        end
    end
end

# A type that contains itself has no parts, and the checker does not look for them forever
@testset "types that contain themselves" begin
    r = run_check(load_case(Case("recursive", :accepted, 1, "f, (Base.ImmutableDict{Any,Any},)", Symbol[], "", "@borrowck f(d::Base.ImmutableDict{Any,Any}) = isdefined(d, :parent) ? 1 : 2")), core_table())
    @test r.status === :accepted
end

# What `M.x` and `@isdefined(T)` mean, from the program to the answer
@testset "globals of modules, and type parameters" begin
    ask(source, call="f, (Int,)") = (r = run_check(load_case(Case("joined", :may, 1, call, Symbol[], "", source)), core_table()); (r.status, [BorrowCoreTest.phrases(r); BorrowCoreTest.rules(r)]))
    head = "module Data; const n, list, inner = 2, [1], (1, [2]); variable = 1; end\n"
    @test ask(head * "@borrowck f(i::Int) = i + Data.n") == (:accepted, [])
    @test ask(head * "@borrowck f(i::Int) = i + getglobal(Data, :n)") == (:accepted, [])
    # a constant that can change is not allowed, whatever way it is read
    for x in ("Data.list", "getglobal(Data, :list)", "list"), use in ("$x[1] + i", "(i > 1 ? $x : [i])[1]")
        @test ask(head * "using .Data: list\n@borrowck f(i::Int) = $use") == (:violations, [:shared_state])
    end
    @test ask(head * "@borrowck f(i::Int) = Data.inner[2][1] + i")[1] !== :accepted
    @test ask(head * "@borrowck f(i::Int) = Data.variable")[1] === :refused
    @test ask(head * "@own g(x) = x\n@borrowck f(i::Int) = (g(Data); i)")[1] === :refused
    @test ask("@borrowck g(::Type{T}) where T = @isdefined(T) ? 1 : 2\n@borrowck f(i::Int) = g(Int)") == (:accepted, [])
    # (the compiler can run the first `g` while it compiles, and then knows the result)
    @test ask("@borrowck g(x::Union{Nothing,T}) where T = @isdefined(T) ? 1 : 2\n@borrowck f(i::Int) = g(nothing)") == (:refused, [:native])
    @test ask("@borrowck g(x::Union{Nothing,T}) where T = (Core.donotdelete(); @isdefined(T) ? 1 : 2)\n@borrowck f(i::Int) = g(nothing)") == (:accepted, [])
end

end

# (rule, file, the text that is changed, the new text, call, program, a change of the table)
const NEW = "macro new(T, args...) esc(Expr(:new, T, args...)) end\n"
const ERRORS = [
    ("A1", "gate.jl", "match !== nothing && match.method === m || return refusal(idx, :no_method, str(\"the compiler does", "true || return refusal(idx, :no_method, str(\"the compiler does",
        "f, (Int,)", "struct S; n::Int; end\nBase.:(!==)(a::S, b::S) = false\n@borrowck f(n::Int) = (x = S(n) !== S(2); x isa Bool ? 1 : n)", identity),
    ("A2", "tables.jl", "(2, I_FLOAT, Symbol[:add_float,", "(2, I_FLOAT, Symbol[:add_float_fast, :add_float,",
        "f, (Float64,)", "const add = Core.Intrinsics.add_float_fast\n@borrowck f(x::Float64) = add(x, x)", identity),
    ("A3", "gate.jl", "        mi.specTypes <: row.types && return authorize_row", "        return authorize_row",
        "f, (Vector{Int},)", "@borrowck f(v::Vector{Int}) = v[1]", r -> r.id == 3 ? with_field(r, :types, Tuple{typeof(getindex),Vector{Char},Int}) : r),
    ("A4", "gate.jl", "    why = closed(K, row, mi)\n", "    why = nothing\n",
        "f, (Vector{Int},)", "@borrowck f(v::Vector{Int}) = v[1]", r -> r.id == 3 ? with_field(r, :below, Method[]) : r),
    ("A5", "lower.jl", "    what = x isa GlobalRef ?", "    return 0\n    what = x isa GlobalRef ?",
        "f, (Int,)", "const G = [1]\n@borrowck f(n::Int) = G === nothing ? 1 : n", identity),
    ("A5", "gate.jl", "= operand(K, ref, only_accessed(ir, idx))", "= operand(K, ref, true)",
        "f, (Int,)", "module Data; const n = 1; end\n@borrowck g(x) = 1\n@borrowck f(i::Int) = g(Data) + i", identity),
    ("A6", "gate.jl", "    if !is_julia_type(t) && !is_opaque(t) && !has_pointer(t)\n        makes_own(fn.key.mi, t) || is_closure_type(t, K.world) || return", "    if !is_opaque(t) && !has_pointer(t)\n        true || return",
        "f, (Vector{Int},)", NEW * "@borrowck f(v::Vector{Int}) = (n = length(v); s = 0; for i in @new(UnitRange{Int}, n, -n); s += v[i]; end; s)", identity),
    ("A6", "gate.jl", "makes_own(fn.key.mi, t) || is_closure_type(t, K.world) || return", "true || return",
        "f, (Int,)", NEW * "struct V; a::Int; @borrowck V(a::Int) = a == 1 ? new(a) : throw(1); end\n@borrowck f(n::Int) = @new(V, n).a", identity),
    ("A1", "gate.jl", "    found_by_dispatch(types[1]) || return nothing\n", "",
        "f, (Core.OpaqueClosure{Tuple{Int},Int}, Int)", "@borrowck (o::Core.OpaqueClosure{Tuple{Int},Int})(x::Int) = x\n@borrowck f(o::Core.OpaqueClosure{Tuple{Int},Int}, x::Int) = o(x)", identity),
    ("A12", "gate.jl", "            promised && return str(what,", "            false && return str(what,",
        "f, (Int,)", "struct D; v::Int; end\nBase.convert(::Type{D}, x::Int) = D(x)\n@own trusted=because g(x::Int) = (D[x]; nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A12", "gate.jl", "    exact === nothing && !contains(COMPILER_KNOWS, f) && !is_return_type(f) && return nothing\n", "    return nothing\n",
        "f, (Int,)", "struct D; v::Int; end\nCore.:(!==)(a::D, b::D) = false\n@own trusted=because g(x::Int) = (D(x) !== D(2); nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A12", "gate.jl", "all && contains(CALLING_BUILTINS, f) || return", "all || return",
        "f, (Int,)", "h(x::Int) = nothing\nconst OLD = which(h, (Int,))\n@own trusted=because g(x::Int) = (invoke(h, OLD, x); nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A12", "gate.jl", "        quiet_c_function(stmt.args[1]) || return", "        true || return",
        "f, (Int,)", "@own trusted=because g(x::Int) = (ccall(:jl_call0, Any, (Ptr{Cvoid},), C_NULL); nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A12", "gate.jl", "trusted && stmt isa EnterNode && stmt.catch_dest != 0 && return", "false && return",
        "f, (Int,)", "@own trusted=because g(x::Int) = (try; [1][x]; catch; end; nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A7", "gate.jl", "fieldname(t, i) === field && return true\n        end\n        return false", "fieldname(t, i) === field && return true\n        end\n        return true",
        "f, (Vector{Int},)", "@own v=:mut f(v::Vector{Int}) = (setfield!(v, :size, (100,)); v[50])", identity),
    ("A8", "gate.jl", "    m.purity == 0 || return NOT_READABLE_PROMISE\n", "",
        "f, (Int,)", "Base.@assume_effects :foldable @borrowck g(n::Int) = n + 1\n@borrowck f(n::Int) = g(n)", identity),
    ("A9", "lower.jl", "emit!(st, OP_WRITE, 0, Int[x]) : emit!(st, OP_STORE, 0, Int[x, y])", "emit!(st, OP_WRITE, 0, Int[x]) : nothing",
        "f, (Int,)", "mutable struct B; v::Vector{Int}; end\n@borrowck f(n::Int) = (b = B([1]); v = [n]; b.v = v; drop!(v); b.v[1])", identity),
    ("A11", "lower.jl", "f === Core.ifelse ? xs[3:4] :", "f === Core.ifelse ? Any[xs[3], xs[3]] :",
        "f, (Int,)", "const choose = Core.ifelse\n@borrowck f(n::Int) = (v = [n]; w = [n]; x = choose(n > 1, v, w); drop!(w); x[1])", identity),
    ("A11", "lower.jl", "            push!(xs, value!(st, o))\n        end\n        for t in tickets", "            push!(xs, value!(st, o))\n        end\n        length(xs) == 3 && xs[2] isa Int && xs[3] isa Int && xs[3] > 0 && (xs[3] = xs[2])\n        for t in tickets",
        "f, (Int,)", "@noinline @borrowck g(a::Vector{Int}, b::Vector{Int}) = b[1]\n@borrowck f(n::Int) = (v = [n]; w = [n]; drop!(w); g(v, w))", identity),
    ("A12", "gate.jl", "        m = growing_recursion(K)\n", "        m = nothing\n",
        "f, ()", "struct V{T}; n::Int; end\n@borrowck h(v::V{T}) where T<:Vector = v.n == 0 ? 0 : k(v)\n@borrowck h(v::V) = 1\n@borrowck k(v::V{Vector{T}}) where T = h(V{T}(v.n))\n@borrowck f() = h(V{Vector{Vector{Vector{Vector{Int}}}}}(1))", identity),
    ("A12", "gate.jl", "why = get!(() -> walk_code(K, mi, true), K.trusted, mi)", "why = nothing",
        "f, (Int,)", "struct P; n::Int; end\nBase.@assume_effects :total (p::P)(x) = nothing\n@own trusted=because g(x::Int) = (invokelatest(P(x), 1); nothing)\n@borrowck f(x::Int) = (g(x); x)", identity),
    ("A10", "lower.jl", "    h === nothing && return 0\n", "    return 0\n",
        "f, (Int,)", "@borrowck f(n::Int) = (v = [n]; w = [n]; try; drop!(v); w[n]; catch; return v[1]; end; 1)", identity),
    ("A14", "gate.jl", "    holds_pointer(ir.stmts[idx][:type]) && return refusal(idx, :operand, A_POINTER)\n", "",
        "f, (Int,)", "@own trusted=:x ret=:v p(v::Vector{Int}) = Core.bitcast(Ptr{Int}, getfield(getfield(v, :ref), :ptr_or_offset))\n@own trusted=:x ld(p::Ptr{Int}) = unsafe_load(p)\n@borrowck f(n::Int) = (v = [n]; ld(p(v)))", identity),
    ("A14", "gate.jl", "            holds_pointer(t) && (push!(fn.refusals, refusal(0, :operand, A_POINTER)); break)\n", "",
        "f, (Ptr{Int},)", "@borrowck f(p::Ptr{Int}) = 1", identity),
    ("A14", "tables.jl", "BuiltinRule(isa, 2, 2, B_TEST)", "BuiltinRule(isa, 2, 2, B_ANY)",
        "f, (Int,)", "@borrowck f(n::Int) = (T = Ref{DataType}(Int)[]; n isa T ? 1 : 2)", identity),
    ("A6", "gate.jl", "    supertype(t) === Function && !ismutabletype(t) && t.name.singletonname !== t.name.name || return false\n", "    return true\n",
        "f, (Int,)", NEW * "struct var\"#F\" <: Function; a::Int; var\"#F\"(a) = a == 1 ? new(a) : throw(1); end\n@borrowck f(n::Int) = @new(var\"#F\", n).a", identity),
    # each shape of code that the compiler gets wrong
    (("A15", "interface.jl", "    if why !== nothing\n", "    if false\n", "f, (Int,)", source, identity) for source in (
        "@borrowck f(n::Int) = try; [1][n]; catch; 2; end",
        "@borrowck f(n::Int) = (local y; n > 1 && (y = n); n + 1; y)",
        "@borrowck f(n::Int) = n > 1 ? n : n > 0",
        "@borrowck f(n::Int) = (v = 1; for i in 1:n; v = v === 1; end; v === 1 ? 1 : 2)",
        "@borrowck f(n::Int) = (v = ([1],); for i in 1:n; v = (v[1] isa Vector{Int},); end; v[1] isa Bool)",
        "@borrowck f(n::Int) = n > 1 ? (n > 2,) : (1,)",
        "struct P; x::Union{Nothing,Bool}; end\n@borrowck f(n::Int) = P(n > 1).x === nothing",
        "mutable struct P; x::Union{Nothing,Bool}; end\n@borrowck f(n::Int) = (p = P(nothing); p.x = n > 1; p.x === nothing)",
        "@borrowck f(n::Int) = Core.ifelse(n > 3, n > 1, nothing) === nothing",
        "@noinline @borrowck g(x::Int) = x > 1\n@noinline @borrowck g(x::Float64) = 1\n@borrowck f(n::Int) = g(n > 1 ? n : 1.0) === 1",
        "@borrowck f(n::Int) = (x = Core.Intrinsics.sitofp(Float16, n); 1)"))...,
    # stores that can happen twice
    (("A16", "stores.jl", "    is_in_loop(w, number, idx) || number in w.looped || return nothing\n", "    return nothing\n", "f, (Int,)", "mutable struct H; a::Vector{Int}; end\n" * source, identity) for source in (
        "@borrowck f(n::Int) = (h = H([1]); c = [2]; for i in 1:n; h.a = c; end; h.a[1])",
        "@borrowck f(n::Int) = (v = Vector{Vector{Int}}(undef, 1); c = [2]; for i in 1:n; v[1] = c; end; length(v[1]))",
        "@own h=:mut c=into(h) g(h::H, c::Vector{Int}) = (h.a = c; nothing)\n@borrowck f(n::Int) = (h = H([1]); c = [2]; for i in 1:n; g(h, c); end; h.a[1])",
        "@own h=:mut c=into(h) g(h::H, c::Vector{Int}, n::Int) = (h.a = c; n < 1 ? 0 : g(h, c, n - 1))\n@borrowck f(n::Int) = (h = H([1]); g(h, [2], n))"))...,
    ("A13", "interface.jl", "    isempty(native.known.lost) || return nothing\n", "",
        "f, (Int,)", "@borrowck f(n::Int) = (h = k -> (r = Ref(k); r[] * 1000); h(5) + n)", identity),
    # an error in what the gate and the audit share
    ("A13", "interface.jl", "named && !parameters_known(key.mi) && (", "false && (",
        "f, ()", "@borrowck @noinline h(x::Tuple{Type{T},Any}) where T = @isdefined(T) ? 7 : 8\n@borrowck f() = h((Int, 1))", identity),
    ("A10", "lower.jl", "stmt.dest == bb + 1 ? Int[bb+1] : Int[bb+1, stmt.dest]", "Int[bb+1]",
        "f, (Int,)", "@borrowck f(n::Int) = (v = [n]; n > 1 && drop!(v); n < 1 && return 1; v[1])", identity)]

with_field(r, field::Symbol, value) = typeof(r)((k === field ? value : getfield(r, k) for k in fieldnames(typeof(r)))...)
function with_rows(change)
    BC, t = BorrowCoreTest.CORE[], core_table()
    return change === identity ? t : BC.RowTable(map(change, t.rows), t.makers, t.needs)
end

const SOME = PART[2] == 0 ? empty(ERRORS) : ERRORS[PART[1]:PART[2]:end]
"What each part says to a program: `(the status, or the report if it is not :solved, codes of verify, codes of the audit)`"
function looks(source::String, call::String, table)
    # what has a `try` gets to the later parts only without the rule against it
    return occursin("try;", source) && !SHAPES[] ? BorrowCoreTest.without_shapes(() -> _looks(source, call, table)) : _looks(source, call, table)
end
const SHAPES = Ref(false)
function _looks(source::String, call::String, table)
    mi = load_case(Case("joined", :may, 1, call, Symbol[], "", source))
    r = run_check(mi, table; upto=:solve)
    r.status === :solved || return r, String[], String[]
    codes(rs) = sort!(unique!(String[split(split(x.text, ": ")[2], ' ')[1] for x in rs]))
    BC = BorrowCoreTest.CORE[]
    return r.status, codes(invokelatest(BC.verify, r.ledger)), codes(invokelatest(BC.account, r.ledger.world, mi, r.ledger))
end

@testset "errors that the audit finds" begin
    for (rule, file, old, new, call, source, change) in SOME
        SHAPES[] = rule == "A15"
        r = looks(source, call, invokelatest(with_rows, change))[1]
        @test r isa Report && r.status in (:refused, :violations)
    end
    for (rule, file, old, new, call, source, change) in SOME
        text = read(joinpath(BorrowCoreTest.COREDIR, file), String)
        @test (rule, count(old, text)) == (rule, 1)
        path = joinpath(mktempdir(), file)
        write(path, replace(text, old => new))
        load_core(file => path)
        SHAPES[] = rule == "A15"
        status, verify, audit = looks(source, call, invokelatest(with_rows, change))
        println(rpad(rule, 4), " ", rpad(file, 10), " verify: ", rpad(isempty(verify) ? "nothing" : join(verify, ' '), 10), " audit: ", join(audit, ' '))
        @test (rule, status, rule in audit) == (rule, :solved, true)
    end
    @test sort!(unique!([parse(Int, e[1][2:end]) for e in ERRORS])) == 1:16
    load_core()
end

if PART[1] == 1
# Somebody replaces the method that `M.x` calls. This is last, as much has to be compiled again after it
@testset "another method for the fields of modules" begin
    source = "@borrowck f(i::Int) = (Base.identity; i)"
    test = "match !== nothing && match.method === MODULE_GETPROPERTY || return"
    text = read(joinpath(BorrowCoreTest.COREDIR, "gate.jl"), String)
    @test count(test, text) == 1
    path = joinpath(mktempdir(), "gate.jl")
    write(path, replace(text, test => "true || return"))
    check_all() = invokelatest(looks, source, "f, (Int,)", core_table())
    for wrong in (false, true)
        wrong ? load_core("gate.jl" => path) : load_core()
        @test check_all() == (:solved, [], [])
        Core.eval(Module(), :(Base.getproperty(m::Module, s::Symbol) = getglobal(m, s)))
        r = check_all()
        invokelatest(foreach, m -> parentmodule(m) in (Base, Core) || Base.delete_method(m), invokelatest(methods, getproperty, (Module, Symbol)))
        wrong ? (@test r[1] === :solved && "A1" in r[3]) : (@test r[1] isa Report && BorrowCoreTest.phrases(r[1]) == [:no_method])
    end
    load_core()
end
end

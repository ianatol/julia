# From audit records to rows (T4): a record makes a row only if it is complete and nothing that it relies on has changed.
#
#     julia test/borrowck/core/records.jl
#
# The methods for these tests are defined in Base, as records are only for methods of Base and Core.

using Test
# mutants.jl runs this file again and again, with a core that it has changed
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
isassigned(BorrowCoreTest.CORE) || load_core()
@isdefined(BorrowAudit) || include(joinpath(BorrowCoreTest.TREE, "contrib", "borrowck", "audit.jl"))

@isdefined(BC) || const BC = BorrowCoreTest.CORE[]
const BA = BorrowAudit
@assert BA.BC === BC

define(code) = Base.include_string(Base, code, "bckrecords.jl")
const ROOT = "function _bckr_root(a::Vector{T}, i::Int) where T\n    @boundscheck _bckr_check(a, i)\n    return Core.memoryrefget(Core.memoryrefnew(a.ref, i, false), :not_atomic, false)\nend"
const CHECK = "Base.@assume_effects :nothrow function _bckr_check(a, i::Int)\n    return i > _bckr_limit ? ccall(:jl_breakpoint, Cvoid, (Any,), a) : nothing\nend"
const LIMIT = "const _bckr_limit = 7"
const OUTER = "_bckr_outer(a::Vector{Int}) = _bckr_root(a, 1)"
# Deleting a method brings back the one that it had replaced
function delete_all(f::Symbol)
    @invokelatest(isdefined(Base, f)) || return
    g = @invokelatest getglobal(Base, f)
    while !isempty(@invokelatest methods(g))
        foreach(Base.delete_method, @invokelatest methods(g))
    end
end

function restore()
    foreach(delete_all, (:_bckr_root, :_bckr_check, :_bckr_outer))
    define(join((LIMIT, CHECK, ROOT, OUTER), "\n"))
end
restore()

const T_ROOT = "Tuple{typeof(_bckr_root), Array{T, 1}, Int} where T"
const T_OUTER = "Tuple{typeof(_bckr_outer), Array{Int, 1}}"
const HAND = Dict(:lowering => ":call", :modes => "(:borrow, :value)", :ret => "1", :claim => "\"c\"", :visible => "\"v\"", :after_throw => "\"a\"")

"What the tool prints, with all reasons filled in"
function make_record(id::Int, types::String, table=BC.RowTable(); hand=HAND, kind::Symbol=:audit)
    T = BC.record_eval_type(Meta.parse(types))
    m, exs = BA.method_for(T, Any[])
    text, _, _ = BA.record_text(kind, id, T, types, m, exs, table; old=k -> get(hand, k, nothing), reason=(_...) -> "because")
    return replace(text, "by = \"\", second = \"\"" => "by = \"one\", second = \"two\"")
end

function table_for(text::String)
    why = Any[]
    return BC.row_table(BC.parse_records(text), Base.get_world_counter(), why), why
end
"The reason why a single record makes no row, or `nothing`"
function dropped(text::String, n::Int=1)
    t, why = table_for(text)
    length(t.rows) + length(t.makers) + length(t.needs) + length(why) == n || error("a record was lost")
    return isempty(why) ? nothing : why[1].second
end
says(text, part) = (r = dropped(text); r !== nothing && occursin(part, r) || (println(stderr, "expected `$part`, got: ", r); false))

"Evaluate `code` in Base, run `f`, and put the original definitions back"
function with_code(f, code::String)
    try
        for f in (:_bckr_root, :_bckr_check)
            occursin("function $f(a", code) && delete_all(f)
        end
        define(code)
        invokelatest(f)
    finally
        restore()
    end
end

C_method(T) = BorrowCoreTest.C._findsup(T, nothing, Base.get_world_counter())[1].method
const PATH = tempname()
const GOOD = make_record(5, T_ROOT)

@testset "records" begin

@testset "the canonical text" begin
    fp(m) = invokelatest(BC.fingerprint, m)
    key(m) = invokelatest(BC.record_key, m)
    root() = only(invokelatest(methods, Base._bckr_root))
    @test key(root()) == "Base._bckr_root|bckrecords.jl|Core.Tuple{Base.#_bckr_root,Core.Array{T1,1},Core.Int64} where T1"
    a = root()
    define(ROOT)
    b = root()
    @test a !== b && fp(a) === fp(b)
    # The number of a line, and numbers that lowering made, do not matter
    define("\n\n\n" * ROOT)
    @test fp(root()) === fp(a)
    clos = "_bckr_c(x) = (map(y -> y + 1, x), map(y -> y + 2, x), sum(z for z in x))"
    define(clos)
    m1 = only(invokelatest(methods, Base._bckr_c))
    t1, f1 = invokelatest(BC.record_method_text, m1), fp(m1)
    define(clos)
    m2 = only(invokelatest(methods, Base._bckr_c))
    @test m1 !== m2 && f1 === fp(m2)
    @test occursin("%2", t1)
    # but two of them stay different
    w = BC.RecordWriter()
    foreach(s -> BC.record_name(w, s), (Symbol("#1#2"), Symbol("#3#2"), Symbol("#1#2")))
    @test BC.record_text(w) == "#%#%%1#%#%%2#%#%%1"
    @test BC.record_plain_name.((Symbol("#s5055"), Symbol("##7#f#12"), :f12, Symbol("#self#"))) == ("#%", "##%#f#%", "f12", "#self#")
    # All that matters
    changed(code, get=root) = (local r; with_code(() -> (r = fp(get())), code); r !== fp(get()))
    @test changed(replace(ROOT, "a.ref, i, false" => "a.ref, i, true"))
    @test changed(replace(ROOT, "::Int" => "::Integer"))
    @test changed("@inline " * replace(ROOT, "return Core" => "return @inbounds Core"))
    @test changed("Base.@assume_effects :noub " * ROOT)
    @test changed("Base.@propagate_inbounds " * ROOT)
    @test changed(replace(ROOT, "    return" => "    Base.@assume_effects :nothrow length(a)\n    return")) &&
          changed(replace(ROOT, "    return" => "    length(a)\n    return"))
    # A promise at a statement alone
    define("_bckr_p(x) = sin(x)")
    p1 = fp(only(invokelatest(methods, Base._bckr_p)))
    define("_bckr_p(x) = Base.@assume_effects :nothrow sin(x)")
    p2 = only(invokelatest(methods, Base._bckr_p))
    @test p1 !== fp(p2)
    @test invokelatest(BC.record_promises, p2) == ["purity nothrow at val = sin(x)"] || invokelatest(BC.record_promises, p2)
    # What a name stands for, and the fields of a type
    define("struct _BckrS; x::Int; end; const _bckr_alias = Int; _bckr_u(s::_BckrS) = (_bckr_alias, s.x)")
    t = invokelatest(BC.record_method_text, only(invokelatest(methods, Base._bckr_u)))
    @test occursin("Base._bckr_alias=Core.Int64", t) && occursin("type Base._BckrS struct x::Core.Int64\n", t)
    # The order of a union does not matter
    text(T) = (w = BC.RecordWriter(); BC.record_type(w, T); BC.record_text(w))
    @test text(Union{Int,String,Vector{Int}}) == "Union{Core.Array{Core.Int64,1},Core.Int64,Core.String}"
    @test text(Type{T} where T<:Integer) == "Type{T1} where T1<:Core.Integer"
    # There is none for what cannot be compared
    for (x, what) in ((Ref(1), "mutable"), (Ptr{Int}(8), "address"), (Dict(1 => 2), "mutable"))
        @test_throws what BC.record_value(BC.RecordWriter(), x)
    end
    @test_throws "generated" BC.fingerprint(which(Base.structdiff, (@NamedTuple{a::Int}, @NamedTuple{b::Int})))
end

@testset "what needs a reason" begin
    @testset "$code" for (code, wants) in (
            "x + 1" => 0, "x.a" => 0, "getfield(x, :a)" => 0, "getfield(x, 1, false)" => 1, "getfield(x, :a, :acquire)" => 1, "setfield!(x, :a, 1)" => 1,
            "Core.Intrinsics.sdiv_int(x, 2)" => 1, "Core.Intrinsics.add_int(x, 2)" => 0, "Core.Intrinsics.bitcast(Bool, x)" => 1, "Core.Intrinsics.pointerref(x, 1, 1)" => 1,
            "Core.svec(x)" => 1, "map(Core.memoryrefget, x)" => 1, "map(Core.Intrinsics.add_int, x)" => 0, "(f = Core.memoryrefget; f(x, :not_atomic, false))" => 1,
            "Core.memoryrefget" => 1, "@inbounds x[1]" => 1, "ccall(:jl_breakpoint, Cvoid, (Any,), x)" => 1, "_bckr_undefined" => 1, "Some(x)" => 0, "tuple(x...)" => 0,
            "invoke(sin, Tuple{Any}, x)" => 1, "Core.finalizer(x, x)" => 1, "Core.Intrinsics.llvmcall(x, x, x)" => 1, "GC.@preserve x 1" => 0, "\$(Expr(:new, :Int))" => 1,
            "begin @simd ivdep for i in 1:x\nend end" => 1, "begin @simd for i in 1:x\nend end" => 0, "Core.Intrinsics.sdiv_int" => 1, "(m = Core; m.memoryrefget)" => 1)
        define("eval(:(_bckr_x(x) = $code))")
        lines = invokelatest(BC.record_unsafe, only(invokelatest(methods, Base._bckr_x)))
        # `@simd` has unchecked code of its own
        @test (occursin("@simd", code) ? count(startswith("loopinfo"), lines) : length(lines)) == wants
    end
    # Everything that Julia has and that is not on the list
    n = 0
    for name in names(Core.Intrinsics; all=true)
        f = isdefined(Core.Intrinsics, name) ? getglobal(Core.Intrinsics, name) : nothing
        f isa Core.IntrinsicFunction || continue
        n += BC.record_harmless_function(f)
    end
    @test n == length(BC.RECORD_HARMLESS_INTRINSICS)
end

@testset "a complete record" begin
    t, why = table_for(GOOD)
    @test isempty(why) && length(t.rows) == 1
    r = only(t.rows)
    @test (r.id, r.method, r.types) == (5, only(methods(Base._bckr_root)), BC.record_eval_type(Meta.parse(T_ROOT)))
    @test (r.lowering, r.modes, r.groups, r.ret) == (BC.L_CALL, [BC.MODE_VALUE, BC.MODE_B, BC.MODE_VALUE], [0, 2, 0], 2)
    @test only(methods(Base._bckr_check)) in r.below && only(methods(Base._bckr_check)) in r.needs && issubset(r.needs, r.below)
    @test count(occursin("Module"), split(GOOD, '\n')) >= 1  # `Core.memoryrefget` calls `getproperty(::Module, ::Symbol)`
    @test r.foreign == [("jl_breakpoint", false)]
    @test occursin("\"Base._bckr_limit\" => 0x", GOOD)
    @test occursin("\"Base._bckr_check|bckrecords.jl: purity nothrow\" => \"because\"", GOOD)
end

@testset "a record with a gap" begin
    # Each line of each list, one at a time
    lines = split(GOOD, '\n')
    n = 0
    for (i, l) in enumerate(lines)
        startswith(l, "          \"") || continue
        closing = endswith(l, "),")
        rest = [lines[1:i-1]; closing ? ["          ),"] : String[]; lines[i+1:end]]
        startswith(lines[i-1], "      ") && endswith(lines[i-1], "= (") && closing && (rest[i] = "          ),")
        text = join(rest, '\n')
        if occursin("|", l) && occursin("=> 0x", l) && dropped(text) === nothing
            # A method that needs no reason. The loader cannot know that it is missing, but the tool does, and the checker refuses
            write(PATH, text)
            @test occursin("`below` does not have", sprint(io -> BA.main(io, ["--file=$PATH", "check"])))
        else
            @test dropped(text) !== nothing
        end
        n += 1
        # Twice
        @test dropped(join([lines[1:i-1]; closing ? l[1:end-2] : l; lines[i:end]], '\n')) !== nothing
        occursin("=> \"because\"", l) || continue
        for bad in ("", "  ", "TODO", " TODO (the code has changed) because")
            @test says(join([lines[1:i-1]; replace(l, "because" => bad); lines[i+1:end]], '\n'), "has no reason for")
        end
    end
    @test n >= 12
    # Each argument
    ex = Meta.parse(GOOD)
    for (i, a) in enumerate(ex.args)
        i == 1 && continue
        r = BC.record_from_expr(Expr(:call, deleteat!(copy(ex.args), i)...))
        why = Any[]
        t = BC.row_table(Any[r], Base.get_world_counter(), why)
        empty = a.args[2] == :(())
        (a.args[1] in (:premises, :inv) || empty) ? (@test length(t.rows) == 1) : (@test isempty(t.rows) && length(why) == 1)
    end
    swap(p...) = replace(GOOD, p...; count=1)
    @test swap("because" => "it is so") != GOOD && dropped(swap("because" => "it is so")) === nothing
    @test says(swap(r"fp = 0x." => m -> m[1:end-1] * (m[end] == '0' ? '1' : '0')), "fingerprint")
    @test says(swap(r"_bckr_check[^\n]*=> 0x."s => m -> m[1:end-1] * (m[end] == '0' ? '1' : '0')), "") # some hash or list
    @test says(swap(r"\"Base._bckr_limit\" => 0x." => m -> m[1:end-1] * (m[end] == '0' ? '1' : '0')), "the value of `Base._bckr_limit`")
    @test says(swap("by = \"one\"" => "by = \"\""), "by") && says(swap("second = \"two\"" => "second = \"\""), "second") && says(swap("\"two\"" => "\"one\""), "second reader")
    @test says(swap("claim = \"c\"" => "claim = \"TODO\""), "claim")
    @test says(swap("stage = 1" => "stage = 1, extra = 1"), "unknown")
    @test says(swap("bckrecords.jl" => "array.jl"), "0 methods") && says(swap("name = :_bckr_root" => "name = :_bckr_rot"), "0 methods") && says(swap("mod = :Base" => "mod = :Core"), "0 methods")
    @test says(swap(T_ROOT => "Tuple{typeof(_bckr_root), Array, Int}"), "0 methods") || dropped(swap(T_ROOT => "Tuple{typeof(_bckr_root), Array, Int}"))
    @test says(swap(T_ROOT => "Tuple{typeof(_bckr_root), Array{T, 1}, Integer} where T"), "0 methods")
    @test says(swap(T_ROOT => "Tuple{typeof(_bckr_gone), Int}"), "_bckr_gone") && says(swap(T_ROOT => "Tuple{typeof(_bckr_root), run(`true`)}"), "")
    @test says(swap("(:borrow, :value)" => "(:borrow,)"), "modes") && says(swap("(:borrow, :value)" => "(:borrow, :value, :value)"), "modes") && says(swap(":borrow" => ":into1"), "mode")
    @test says(swap("lowering = :call" => "lowering = :read"), "only reads") && says(swap("lowering = :call" => "lowering = :what"), "lowering") && says(swap("ret = 1" => "ret = 2"), "result")
    @test says(swap("premises = ()" => "premises = ((:always, 1),)"), "premise") && says(swap("premises = ()" => "premises = ((:any_bits, 3),)"), "premises") &&
        dropped(swap("premises = ()" => "premises = ((:any_bits, 1),)")) === nothing
    @test says(swap("id = 5" => "id = -1"), "id") && says(swap("id = 5" => "id = \"5\""), "id")
    # there is no way to say that a call is harmless, or that it is never reached
    @test says(swap("inv = ()" => "listed = (), inv = ()"), "unknown") && says(swap("inv = ()" => "dead = (), inv = ()"), "unknown")
    # What is no record
    for text in ("x = 1", "run(`true`)", "audit(1)", "audit(id = 1, id = 2)", "audit(; kw...)", "using Base")
        @test_throws ArgumentError BC.parse_records(text)
    end
end

@testset "a stale record" begin
    gone(code, part) = with_code(() -> (@test says(GOOD, part)), code)
    @test dropped(GOOD) === nothing
    gone(replace(ROOT, "a.ref, i, false" => "a.ref, i, true"), "fingerprint")               # the root
    gone(replace(CHECK, "i > _bckr" => "i >= _bckr"), "_bckr_check")                        # below
    gone("const _bckr_limit = 8", "the value of `Base._bckr_limit`")                        # a constant
    gone("const _bckr_limit = Int", "_bckr_check")                                          # a constant that is another thing now
    # Replaced with the same code: the row is for the new method
    old = only(table_for(GOOD)[1].rows)
    with_code(ROOT) do
        r = only(table_for(GOOD)[1].rows)
        @test r.method !== old.method
        # A table that was made before does not fit any more, as rows are compared by `===`
        @test C_method(Tuple{typeof(Base._bckr_root),Vector{Int},Int}) === r.method
    end
    delete_all(:_bckr_check)
    @test (@invokelatest says(GOOD, "0 methods for `Base._bckr_check"))
    define(CHECK)
    @test (@invokelatest dropped(GOOD)) === nothing
    # A method of a user for the same function is another method
    Core.eval(Main, :(struct UserT; end; Base._bckr_root(a::Vector{UserT}, i::Int) = 1))
    @test (@invokelatest dropped(GOOD)) === nothing
end
@testset "several records" begin
    t5, _ = table_for(GOOD)
    outer = make_record(6, T_OUTER, t5; hand=merge(HAND, Dict(:modes => "(:borrow,)")))
    # The method with a record is in `below`, but its reasons are not asked for again
    @test occursin("Base._bckr_root|", outer) && !occursin("memoryrefnew", outer) && !occursin("_bckr_check", outer)
    @test length(table_for(GOOD * outer)[1].rows) == 2 && length(table_for(outer * GOOD)[1].rows) == 2
    # Without it, or if it is gone, so is the outer one
    @test says(outer, "needs a reason")
    for (bad, part) in (replace(GOOD, "\"two\"" => "\"\"") => "record 5", replace(GOOD, T_ROOT => "Tuple{typeof(_bckr_root), Array{Int, 1}, Int}") => "for all its types")
        t, why = table_for(bad * outer)
        @test !any(r -> r.id == 6, t.rows)
        @test any(p -> p.first == 6 && occursin(part, p.second), why)
    end
    # The same id, the same types, a maker for the same method
    int = replace(GOOD, T_ROOT => "Tuple{typeof(_bckr_root), Array{Int, 1}, Int}")
    char = replace(GOOD, T_ROOT => "Tuple{typeof(_bckr_root), Array{Char, 1}, Int}", "id = 5" => "id = 7")
    @test length(table_for(int * char)[1].rows) == 2
    for (a, b, part) in ((int, replace(char, "id = 7" => "id = 5"), "unique"), (GOOD, char, "overlaps"),
                         (GOOD, make_record(8, "Tuple{typeof(_bckr_root), Array{Char, 1}, Int}"; kind=:maker, hand=Dict(:makes => ":Array", :invariant => "\"i\"")), "same method"))
        t, why = table_for(a * b)
        @test isempty(t.rows) && isempty(t.makers) && length(why) == 2 && all(p -> occursin(part, p.second), why)
    end
    # Two methods with one key
    x = BC.RecordIndex(Base.get_world_counter())
    counts = Dict{String,Int}()
    foreach(m -> (k = BC.record_key(m); counts[k] = get(counts, k, 0) + 1), x.all)
    k = first(sort!([k for (k, n) in counts if n == 2]))
    @test says(replace(GOOD, "      below = (" => "      below = ($(repr(k)) => 0x0000000000000001,"), "2 methods for")
end

@testset "makers and needs" begin
    pair = make_record(32, "Tuple{Type{Pair}, Any, Any}"; kind=:maker, hand=Dict(:makes => ":Pair", :invariant => "\"none\""))
    t, why = table_for(pair)
    @test isempty(why) && only(t.makers).makes === Pair.body.body.name && only(t.makers).method === which(Pair, (Int, Int))
    @test says(replace(pair, ":Pair,\n" => ":Pear,\n"), "Pear") && says(replace(pair, "\"two\"" => "\"\""), "second") && says(replace(pair, "\"none\"" => "\"\""), "invariant")
    need(name, file, types, text="n >= 0") = "needs(mod = :Base, name = :$name, file = \"$file\", line = 1, types = $types, text = \"$text\")\n"
    t, why = table_for(need("_bckr_root", "bckrecords.jl", T_ROOT))
    @test isempty(why) && only(t.needs).text == "n >= 0"
    define("_bckr_two(x::Integer) = 1; _bckr_two(x) = 2")
    @test (@invokelatest says(need("_bckr_two", "bckrecords.jl", "Tuple{typeof(_bckr_two), Int}"), "2 methods"))
    @test says(need("_bckr_root", "bckrecords.jl", T_ROOT, ""), "text")
end

@testset "the records of Base" begin
    path = joinpath(BorrowCoreTest.TREE, "base", "borrowck_audit.jl")
    why = Any[]
    t = BC.row_table(BC.read_records(path), Base.get_world_counter(), why)
    @test length(t.rows) + length(t.makers) + length(t.needs) + length(why) == length(BC.read_records(path))
    # An empty table has nothing, and with it the first audited method is refused
    e = BC.row_table(Any[], Base.get_world_counter())
    @test isempty(e.rows) && isempty(e.makers) && isempty(e.needs)
    @test run_check(v -> v[1], Tuple{Vector{Int}}, e).status === :refused
end

# What the tool finds below the method of a record is in the record. A record may have more, for example methods that another record covers now
@testset "the tool follows all calls" begin
    src = BA.Source(joinpath(BorrowCoreTest.TREE, "base", "borrowck_audit.jl"))
    table, _ = BA.table_of(src)
    for r in src.records
        r.kind === :audit || continue
        m, types = BA.method_of(r)
        below, open = BA.walk(m, BA.method_for(types, Any[])[2], table)
        have = String[p.first for p in BC.record_hashes(r, :below)]
        @test (BA.id_of(r), setdiff(String[BC.record_key(b) for b in below], have), open) == (BA.id_of(r), [], [])
    end
    # `d...` in `checked_dims` is taken apart with `Core.iterate`
    @test occursin("\"Core._checked_mul_dims|boot.jl|Core.Tuple{Core.#_checked_mul_dims,Core.Int64,Core.Int64}\" => 0x", BA.renewed(src, 8, Any[])[1])
end

@testset "the tool" begin
    path = tempname()
    run_tool(args...) = (io = IOBuffer(); r = BA.main(io, String["--file=$path", args...]); (r, String(take!(io))))
    write(path, "# a comment that stays\n\n" * GOOD * "\n# another ä\n" * make_record(32, "Tuple{Type{Pair}, Any, Any}"; kind=:maker, hand=Dict(:makes => ":Pair", :invariant => "\"none\"")) * "# end\n")
    before = read(path, String)
    @test run_tool("check")[1] == 0
    @test occursin("2 records, 1 rows, 1 makers, 0 problems", run_tool("list")[2])
    code = run_tool("code", "5")[2]
    @test occursin("memoryrefnew(a.ref, i, false)", code) && occursin("purity nothrow", code) && !occursin("because", code)
    @test occursin("by = \"\"", run_tool("new", "audit", "9", T_OUTER)[2])
    for bad in (("renew",), ("renew", "all"), ("renew", "--all"), ("renew", "5", "32"), ("renew", "5,32"), ("renew", "0"), ("renew", "77"), ("new", "audit", "5", T_OUTER))
        @test_throws ErrorException run_tool(bad...)
        @test read(path, String) == before
    end
    # Nothing changed: the same record without its readers
    @test run_tool("renew", "5")[1] == 0
    after = read(path, String)
    @test after == replace(before, "by = \"one\", second = \"two\"" => "by = \"\", second = \"\""; count=1)
    @test run_tool("check")[1] == 1
    # The code below has changed: reasons for it have to be given again, others stay
    write(path, before)
    with_code(replace(CHECK, "i > _bckr" => "i >= _bckr")) do
        @test run_tool("check")[1] == 1
        run_tool("renew", "5")
        text = read(path, String)
        @test occursin("\"memoryrefnew(a.ref, i, false)\" => \"because\"", text)
        @test occursin("\"Base._bckr_check|bckrecords.jl: purity nothrow\" => \"TODO (the code has changed) because\"", text)
        @test startswith(text, "# a comment that stays\n\n") && endswith(text, "# end\n") && occursin("\n# another ä\nmaker(", text)
        # Signing it is not enough
        t, why = table_for(replace(text, "by = \"\", second = \"\"" => "by = \"one\", second = \"two\""))
        @test isempty(t.rows) && occursin("has no reason for", only(why).second)
    end
    rm(path)
end

end # records

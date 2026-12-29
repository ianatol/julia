# T6, the ways to call something. For each row and each maker there is a program that calls it, and the same call is written in all the ways of `FORMS`. The type `U`
# of the user occurs in the call where that is possible, so that the overload fuzzer finds something to hide.
#
# No form may be accepted that does not reach the row, or if the signature of the program allows less than `own` says.

struct RowCall
    id::Int             # of the row or maker
    args::String        # of the program
    types::String
    f::String
    call::Vector{String}
    own::String         # what the signature of the program has to say
end
RowCall(id, args, types, f, call; own="") = RowCall(id, args, types, f, call, own)

const ROW_CALLS = [
    RowCall(1, "v::Vector{U}", "Vector{U}", "size", ["v"]),
    RowCall(2, "v::Vector{U}", "Vector{U}", "length", ["v"]),
    RowCall(3, "v::Vector{U}, i::Int", "Vector{U}, Int", "getindex", ["v", "i"]),
    RowCall(4, "m::Matrix{U}, i::Int", "Matrix{U}, Int", "getindex", ["m", "i", "i"]),
    RowCall(5, "v::Vector{U}, u::U", "Vector{U}, U", "Base._setindex!", ["v", "u", "1"]; own="v=:mut"),
    RowCall(6, "m::Matrix{U}, u::U", "Matrix{U}, U", "Base._setindex!", ["m", "u", "1", "1"]; own="m=:mut"),
    RowCall(7, "n::Int", "Int", "Vector{Vector{U}}", ["undef", "n"]),
    RowCall(8, "n::Int", "Int", "Matrix{Vector{U}}", ["undef", "n", "n"]),
    RowCall(9, "v::Vector{U}", "Vector{U}", "axes", ["v"]),
    RowCall(10, "v::Vector{U}", "Vector{U}", "eachindex", ["IndexLinear()", "v"]),
    RowCall(11, "u::U", "U", "Base.vect", ["(u,)", "(u,)"]),
    RowCall(12, "t::Tuple{U,U}, i::Int", "Tuple{U,U}, Int", "iterate", ["t", "i"]),
    RowCall(13, "n::Int", "Int", "StepRange{Int,Int}", ["1", "2", "n"]),
    RowCall(14, "u::U", "U", "Core._typeof_captured_variable", ["u"]),
    RowCall(15, "n::Int", "Int", "rethrow", String[]),
    RowCall(16, "v::Vector{U}", "Vector{U}", "move", ["v"]; own="v=:move"),
    RowCall(17, "v::Vector{U}", "Vector{U}", "drop!", ["v"]; own="v=:move"),
    RowCall(18, "v::Vector{U}", "Vector{U}", "borrow", ["v"]),
    RowCall(19, "v::Vector{U}", "Vector{U}", "borrow_mut", ["v"]),
    RowCall(20, "n::Int", "Int", "Base._borrowck_guard", String[]),
    RowCall(21, "n::Int", "Int", "Base._borrowck_unchecked", String[]),
    RowCall(22, "n::Int", "Int", "reinterpret", ["UInt", "n"]),
    RowCall(53, "x::Float64", "Float64", "sqrt", ["x"]),
    RowCall(55, "s::String", "String", "ncodeunits", ["s"]),
    RowCall(56, "s::String, i::Int", "String, Int", "getindex", ["s", "i"]),
    RowCall(57, "s::String", "String", "iterate", ["s"]),
    RowCall(58, "n::Int", "Int", "getindex", ["Vector{U}"]),
    RowCall(59, "v::Vector{U}", "Vector{U}", "empty!", ["v"]; own="v=:mut"),
    RowCall(60, "v::Vector{U}", "Vector{U}", "pop!", ["v"]; own="v=:mut"),
    RowCall(61, "v::Vector{U}, u::U", "Vector{U}, U", "push!", ["v", "u"]; own="v=:mut"),
    RowCall(62, "v::Vector{String}, w::Vector{String}", "Vector{String}, Vector{String}", "append!", ["v", "w"]; own="v=:mut"),
    RowCall(63, "v::Vector{Vector{U}}, n::Int", "Vector{Vector{U}}, Int", "resize!", ["v", "n"]; own="v=:mut"),
    RowCall(64, "v::Vector{String}", "Vector{String}", "copy", ["v"]),
    RowCall(65, "v::Vector{String}, w::Vector{String}", "Vector{String}, Vector{String}", "copyto!", ["v", "w"]; own="v=:mut"),
    RowCall(66, "n::Int", "Int", "Dict{U,U}", String[]),
    RowCall(67, "d::Dict{U,U}", "Dict{U,U}", "length", ["d"]),
    RowCall(68, "d::Dict{Int,U}, i::Int", "Dict{Int,U}, Int", "haskey", ["d", "i"]),
    RowCall(69, "d::Dict{Int,U}, i::Int", "Dict{Int,U}, Int", "getindex", ["d", "i"]),
    RowCall(70, "d::Dict{Int,String}, i::Int, s::String", "Dict{Int,String}, Int, String", "get", ["d", "i", "s"]),
    RowCall(71, "n::Int", "Int", "Base.diff_names", ["(:a, :b)", "(:b,)"]),
    RowCall(72, "u::U", "U", "keys", ["(a = u,)"]),
    RowCall(73, "n::Int", "Int", "fill", ["1.0", "(n, n)"]),
    RowCall(74, "n::Int", "Int", "collect", ["1:n"]),
    RowCall(77, "v::Vector{U}", "Vector{U}", "popfirst!", ["v"]; own="v=:mut"),
    RowCall(79, "s::String, i::Int", "String, Int", "iterate", ["s", "i"]),
    RowCall(80, "d::Dict{Int,Float64}, i::Int", "Dict{Int,Float64}, Int", "setindex!", ["d", "2.0", "i"]; own="d=:mut"),
    RowCall(81, "s::String", "String", "collect", ["s"]),
    RowCall(31, "n::Int", "Int", "UnitRange{Int}", ["1", "n"]),
    RowCall(32, "u::U", "U", "Pair", ["u", "u"]),
    RowCall(33, "u::U", "U", "Pair{U,U}", ["u", "u"]),
    RowCall(34, "u::U", "U", "Base.Iterators._pairs_elt", ["pairs((a = u,))", ":a"]),
    RowCall(35, "u::U", "U", "NamedTuple{(:a,)}", ["(u,)"]),
    RowCall(36, "u::U", "U", "NamedTuple{(:a,),Tuple{U}}", ["(u,)"]),
    RowCall(37, "n::Int", "Int", "Complex", ["n", "n"]),
    RowCall(38, "u::U", "U", "Base.RefValue{U}", ["u"]),
    RowCall(39, "v::Vector{U}", "Vector{U}", "Base.Iterators.Enumerate", ["v", "1"]),
    RowCall(40, "v::Vector{U}", "Vector{U}", "Base.Iterators.Zip", ["(v, v)"]),
    RowCall(41, "v::Vector{U}", "Vector{U}", "LinearIndices", ["axes(v)"]),
    RowCall(42, "n::Int", "Int", "LinearIndices{0,Tuple{}}", ["()"]),
    RowCall(43, "u::U", "U", "Base.Pairs{Symbol}", ["(a = u,)", "nothing"]),
    RowCall(44, "v::Vector{U}", "Vector{U}", "Base.Pairs", ["v", "LinearIndices(v)"]),
    RowCall(45, "s::String", "String", "ArgumentError", ["s"]),
    RowCall(46, "s::String", "String", "ErrorException", ["s"]),
    RowCall(47, "u::U", "U", "DomainError", ["u", "\"a\""]),
    RowCall(48, "u::U", "U", "InexactError", [":a", "Int", "u"]),
    RowCall(49, "v::Vector{U}", "Vector{U}", "BoundsError", ["v", "1"]),
    RowCall(50, "s::String", "String", "DimensionMismatch", ["s"]),
    RowCall(51, "u::U", "U", "Base.Fix{1}", ["===", "u"]),
    RowCall(52, "n::Int", "Int", "Base.OneTo{Int}", ["n"])]

# How to call `f` with the arguments `a`: definitions and an expression. `nothing` if it cannot be written like this. `SIGN` is replaced by a macro with the
# signature that a method with the arguments `x1, ...` needs. Closures cannot have one, so they are refused where one is needed
xs(a) = join(("x$i" for i in eachindex(a)), ", ")
const FORMS = Pair{Symbol,Function}[
    :direct => (f, a) -> ("", "$f($(join(a, ", ")))"),
    :invoke => (f, a) -> ("", "invoke($f, Tuple{$(join(("Core.Typeof($x)" for x in a), ", "))}, $(join(a, ", ")))"),
    :splat => (f, a) -> ("", "$f(($(join(a, ", "))$(length(a) == 1 ? "," : ""))...)"),
    :keyword => (f, a) -> ("SIGN g($(xs(a)); k::Int=1) = (k == 1; $f($(xs(a))))", "g($(join(a, ", ")); k=2)"),
    :do_ => (f, a) -> ("@borrowck g(h) = h()", "g() do; $f($(join(a, ", "))); end"),
    :pipe => (f, a) -> isempty(a) ? nothing : length(a) == 1 ? ("", "$(a[1]) |> $f") : ("", "$(a[end]) |> x -> $f($(join(a[1:end-1], ", ")), x)"),
    :compose => (f, a) -> ("", "(identity ∘ $f)($(join(a, ", ")))"),
    :fix1 => (f, a) -> length(a) == 2 ? ("", "Base.Fix1($f, $(a[1]))($(a[2]))") : nothing,
    :fix2 => (f, a) -> length(a) == 2 ? ("", "Base.Fix2($f, $(a[2]))($(a[1]))") : nothing,
    :closure => (f, a) -> ("", "(h = () -> $f($(join(a, ", "))); h())"),
    :handler => (f, a) -> ("", "try; [1][1]; $f($(join(a, ", "))); catch; end"),
    :functor => (f, a) -> ("struct Q; end\nSIGN (q::Q)($(xs(a))) = $f($(xs(a)))", "Q()($(join(a, ", ")))"),
    :broadcast => (f, a) -> isempty(a) ? nothing : ("", "$f.($(join(("($x,)" for x in a), ", ")))"),
    :map => (f, a) -> isempty(a) ? nothing : ("", "map($f, $(join(("($x,)" for x in a), ", ")))"),
    :latest => (f, a) -> ("", "invokelatest($f$(join((", " * x for x in a))))"),
    :kwcall => (f, a) -> ("", "Core.kwcall(NamedTuple(), $f$(join((", " * x for x in a))))")]

function form_case(c::RowCall, form::Symbol; own::String=c.own)
    made = Dict(FORMS)[form](c.f, c.call)
    made === nothing && return nothing
    before, call = made
    before = replace(before, "SIGN" => isempty(own) ? "@borrowck" : "@own x1=" * split(own, '=')[2])
    c.id == 15 && (call = "try; n == 5 && throw(n); catch; $call; end")
    source = string("struct U; x::Int; end\n", before, "\n", isempty(own) ? "@borrowck" : "@own $own", " f(", c.args, ") = (", call, "; nothing)\n")
    return Case("row$(c.id)_$form", :may, 1, "f, ($(c.types),)", Symbol[], "", source)
end

# The rows and makers in the ledger of a program
function rows_reached(source::Case, table)
    BC = BorrowCoreTest.CORE[]
    r = run_check(load_case(source), table)
    r.ledger === nothing && return r, Int[]
    ids = Int[]
    for fn in r.ledger.order
        fn.maker == 0 || push!(ids, fn.maker)
        append!(ids, Int[t.id for t in fn.tickets if t.kind === BC.T_ROW])
    end
    return r, unique!(ids)
end

"""
    test_forms(; bodies=[:count, :stops], io=nothing) -> (findings, accepted, stats)

`accepted` says for each row which forms are accepted. The findings are of these kinds:

- `:not_reached`: accepted, but the row is not in the ledger. (The direct call has to be accepted, and reach it.)
- `:less_mode`: accepted although the program has no permission to do that with its argument
- those of `fuzz_overloads`
"""
function test_forms(table; rows=Int[c.id for c in ROW_CALLS], bodies::Vector{Symbol}=[:count, :stops], seed::Int=1, io::Union{Nothing,IO}=nothing)
    findings, accepted = Any[], Dict{Int,Vector{Symbol}}()
    cases = Case[]
    for c in ROW_CALLS
        c.id in rows || continue
        yes = accepted[c.id] = Symbol[]
        for (form, _) in FORMS
            p = form_case(c, form)
            p === nothing && continue
            r, ids = rows_reached(p, table)
            r.status in (:error, :unsolved, :accounting) && !refused_by_a13(r) && push!(findings, (:disagree, p.id, first(string(r), 500)))
            if r.status !== :accepted
                form === :direct && push!(findings, (:direct_refused, p.id, first(string(r), 500)))
                continue
            end
            push!(yes, form)
            push!(cases, p)
            c.id in ids || push!(findings, (:not_reached, p.id, string(ids)))
            if c.own != ""
                for own in (c.own == "v=:move" ? ("", "v=:mut") : ("",))
                    run_check(load_case(form_case(c, form; own)), table).status === :accepted && push!(findings, (:less_mode, p.id, own))
                end
            end
        end
        io === nothing || (println(io, "  row ", c.id, ": ", join(yes, " ")); flush(io))
    end
    # what Base may call for any type is tried with one form only
    fuzzed, stats = fuzz_overloads(filter(c -> endswith(c.id, "_direct"), cases); seed, bodies, four=false)
    more, stats2 = fuzz_overloads(filter(c -> !endswith(c.id, "_direct"), cases); seed, bodies, four=false, hooks=false)
    return append!(findings, fuzzed, more), accepted, (stats, stats2)
end

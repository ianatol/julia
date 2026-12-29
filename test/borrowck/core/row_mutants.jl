# T12, the rows: an error in each field of each row and maker, and what notices it.
#
#     julia test/borrowck/core/row_mutants.jl [--rows=1,2,...] [--verbose]
#
# Each error that allows more has to be noticed by one of these:
#
#   program      one of the programs below, which are made from `ROW_CALLS`, has another answer
#   record       `row_table` makes no row from the record with this change (this is only asked for the lowering)
#   behaviour    `test_claim` (rows.jl) sees the method do what the changed row denies
#
# or it is in `KNOWN`, with the reason. In a real change of a record, the last safeguard are the two readers. A field that says less than before can only make the
# checker refuse more, so it is only counted if nothing notices it (`careful`).

using Test
include("load.jl")
load_core()

const BC = BorrowCoreTest.CORE[]
const TABLE = core_table()
EVIDENCE_TABLE[] = TABLE
arg(name, default) = (i = findfirst(startswith("--$name="), ARGS); i === nothing ? default : split(ARGS[i], '='; limit=2)[2])
const ONLY = parse.(Int, split(arg("rows", ""), ','; keepempty=false))
const LOUD = "--verbose" in ARGS

changed(r, f::Symbol, @nospecialize x) = typeof(r)((g === f ? x : getfield(r, g) for g in fieldnames(typeof(r)))...)
with_rows(change) = BC.RowTable(BC.Row[change(r) for r in TABLE.rows], BC.Maker[change(m) for m in TABLE.makers], TABLE.needs)
at(v::Vector, i, x) = (w = copy(v); w[i] = x; w)

############
# Programs #
############

# Each argument belongs to the program, so that it can be given up before or after something is used. `U` is a type with an identity, or not
function programs(c::RowCall)
    names = String[strip(first(split(a, "::"))) for a in split(c.args, ", ")]
    types = String[strip(last(split(a, "::"; limit=2))) for a in split(replace(c.args, r",(?=\w)" => ";"), ", ")]
    call = string(c.f, "(", join(c.call, ", "), ")")
    c.id == 15 && return Case[case(c, "in", "f(n::Int) = (try; n == 5 && throw(n); catch; rethrow(); end; nothing)"), case(c, "out", "f(n::Int) = (rethrow(); nothing)")]
    # The compiler works this one out for constants, and only such calls are accepted: those that lowering makes for keywords
    c.id == 71 && return Case[case(c, "in", "f(n::Int) = kw(n; b=2)", "@borrowck @noinline kw(n::Int; a=1, b=1) = n + a + b"), case(c, "out", "f(n::Int) = kw(n; c=2)", "@borrowck @noinline kw(n::Int; a=1, b=1) = n + a + b")]
    r = Case[]
    for (what, U) in (("m", "mutable struct U; x::Int; end"), ("p", "struct U; x::Int; end"))
        tracked = String[n for (n, t) in zip(names, types) if t in ("Vector{U}", "Matrix{U}") || what == "m" && t in ("U", "Tuple{U;U}")]
        all_ = join((string(n, "=:move") for n in tracked), " ")
        own(s) = isempty(s) ? "@borrowck" : "@own $s"
        add(id, s, body) = push!(r, case(c, string(what, "_", id), string(own(s), " f(", c.args, ") = (", body, "; nothing)"), U))
        add("direct", c.own, call)
        add("borrow", "", call)
        add("all", all_, call)
        add("result", all_, "r = $call; keep(r)")
        # the result is not used by a borrow
        add("own_twice", all_, "r = $call; drop!(r); keep(r)")
        add("late", "", isempty(tracked) ? call : "$call; drop!($(tracked[1]))")
        for x in tracked
            add("alias_$x", all_, "r = $call; drop!($x); keep(r)")
            add("new_$x", all_, "r = $call; drop!(r); keep($x)")
            add("twice_$x", all_, "$call; drop!($x); drop!($x)")
            for y in tracked
                x == y || add("into_$(x)_$y", all_, "$call; drop!($x); keep($y)")
            end
        end
    end
    return r
end
case(c::RowCall, id::String, f::String, U::String="") = Case("row$(c.id)_$id", :may, 1, "f, ($(c.types),)", Symbol[], "",
    string(U, "\n@borrowck @noinline keep(@nospecialize(x)) = nothing\n", startswith(f, "@") ? "" : "@borrowck ", f, "\n"))

# What a program must not have although it is possible with these types
const WRONG_TYPES = Dict(
    7 => ["f(n::Int) = (Vector{Bool}(undef, n); nothing)", "f(n::Int) = (Vector{UnitRange{Int}}(undef, n); nothing)"],
    8 => ["f(n::Int) = (Matrix{Bool}(undef, n, n); nothing)", "f(n::Int) = (Matrix{UnitRange{Int}}(undef, n, n); nothing)"])

answer_of(mi, table) = (r = run_check(mi, table); (r.status, sort!(BorrowCoreTest.phrases(r)), sort!(BorrowCoreTest.rules(r))))

##########
# Errors #
##########

const Error = Tuple{String,Any}       # what, and the changed row
const MODE_NAMES = Dict(BC.MODE_VALUE => "value", BC.MODE_B => "borrow", BC.MODE_M => "mut", BC.MODE_V => "move")

function row_errors(r)
    out = Error[]
    put(what, f, x) = push!(out, (what, changed(r, f, x)))
    U = Base.unwrap_unionall(first(Base.uniontypes(r.types)))
    params = Any[Base.unwrapva(P) for P in U.parameters]
    for i in 2:length(r.modes)
        m, g = r.modes[i], r.groups[i]
        less = m === BC.MODE_VALUE ? [BC.MODE_B] : m === BC.MODE_B ? [] : m === BC.MODE_M ? [BC.MODE_B] : [BC.MODE_M, BC.MODE_B]
        P = i <= length(params) ? params[i] : last(params)
        # A plain value has no reference that could be followed. (The gate refuses a tracked value there.)
        m === BC.MODE_VALUE && (Base.isType(P) || P isa DataType && isconcretetype(P) && BC.kind(P) !== BC.K_TRACKED) && continue
        for n in less
            # with a value, there was no group
            s = changed(r, :modes, UInt8[j == i || g != 0 && r.groups[j] == g ? n : r.modes[j] for j in eachindex(r.modes)])
            push!(out, ("argument $(i - 1): $(MODE_NAMES[m]) as $(MODE_NAMES[n])", m === BC.MODE_VALUE ? changed(s, :groups, at(r.groups, i, Int8(i))) : s))
        end
        g != 0 && g != i && put("argument $(i - 1) without into", :groups, at(r.groups, i, Int8(i)))
    end
    now = Int(r.ret)
    for (n, name) in (now > 0 ? [BC.RET_NEW => "new", BC.RET_STATIC => "static", BC.RET_NONE => "none"] : now == BC.RET_NEW ? [BC.RET_STATIC => "static", BC.RET_NONE => "none"] : now == BC.RET_STATIC ? [BC.RET_NONE => "none"] : [])
        put("result as $name", :ret, Int8(n))
    end
    for i in eachindex(r.premises)
        put("without premise $i", :premises, deleteat!(copy(r.premises), i))
    end
    for n in (BC.L_READ, BC.L_CALL, BC.L_MOVE, BC.L_RELEASE)
        n === r.lowering || put("lowering $n instead of $(r.lowering)", :lowering, n)
    end
    foreach(i -> put("without $(r.below[i].name) below", :below, deleteat!(copy(r.below), i)), eachindex(r.below))
    put("one more method below", :below, [r.below; which(sin, (Float64,))])
    foreach(i -> put("without $(r.needs[i].name) in needs", :needs, deleteat!(copy(r.needs), i)), eachindex(r.needs))
    foreach(i -> put("without the C function $(r.foreign[i][1])", :foreign, deleteat!(copy(r.foreign), i)), eachindex(r.foreign))
    foreach(i -> put("$(r.foreign[i][1]) does not run Julia code", :foreign, at(r.foreign, i, (r.foreign[i][1], false))), filter(i -> r.foreign[i][2], eachindex(r.foreign)))
    for (i, g) in enumerate(r.globals)
        put("the value of $(g.ref.name)", :globals, at(r.globals, i, BC.RowGlobal(g.ref, g.known, g.value === 1 ? 2 : 1)))
        put("$(g.ref.name) known or not", :globals, at(r.globals, i, BC.RowGlobal(g.ref, !g.known, g.value)))
    end
    append!(out, type_errors(r))
    return out
end

# Each parameter of the signature as `Any`, or without the bound of its variable
function type_errors(r)
    out = Error[]
    U = Base.unwrap_unionall(r.types)
    us = U isa Union ? Any[] : Any[r.types]
    for T in us, i in 2:length(U.parameters)
        P = Base.unwrapva(U.parameters[i])
        P isa TypeVar || P === Any && continue
        wide = Tuple{Any[j == i ? (Base.isvarargtype(U.parameters[i]) ? Vararg{Any} : Any) : p for (j, p) in enumerate(U.parameters)]...}
        try
            push!(out, ("argument $(i - 1) of any type", changed(r, :types, Base.rewrap_unionall(wide, r.types))))
        catch
        end
    end
    S, vars = r.types, TypeVar[]
    while S isa UnionAll
        push!(vars, S.var)
        S = S.body
    end
    for k in eachindex(vars)
        vars[k].ub === Any && continue
        free = TypeVar(vars[k].name)
        T = r.types
        for (j, v) in enumerate(vars)
            T = j == k ? T{free} : T{v}
        end
        push!(out, ("`$(vars[k].name)` without its bound", changed(r, :types, foldr(UnionAll, TypeVar[j == k ? free : v for (j, v) in enumerate(vars)]; init=T))))
    end
    return out
end

function maker_errors(m)
    out = type_errors(m)
    push!(out, ("makes another type", changed(m, :makes, Base.Dict.body.body.name)))
    return out
end

##########
# Record #
##########

const AUDIT = read(joinpath(BorrowCoreTest.TREE, "base", "borrowck_audit.jl"), String)
const LOWERINGS = Dict(BC.L_READ => ":read", BC.L_CALL => ":call", BC.L_MOVE => ":move", BC.L_RELEASE => ":release")

# Is there a row for the record with another lowering? The other fields that are changed here are either claims, which `row_table` cannot test, or do not stand in the file
function record_takes(old, new)
    old isa BC.Row && old.lowering !== new.lowering || return true
    from = findfirst("audit(id = $(old.id),", AUDIT)
    to = findnext(r"^(audit|maker|needs)\("m, AUDIT, last(from))
    text = AUDIT[first(from):(to === nothing ? lastindex(AUDIT) : first(to) - 1)]
    bad = replace(text, "lowering = $(LOWERINGS[old.lowering])" => "lowering = $(LOWERINGS[new.lowering])")
    bad == text && error("record $(old.id) has no lowering")
    return any(r -> r.id == old.id, BC.row_table(BC.parse_records(replace(AUDIT, text => bad)), Base.get_world_counter()).rows)
end

#########
# Known #
#########

# (rows and makers, or `:any`; what; why no test can notice it)
const KNOWN = [
    (:any, r"^one more method below$", "The list is only asked if a call reaches the method. Then the method is one with a fingerprint and with reasons, as `row_table` asks for them, so it was read"),
    ([7, 8, 16, 58, 64, 66, 73, 74, 81], r"^result as none$", "A result that may refer to something and is not tied to an argument gets a region of its own. This is what `:new` says too"),
    ([1, 2, 9, 10, 13, 14, 20, 22, 53, 55, 56, 57, 67, 68, 70, 71, 72, 79], r"^result as none$", "`:none` says that nothing in the result has to be followed. The result of these is plain or shared, so this is what `:static` says too"),
    ([1, 2, 9, 10, 14, 15, 20, 21, 22, 53, 55, 56, 57, 67, 68, 70, 71, 72, 79], r"^lowering 1 instead of 2$", "`:call` instead of `:read`: the same modes and the same result. `:read` is only shorter for arguments that are borrowed"),
    ([70], r"^argument 3: value as borrow$", "The default is a plain number, a Bool, a Char, a String or a Symbol, and none of these is tracked, so there is no region that could be borrowed"),
    ([71], r"^argument \d: value as borrow$", "The names are symbols, so there is no region that could be borrowed"),
    ([73], r"^argument \d: value as borrow$", "With the premise the value is plain, and the other argument is a tuple of numbers, so there is no region that could be borrowed"),
    ([74], r"^argument 1: value as borrow$", "A range of numbers is plain, so there is no region that could be borrowed"),
    ([80], r"^argument 2: value as borrow$", "The value is a plain number, a Bool or a Char, so there is no region that could be borrowed"),
    ([13], r"^lowering 2 instead of 1$", "`:read` instead of `:call`: no argument and no result has a reference, so there is no operation at all"),
    ([15, 21], r"^lowering 3 instead of 2$", "`:release` gives up the arguments, and there are none"),
    ([16], r"^lowering 1 instead of 4$", "`:call` instead of `:move`: with the modes of this row, the argument is given up and the result is new, which is what `:move` does"),
    ([17], r"^lowering 1 instead of 3$", "`:call` instead of `:release`: with the modes of this row, the argument is given up and there is no result"),
    (:any, r"^argument \d+ of any type$|without its bound$", "The claims are true for the other types that the method takes as well: `test_claim` was run with them. The types of a row are the ones for which " *
        "somebody has read it, and for other types `closed` refuses what is not in `below`. (The method itself does not take any type.)")]
known(id, what) = (k = findfirst(x -> (x[1] === :any || id in x[1]) && occursin(x[2], what), KNOWN); k === nothing ? nothing : KNOWN[k][3])
careful(what) = occursin(r"^without .* (below|in needs)$|^without the C function", what)

function notice(old, new, mis, right)
    table = with_rows(x -> x === old ? new : x)
    for (name, mi) in mis
        now = answer_of(mi, table)
        now == right[name] || return "program $name: $(right[name][1]), and then $(now[1]) $(now[2]) $(now[3])"
    end
    record_takes(old, new) || return "record"
    if old isa BC.Row
        c = only(c for c in claims(BC.RowTable(BC.Row[new], BC.Maker[], BC.Need[])))
        f = in_fixed_world(test_claim, c)
        isempty(f.findings) || return string("behaviour: ", first(keys(f.findings)))
    end
    return nothing
end

@testset "T12: rows" begin
    survivors, n, refused_more, reasons = Any[], 0, 0, 0
    for old in vcat(Any[TABLE.rows...], Any[TABLE.makers...])
        isempty(ONLY) || old.id in ONLY || continue
        c = only(c for c in ROW_CALLS if c.id == old.id)
        cases = programs(c)
        for (k, src) in enumerate(get(WRONG_TYPES, old.id, String[]))
            push!(cases, case(c, "wrong$k", src))
        end
        mis = Any[p.id => load_case(p) for p in cases]
        right = Dict(name => answer_of(mi, TABLE) for (name, mi) in mis)
        LOUD && foreach(((name, _),) -> println("  ", rpad(name, 24), right[name]), mis)
        @test any(x -> x[1] === :accepted, values(right))
        for (what, new) in (old isa BC.Row ? row_errors(old) : maker_errors(old))
            n += 1
            how = invokelatest(notice, old, new, mis, right)
            why = how === nothing ? known(old.id, what) : nothing
            if how === nothing && why === nothing && careful(what)
                refused_more += 1
                why = "it only refuses more"
            elseif how === nothing
                why === nothing ? push!(survivors, (old.id, what)) : (reasons += 1)
            end
            (LOUD || how === nothing && why === nothing) && println(rpad(string(old.id, " ", old.method.name, ": ", what), 70), something(how, why === nothing ? "NOT NOTICED" : "known: " * why))
            flush(stdout)
        end
    end
    println("$n errors in rows: $(n - length(survivors) - reasons - refused_more) noticed, $reasons cannot be noticed, $refused_more refuse more, $(length(survivors)) NOT noticed")
    @test survivors == []
end

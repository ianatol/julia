# This file is a part of Julia. License is MIT: https://julialang.org/license

# Makes, shows and renews the audit records of the borrow checker (base/borrowck_audit.jl).
#
#     julia contrib/borrowck/audit.jl list                         each record, and why it makes no row
#     julia contrib/borrowck/audit.jl check                        the same, but only for records with a problem, which are errors
#     julia contrib/borrowck/audit.jl code ID                      the code behind a record, and what needs a reason, without the reasons that somebody gave
#     julia contrib/borrowck/audit.jl new audit ID TYPES           print a new record. TYPES is like 'Tuple{typeof(size),Array{T,1}} where T'
#     julia contrib/borrowck/audit.jl new maker ID TYPES
#     julia contrib/borrowck/audit.jl renew ID                     write one record again after its code has changed. It needs two readers again
#
# Options: `--file=PATH` for another file of records, `--example=TYPES` (more than once) for concrete types with which `below` is computed. Without it, examples
# are made from TYPES with a few element types, which does not find everything that other types would reach. Then the checker refuses these types.
#
# There is no command that renews all records, and there should not be one: whoever renews a record has to read the code.
# Use a Julia that was built from this source, as the records are for the methods of the Julia that runs this.

module BorrowAudit

const Comp = Base.Compiler
const TREE = normpath(joinpath(@__DIR__, "..", ".."))

if !isdefined(Comp, :BorrowCore)
    Base.include(Comp, joinpath(TREE, "Compiler", "src", "ssair", "borrowck", "BorrowCore.jl"))
end
const BC = invokelatest(getglobal, Comp, :BorrowCore)::Module

############
# Examples #
############

struct SampleStruct; x::Int; end
mutable struct SampleObject; x::Int; end

const SAMPLES = Any[Int, UInt8, Float64, Bool, Char, String, Symbol, Nothing, Vector{Int}, Tuple{Int,Int}, SampleStruct, SampleObject]
const ELTYPES = Any[SAMPLES; Any; Union{Nothing,Int}]

# Values for the variables of a `where`. Lowering has no kinds, so the name has to tell
samples(v::TypeVar) = v.name in (:N, :n) ? Any[1, 2] : v.name === :names ? Any[(), (:a,), (:a, :b)] : ELTYPES

# One type, as an argument of a call that can be resolved. `Type{T}` stands for the type `T` itself, as in the examples that a person gives
exact(@nospecialize(t)) = Base.isTypeEq(t) && !Base.has_free_typevars(t) ? Comp.widenconst(Comp.Const(Base.type_parameter(t))) : t
exact_call(@nospecialize(tt)) = Tuple{Any[exact(t) for t in tt.parameters]...}

function samples(@nospecialize(t))
    t = exact(t)
    Base.isdispatchelem(t) && return Any[t]
    t isa Union && return Any[samples(t.a); samples(t.b)]
    t isa UnionAll && return Any[x for s in samples(t.var) for x in (try; samples(t{s}); catch; Any[]; end)]
    t === Tuple && return Any[Tuple{}, Tuple{Int}, Tuple{Int,Int}, Tuple{Int,SampleObject}, Tuple{SampleObject,Int,String}]
    # `Tuple{Vararg{Symbol}}`: tuples with a few elements
    t isa DataType && t.name === Tuple.name && length(t.parameters) == 1 && Base.isvatuple(t) && return Any[Tuple{ntuple(Returns(s), n)...} for s in samples(t.parameters[1].T) for n in (0, 1, 2)]
    return Any[s for s in Any[SAMPLES; exact(Type{Int}); typeof(+)] if s <: t]
end

function examples(@nospecialize(types), out::Vector{Any}=Any[])
    if types isa UnionAll
        for s in samples(types.var)
            t = try; types{s}; catch; continue; end
            examples(t, out)
        end
    elseif types isa Union
        examples(types.a, out)
        examples(types.b, out)
    elseif types isa DataType
        last = types.parameters[end]
        lists = Any[samples(p) for p in types.parameters if !Base.isvarargtype(p)]
        any(isempty, lists) && return out
        # All combinations if there are few, otherwise each type at least once in each place
        heads = prod(length, lists; init=1.0) <= 64 ? vec(Any[h for h in Iterators.product(lists...)]) :
            Any[ntuple(i -> lists[i][mod1(k, length(lists[i]))], length(lists)) for k in 1:maximum(length, lists)]
        for h in heads
            if Base.isvarargtype(last)
                T = Base.unwrapva(last)
                for n in (0, 1, 2, 3), s in samples(T)
                    push!(out, Tuple{h...,ntuple(Returns(s), n)...})
                end
            else
                push!(out, Tuple{h...})
            end
        end
    end
    return unique!(out)
end

# The one method that these examples call. Examples for which there is another method are left out
function method_for(types::Type, given::Vector{Any})
    world = Base.get_world_counter()
    list = isempty(given) ? examples(types) : Any[exact_call(e) for e in given]
    found = Pair{Any,Method}[]
    for e in list
        match = Comp._findsup(e, nothing, world)[1]
        match === nothing && continue
        types <: match.method.sig && e <: types && push!(found, e => match.method)
    end
    ms = unique!(Method[p.second for p in found])
    isempty(ms) && error("no method is called for the examples and has a signature that includes all of `$types`. Make it narrower, or give examples with --example")
    length(ms) == 1 || error("$(length(ms)) methods for `$types`: $(join(ms, ", "))")
    return only(ms), Any[p.first for p in found]
end

# What can be reached from these examples. A method that has a row for these types is not entered. `open` has the first call of each kind
# in each method that cannot be followed
function walk(root::Method, list::Vector{Any}, table; from::IdDict{Method,Method}=IdDict{Method,Method}())
    world = Base.get_world_counter()
    interp = BC.KernelInterpreter(world)
    below, open = Method[], Tuple{Method,Symbol,String}[]
    seen, todo = Base.IdSet{Any}(), Any[]
    for e in list
        push!(todo, BC.FnKey(Comp.specialize_method(Comp._findsup(e, nothing, world)[1])))
    end
    while !isempty(todo)
        key = popfirst!(todo)::BC.FnKey
        key in seen && continue
        push!(seen, key)
        mi = key.mi
        m = mi.def::Method
        m === root || m in below || push!(below, m)
        m !== root && any(r -> r.method === m && mi.specTypes <: r.types, table.rows) && continue
        ir = @something BC.infer_ir(interp, key) BC.infer_ir(interp, BC.FnKey(mi)) Some(nothing)
        lost(what, text) = any(x -> x[1] === m && x[2] === what, open) || push!(open, (m, what, text))
        ir === nothing && (lost(:no_code, "there is no code for it that can be looked at"); continue)
        for i in 1:length(ir.stmts)
            s = ir.stmts[i][:stmt]
            Meta.isexpr(s, :new_opaque_closure) && lost(:opaque_closure, string(s))
            Meta.isexpr(s, :call) || continue
            ops = BC.call_operands(ir, s, true)
            if ops === nothing
                # a tuple of the elements of an array or a tuple is made without a call of `iterate`
                types = BC.splatted_types(ir, s)
                types !== nothing && Comp.singleton_type(types[1]) in BC.QUIET_BUILTINS || lost(:_apply_iterate, string(s))
                continue
            end
            f = Comp.singleton_type(ops[1].type)
            if f isa Core.Builtin
                f isa Core.IntrinsicFunction || f in BC.QUIET_BUILTINS || lost(nameof(f), string(s))
                continue
            end
            types = Any[BC.dispatch_type(o.type) for o in ops]
            for c in something(BC.split_cases(types), [types])
                any(t -> t === Union{}, c) && continue
                matches = Comp.findall(Tuple{c...}, Comp.method_table(interp); limit=BC.MAX_REACHED)
                if matches === nothing || !Base.isdispatchelem(c[1]) || any(o -> BC.is_vague_type(o.type, true), ops)
                    lost(:dynamic, string(Tuple{c...}))
                end
                matches === nothing && continue
                for match in matches
                    match.method === root || get!(from, match.method, m)
                    push!(todo, BC.FnKey(Comp.specialize_method(match), BC.constants(ops, match.method)))
                end
            end
        end
    end
    return below, open
end

###########
# Writing #
###########

const TODO = "TODO"
hex(x::UInt64) = string("0x", string(x; base=16, pad=16))

function list(io::IO, key::Symbol, items::Vector{String})
    if isempty(items)
        print(io, ",\n      ", key, " = ()")
    else
        print(io, ",\n      ", key, " = (")
        foreach(x -> print(io, "\n          ", x, ","), items)
        print(io, ")")
    end
end
pairs_text(xs, reason) = String[string(repr(x), " => ", repr(reason(x))) for x in xs]

# Does a method have a record for all of its types already?
covered(table, m::Method) = any(r -> r.method === m && m.sig <: r.types, table.rows) || any(r -> r.method === m && m.sig <: r.types, table.makers)

# An error that says how it gets there, if a method below has no text, for example as it is a generated function
function readable(b::Method, root::Method, from::IdDict{Method,Method})
    try
        BC.record_not_plain(b)
    catch e
        e isa ErrorException || rethrow()
        way, x = [BC.record_key(b)], b
        while x !== root
            x = from[x]
            pushfirst!(way, BC.record_key(x))
        end
        error("this method cannot be part of a record: ", e.msg, "\n  ", join(way, "\n  calls "),
            "\nIf one of these calls is only reached for some types, make a record for narrower types")
    end
    return nothing
end

"""
The text of a record. `old` gives the parts that a person wrote: `old(key)` is the source text of a value, or `nothing`, and `reason(key, line, method)` the
reason that somebody gave for this line.
"""
function record_text(kind::Symbol, id::Int, types::Type, types_text::String, m::Method, exs::Vector{Any}, table;
                     old=(key -> nothing), reason=((key, line, method) -> TODO))
    io = IOBuffer()
    place = "mod = $(repr(nameof(m.module))), name = $(repr(m.name)), file = $(repr(BC.record_file(m))), line = $(Int(m.line))"
    val(key, default) = something(old(key), default)
    print(io, kind, "(id = ", id, ", stage = ", val(:stage, "1"), ", ", place, ",\n      types = ", types_text)
    if kind === :maker
        print(io, ",\n      makes = ", val(:makes, ":TODO"), ",\n      invariant = ", val(:invariant, repr(TODO)), ",\n      fp = ", hex(BC.fingerprint(m)))
        print(io, ",\n      by = \"\", second = \"\")\n")
        return String(take!(io)), Method[], Tuple{Method,Symbol,String}[]
    end
    from = IdDict{Method,Method}()
    below, open = walk(m, exs, table; from)
    foreach(b -> readable(b, m, from), below)
    needs = Method[b for b in below if BC.record_not_plain(b) && !covered(table, b)]
    for need in table.needs
        need.method in below && !(need.method in needs) && push!(needs, need.method)
    end
    wants = BC.record_wants(m, below, needs)
    # Which method a line is about, from the way in which `record_wants` puts them together
    function lines(key::Symbol, f)
        out = String[]
        for x in Method[m; needs], s in f(x)
            line = x === m ? s : string(BC.record_prefix(x), s)
            push!(out, string(repr(line), " => ", repr(reason(key, line, x))))
        end
        return out
    end
    print(io, ",\n      lowering = ", val(:lowering, ":TODO"), ", modes = ", val(:modes, "(:TODO,)"), ", ret = ", val(:ret, ":TODO"), ", premises = ", val(:premises, "()"))
    for key in (:claim, :visible, :after_throw)
        print(io, ",\n      ", key, " = ", val(key, repr(TODO)))
    end
    list(io, :unsafe, lines(:unsafe, BC.record_unsafe))
    list(io, :promises, lines(:promises, BC.record_promises))
    list(io, :needs, String[string(repr(BC.record_key(n)), " => ", repr(reason(:needs, BC.record_key(n), n))) for n in needs])
    list(io, :foreign, pairs_text(wants.foreign, x -> reason(:foreign, x, nothing)))
    print(io, ",\n      inv = ", val(:inv, "()"), ",\n      fp = ", hex(BC.fingerprint(m)))
    list(io, :below, String[string(repr(BC.record_key(b)), " => ", hex(BC.fingerprint(b))) for b in below])
    list(io, :env, String[string(repr(p.first), " => ", hex(p.second)) for p in wants.env])
    print(io, ",\n      by = \"\", second = \"\")\n")
    return String(take!(io)), below, open
end

################
# The commands #
################

struct Source
    path::String
    text::String
    records::Vector{Any}
    spans::Vector{UnitRange{Int}}   # where each of them is in the text
end

function Source(path::String)
    text = read(path, String)
    spans, pos = UnitRange{Int}[], 1
    while true
        blank = match(r"\G(?:\s+|#[^\n]*)*", text, pos)
        pos += ncodeunits(blank.match)
        pos > ncodeunits(text) && break
        _, next = Meta.parse(text, pos)
        stop = prevind(text, next)
        while isspace(text[stop])
            stop = prevind(text, stop)
        end
        push!(spans, pos:stop)
        pos = next
    end
    records = BC.read_records(path)
    length(records) == length(spans) || error("$path: found $(length(spans)) records, but read $(length(records))")
    return Source(path, text, records, spans)
end

function table_of(src::Source)
    why = Any[]
    return BC.row_table(src.records, Base.get_world_counter(), why), why
end

id_of(r) = r.kind === :needs ? 0 : r.args[:id]
function find_record(src::Source, id::Int)
    is = findall(r -> id_of(r) == id, src.records)
    length(is) == 1 || error("$(length(is)) records have the id $id")
    return only(is)
end

# The method that a record means, also if its code has changed
function method_of(r)
    types = BC.record_types(r)
    x = BC.RecordIndex(Base.get_world_counter())
    ms = BC.record_candidates(x, (BC.record_get(r, k) for k in (:mod, :name, :file))..., types)
    length(ms) == 1 && return only(ms), types
    ms = filter(m -> BC.fingerprint(m) === BC.record_get(r, :fp), ms)
    length(ms) == 1 || error("there is not exactly one method for this record")
    return only(ms), types
end

# The first problem of a complete record that only this tool sees: `below` does not have everything that the examples reach. Not wrong, but the checker will refuse
function missing_below(row, given::Vector{Any}, table)
    m, exs = method_for(row.types, given)
    m === row.method || return "dispatch finds another method: $m"
    below, open = walk(m, exs, table)
    for b in below
        b in row.below || return "`below` does not have `$(BC.record_key(b))`"
    end
    for (x, what, text) in open
        return "the checker cannot follow the call `$text` in $(BC.record_key(x)), so it will refuse each use of this record"
    end
    return ""
end

function report(io::IO, src::Source, all::Bool)
    table, why = table_of(src)
    bad = length(why)
    for (id, reason) in why
        println(io, "record ", id, " makes no row: ", reason)
    end
    for r in src.records
        id = id_of(r)
        row = findfirst(x -> x.id == id, table.rows)
        problem = ""
        if row !== nothing
            problem = try
                missing_below(table.rows[row], Any[], table)
            catch e
                e isa ErrorException || rethrow()
                e.msg
            end
        end
        if !isempty(problem)
            println(io, "record ", id, ": ", problem)
            bad += 1
        elseif all && !any(p -> p.first == id, why)
            println(io, r.kind, " ", id, " ", r.args[:name], " ", r.args[:types], id == 0 ? "" : string(", read by ", r.args[:by], " and ", r.args[:second]))
        end
    end
    println(io, length(src.records), " records, ", length(table.rows), " rows, ", length(table.makers), " makers, ", bad, " problems")
    return bad
end

function show_code(io::IO, src::Source, id::Int)
    r = src.records[find_record(src, id)]
    m, types = method_of(r)
    println(io, r.kind, " ", id, " for ", types)
    BC.fingerprint(m) === BC.record_get(r, :fp) || println(io, "THE CODE HAS CHANGED since this record was made")
    x = BC.RecordIndex(Base.get_world_counter())
    needs, below = Method[], Method[]
    if r.kind === :audit
        for (keys, out) in ((String[p.first for p in BC.record_hashes(r, :below)], below), (String[p.first for p in BC.record_get(r, :needs)], needs)), key in keys
            b = try; BC.record_find(x, key); catch e; e isa ErrorException || rethrow(); println(io, "MISSING: ", e.msg); continue; end
            push!(out, b)
        end
    end
    for b in Method[m; needs; Method[b for b in below if !(b in needs)]]
        println(io, "\n", b === m ? "method " : b in needs ? "needs a reason: " : "also reached: ", BC.record_key(b), "\n  ", b.file, ":", b.line)
        println(io, Base.uncompressed_ir(b))
        for s in BC.record_unsafe(b)
            println(io, "  unsafe:   ", s)
        end
        for s in BC.record_promises(b)
            println(io, "  promises: ", s)
        end
        for s in BC.record_foreign(b)
            println(io, "  foreign:  ", s)
        end
    end
end

# The text of one record as it should be now. What was written about code that has changed is marked, so that the loader refuses it until somebody looks at it
function renewed(src::Source, id::Int, given::Vector{Any})
    r = src.records[find_record(src, id)]
    r.kind === :needs && error("nothing to renew")
    table, _ = table_of(src)
    m, types = method_of(r)
    _, exs = method_for(types, given)
    same = Base.IdSet{Method}()
    BC.fingerprint(m) === BC.record_get(r, :fp) && push!(same, m)
    old_below = r.kind === :audit ? BC.record_hashes(r, :below) : Pair{String,UInt64}[]
    changed = isempty(same)
    was(s::String) = startswith(s, TODO) ? s : string(TODO, " (the code has changed) ", s)
    function old(key::Symbol)
        ex = get(r.args, key, nothing)
        ex === nothing && return nothing
        key in (:claim, :visible, :after_throw, :invariant) && changed && return repr(was(ex::String))
        return ex isa String ? repr(ex) : ex isa Expr || ex isa QuoteNode ? source_text(ex) : string(ex)
    end
    function reason(key::Symbol, line::String, x::Union{Method,Nothing})
        for p in BC.record_get(r, key)
            p.first == line || continue
            x === nothing && return p.second
            ok = x === m ? !changed : any(q -> q.first == BC.record_key(x) && q.second === BC.fingerprint(x), old_below)
            return ok ? p.second : was(p.second)
        end
        return TODO
    end
    text, below, open = record_text(r.kind, id, types, source_text(r.args[:types]), m, exs, table; old, reason)
    gone = setdiff(String[p.first for p in old_below], String[BC.record_key(b) for b in below])
    return text, gone, open
end

source_text(x) = (s = string(x isa QuoteNode && x.value isa Symbol ? repr(x.value) : x); Meta.parse(s) == x || error("cannot write `$x`"); s)

function renew(io::IO, src::Source, id::Int, given::Vector{Any})
    text, gone, open = renewed(src, id, given)
    span = src.spans[find_record(src, id)]
    new = string(src.text[1:prevind(src.text, first(span))], chomp(text), src.text[nextind(src.text, last(span)):end])
    write(src.path, new)
    println(io, "record ", id, " is written again. It makes no row until each TODO is replaced, and `by` and `second` have read it.")
    foreach(x -> println(io, "  not reached any more, or not by the examples: ", x), gone)
    foreach(x -> println(io, "  a call that cannot be followed, in ", BC.record_key(x[1]), ": ", x[3]), open)
end

const USAGE = "usage: audit.jl [--file=PATH] [--example=TYPES]... list | check | code ID | new audit|maker ID TYPES | renew ID"

function main(io::IO, args::Vector{String})
    opts, words = filter(startswith("--"), args), filter(!startswith("--"), args)
    path, given = joinpath(TREE, "base", "borrowck_audit.jl"), Any[]
    for o in opts
        if startswith(o, "--file=")
            path = o[8:end]
        elseif startswith(o, "--example=")
            push!(given, BC.record_eval_type(Meta.parse(o[11:end])))
        else
            error("unknown option $o\n", USAGE)
        end
    end
    number(s) = something(tryparse(Int, s), 0) > 0 ? parse(Int, s) : error("`$s` is not the id of one record\n", USAGE)
    src = Source(path)
    if words == ["list"] || words == ["check"]
        bad = report(io, src, words == ["list"])
        return words == ["check"] && bad > 0 ? 1 : 0
    elseif length(words) == 2 && words[1] == "code"
        show_code(io, src, number(words[2]))
    elseif length(words) == 2 && words[1] == "renew"
        renew(io, src, number(words[2]), given)
    elseif length(words) == 4 && words[1] == "new" && words[2] in ("audit", "maker")
        id = number(words[3])
        any(r -> id_of(r) == id, src.records) && error("there is a record with the id $id")
        types = BC.record_eval_type(Meta.parse(words[4]))
        m, exs = method_for(types, given)
        table, _ = table_of(src)
        text, _, open = record_text(Symbol(words[2]), id, types, words[4], m, exs, table)
        print(io, text)
        foreach(x -> println(io, "# a call that cannot be followed, in ", BC.record_key(x[1]), ": ", x[3]), open)
    else
        error(USAGE)
    end
    return 0
end

end # module BorrowAudit

if abspath(PROGRAM_FILE) == @__FILE__
    exit(invokelatest(BorrowAudit.main, stdout, ARGS))
end

# The rows and makers of stage 1 as test data, to run the kernel before the audited records exist. **Not an audit**: nobody has
# shown the claims. `below`, `needs`, `foreign` and `listed` are what two walks find for the examples given here, so everything that they find is allowed.

using .BorrowCoreTest: C

const ARRAY12 = Union{Array{T,1},Array{T,2}} where T
vect_types() = Union{(Tuple{typeof(Base.vect),Vararg{T,n}} where T for n in 1:16)...}

struct SampleValue; x::Int; end
mutable struct SampleObject; x::Int; end

# Row 9 also has `OneTo{Int}`, which is not in the plan: it is the same method, and `pairs(v)` calls it. Without this, `s_some` is
# refused, as a row that does not fit is a refusal.
#
# id, function, file, types, lowering, modes, result, premises, examples of argument types (the first one finds the method)
rows1_list() = Any[
    (1, size, "essentials.jl", Tuple{typeof(size),ARRAY12}, :L_READ, (:borrow,), :static, (),
        [Tuple{Vector{Int}}, Tuple{Matrix{Int}}, Tuple{Vector{Any}}]),
    (2, length, "essentials.jl", Tuple{typeof(length),Array{T,1}} where T, :L_READ, (:borrow,), :static, (), [Tuple{Vector{Int}}, Tuple{Vector{Any}}]),
    (3, getindex, "essentials.jl", Tuple{typeof(getindex),ARRAY12,Int}, :L_CALL, (:borrow, :value), 1, (),
        [Tuple{Vector{Int},Int}, Tuple{Matrix{Int},Int}, Tuple{Vector{SampleObject},Int}]),
    (4, getindex, "array.jl", Tuple{typeof(getindex),Array{T,2},Int,Int} where T, :L_CALL, (:borrow, :value, :value), 1, (),
        [Tuple{Matrix{Int},Int,Int}, Tuple{Matrix{SampleObject},Int,Int}]),
    (5, Base._setindex!, "array.jl", Union{Tuple{typeof(Base._setindex!),Array{T,1},T,Int} where T, Tuple{typeof(Base._setindex!),Array{T,2},T,Int} where T},
        :L_CALL, (:mut, :into1, :value), 1, (), [Tuple{Vector{Int},Int,Int}, Tuple{Matrix{Int},Int,Int}, Tuple{Vector{SampleObject},SampleObject,Int}]),
    (6, Base._setindex!, "array.jl", Tuple{typeof(Base._setindex!),Array{T,2},T,Int,Int} where T, :L_CALL, (:mut, :into1, :value, :value), 1, (),
        [Tuple{Matrix{Int},Int,Int,Int}, Tuple{Matrix{SampleObject},SampleObject,Int,Int}]),
    (7, Vector{Int}, "boot.jl", Tuple{Type{Array{T,1}},UndefInitializer,Int} where T, :L_CALL, (:value, :value), :new, ((:P_ANY_BITS, 0),),
        [Tuple{UndefInitializer,Int}]),
    (8, Matrix{Int}, "boot.jl", Tuple{Type{Array{T,2}},UndefInitializer,Int,Int} where T, :L_CALL, (:value, :value, :value), :new, ((:P_ANY_BITS, 0),),
        [Tuple{UndefInitializer,Int,Int}]),
    (9, axes, "abstractarray.jl", Tuple{typeof(axes),Union{ARRAY12,Base.OneTo{Int}}}, :L_READ, (:borrow,), :static, (), [Tuple{Vector{Int}}, Tuple{Matrix{Int}}, Tuple{Base.OneTo{Int}}]),
    (10, eachindex, "abstractarray.jl", Tuple{typeof(eachindex),IndexLinear,ARRAY12}, :L_READ, (:value, :borrow), :static, (),
        [Tuple{IndexLinear,Vector{Int}}, Tuple{IndexLinear,Matrix{Int}}]),
    (11, Base.vect, "array.jl", vect_types(), :L_CALL, (:borrow,), 1, (),
        [Tuple{Int}, Tuple{Int,Int}, NTuple{16,Float64}, Tuple{SampleObject,SampleObject}, Tuple{Vector{Int},Vector{Int}}]),
    (12, iterate, "tuple.jl", Tuple{typeof(iterate),Tuple,Int}, :L_CALL, (:borrow, :value), 1, (), [Tuple{Tuple{Int,Int},Int}, Tuple{Tuple{SampleObject},Int}, Tuple{Tuple{},Int}]),
    (13, StepRange{Int,Int}, "range.jl", Tuple{Type{StepRange{Int,Int}},Int,Int,Int}, :L_CALL, (:value, :value, :value), :static, (), [Tuple{Int,Int,Int}]),
    (14, Core._typeof_captured_variable, "boot.jl", Tuple{typeof(Core._typeof_captured_variable),Any}, :L_READ, (:borrow,), :static, (), [Tuple{Int}, Tuple{Vector{Int}}, Tuple{Type{Int}}]),
    (15, rethrow, "error.jl", Tuple{typeof(rethrow)}, :L_CALL, (), :none, ((:P_IN_HANDLER, 0),), [Tuple{}]),
    (16, Base.move, "borrowck.jl", Tuple{typeof(Base.move),Any}, :L_MOVE, (:move,), :new, (), [Tuple{Vector{Int}}, Tuple{Int}]),
    (17, Base.drop!, "borrowck.jl", Tuple{typeof(Base.drop!),Any}, :L_RELEASE, (:move,), :none, (), [Tuple{Vector{Int}}, Tuple{Int}]),
    (18, Base.borrow, "borrowck.jl", Tuple{typeof(Base.borrow),Any}, :L_CALL, (:borrow,), 1, (), [Tuple{Vector{Int}}, Tuple{Int}]),
    (19, Base.borrow_mut, "borrowck.jl", Tuple{typeof(Base.borrow_mut),Any}, :L_CALL, (:borrow,), 1, (), [Tuple{Vector{Int}}, Tuple{Int}]),
    (20, Base._borrowck_guard, "borrowck.jl", Tuple{typeof(Base._borrowck_guard)}, :L_CALL, (), :none, (), [Tuple{}]),
    (21, Base._borrowck_unchecked, "borrowck.jl", Tuple{typeof(Base._borrowck_unchecked)}, :L_CALL, (), :none, (), [Tuple{}]),
]

# id, function, file, types, an owner of the `TypeName`, examples, invariant
makers1_list() = Any[
    (31, UnitRange{Int}, "range.jl", Tuple{Type{UnitRange{Int}},Int,Int}, UnitRange, Tuple{Int,Int}, "stop >= start - 1, or as `unitrange_last` makes it"),
    (32, Pair, "boot.jl", Tuple{Type{Pair},Any,Any}, Pair, Tuple{Int,Int}, "none"),
    (33, Pair{Int,Int}, "Base.jl", Tuple{Type{Pair{A,B}},Any,Any} where {A,B}, Pair, Tuple{Int,Int}, "none"),
    (34, Base.Iterators._pairs_elt, "iterators.jl", Tuple{typeof(Base.Iterators._pairs_elt),Vararg{Any}}, Pair,
        Tuple{Base.Pairs{Int,Int,Base.OneTo{Int},Vector{Int}},Int}, "none"),
    (35, NamedTuple{(:a,)}, "boot.jl", Tuple{Type{NamedTuple{names}},Tuple} where names, NamedTuple, Tuple{Tuple{Int}}, "none"),
    (36, NamedTuple{(:a,),Tuple{Int}}, "boot.jl", Tuple{Type{NT},Tuple} where NT<:NamedTuple, NamedTuple, Tuple{Tuple{Int}}, "none"),
    (37, Complex, "complex.jl", Union{(Tuple{Type{Complex},T,T} for T in (Float16, Float32, Float64, Int))...}, Complex, Tuple{Float64,Float64}, "none"),
    (38, Base.RefValue{Int}, "refvalue.jl", Tuple{Type{Base.RefValue{T}},Any} where T, Base.RefValue, Tuple{Int}, "none"),
    (39, Base.Iterators.Enumerate, "iterators.jl", Tuple{Type{Base.Iterators.Enumerate},Any,Int}, Base.Iterators.Enumerate, Tuple{Vector{Int},Int}, "none"),
    (40, Base.Iterators.Zip, "iterators.jl", Tuple{Type{Base.Iterators.Zip},Tuple}, Base.Iterators.Zip, Tuple{Tuple{Vector{Int}}}, "none"),
    (41, LinearIndices, "indices.jl", Tuple{Type{LinearIndices},Tuple{Base.OneTo{Int}}}, LinearIndices, Tuple{Tuple{Base.OneTo{Int}}}, "the axes are proper"),
    (42, Base.Pairs{Symbol}, "essentials.jl", Tuple{Type{Base.Pairs{Symbol}},NamedTuple,Nothing}, Base.Pairs, Tuple{@NamedTuple{},Nothing}, "none"),
    (43, Base.Pairs, "essentials.jl", Tuple{Type{Base.Pairs},Array{T,1},LinearIndices{1,Tuple{Base.OneTo{Int}}}} where T, Base.Pairs,
        Tuple{Vector{Int},LinearIndices{1,Tuple{Base.OneTo{Int}}}}, "the indices are proper"),
    (44, ArgumentError, "boot.jl", Tuple{Type{ArgumentError},Any}, ArgumentError, Tuple{String}, "none"),
    (45, ErrorException, "boot.jl", Tuple{Type{ErrorException},Any}, ErrorException, Tuple{String}, "none"),
    (46, DomainError, "boot.jl", Tuple{Type{DomainError},Any,Any}, DomainError, Tuple{Int,String}, "none"),
    (47, InexactError, "boot.jl", Tuple{Type{InexactError},Symbol,Vararg{Any}}, InexactError, Tuple{Symbol,Type{Int},Float64}, "none"),
    (48, BoundsError, "boot.jl", Tuple{Type{BoundsError},Any,Any}, BoundsError, Tuple{Vector{Int},Int}, "none; keeps its arguments"),
]

function find1(@nospecialize(f), file::String, @nospecialize(ts))
    m = which(f, ts)
    basename(string(m.file)) == file || error("rows1.jl: `$f` for $ts is at $(m.file):$(m.line), not in $file")
    return m
end

# All methods that these instances can reach, and the C functions
function reached(BC::Module, mis::Vector{Any})
    interp = BC.KernelInterpreter(Base.get_world_counter())
    methods_, foreign, seen, todo = Method[], Tuple{String,Bool}[], IdSet{Any}(), copy(mis)
    while !isempty(todo)
        mi = pop!(todo)::Core.MethodInstance
        mi in seen && continue
        push!(seen, mi)
        mi in mis || mi.def in methods_ || push!(methods_, mi.def)
        isdefined(mi.def, :source) && mi.def.source !== nothing || continue
        ir = BC.infer_ir(interp, BC.FnKey(mi))
        ir === nothing && continue
        for i in 1:length(ir.stmts)
            s = ir.stmts[i][:stmt]
            if Meta.isexpr(s, :foreigncall)
                name = string(s.args[1])
                any(x -> x[1] == name, foreign) || push!(foreign, (name, false))
            end
            Meta.isexpr(s, :call) || continue
            ts = Any[C.widenconst(C.argextype(a, ir)) for a in s.args]
            if C.singleton_type(C.argextype(s.args[1], ir)) === Core._apply_iterate
                all(t -> t isa DataType && t.name === Tuple.name && !any(Base.isvarargtype, t.parameters), ts[4:end]) || continue
                ts = Any[ts[3]; (collect(Any, t.parameters) for t in ts[4:end])...]
            end
            ts[1] <: Core.Builtin && continue
            cases = Any[Any[]]
            for t in ts
                cases = Any[Any[c...; u] for c in cases for u in C.uniontypes(t)]
            end
            for c in cases
                any(t -> t === Union{}, c) && continue
                r = C.findall(Tuple{c...}, C.method_table(interp); limit=4)
                r === nothing && continue
                for match in r
                    push!(todo, C.specialize_method(match))
                end
            end
        end
    end
    return methods_, foreign
end

"""
    reached_by_dispatch(instances, below)

What the kernel's `closed` finds for these instances: all methods, C functions and calls that cannot be followed. `reached` misses some,
as it takes exactly one type for the type of a type that is known, where dispatch has all equal ones. `below` is the start of the list
"""
function reached_by_dispatch(instances::Vector{Any}, start::Vector{Method})
    BC = BorrowCoreTest.CORE[]
    interp = BC.KernelInterpreter(Base.get_world_counter())
    below, foreign, listed = copy(start), Tuple{String,Bool}[], Tuple{Method,Symbol}[]
    todo = copy(instances)
    list(mi, what) = (mi.def, what) in listed || push!(listed, (mi.def, what))
    done = 0
    while done < length(todo)
        mi = todo[done += 1]
        ir = BC.infer_ir(interp, BC.FnKey(mi))
        ir === nothing && error("no code for ", mi)
        for i in 1:length(ir.stmts)
            s = ir.stmts[i][:stmt]
            Meta.isexpr(s, :foreigncall) && push!(foreign, (string(s.args[1]), false))
            Meta.isexpr(s, :call) || continue
            ops = BC.call_operands(ir, s)
            ops === nothing && (list(mi, :_apply_iterate); continue)
            C.singleton_type(ops[1].type) isa Core.Builtin && continue
            cases = BC.split_cases(Any[BC.dispatch_type(o.type) for o in ops])
            cases === nothing && (list(mi, :dynamic); continue)
            for types in cases
                BC.all_concrete(types) || (list(mi, :dynamic); continue)
                found = C.findall(Tuple{types...}, C.method_table(interp); limit=1)
                found !== nothing && length(found.matches) == 1 && found.matches[1].fully_covers || (list(mi, :dynamic); continue)
                match = found.matches[1]
                match.method in below || push!(below, match.method)
                next = C.specialize_method(match)
                next in todo || push!(todo, next)
            end
        end
    end
    return below, unique!(foreign), listed
end

const STAGE1_TABLES = IdDict{Module,Any}()
function make_stage1_table(BC::Module)
    world = Base.get_world_counter()
    rows, makers = BC.Row[], BC.Maker[]
    for (id, f, file, types, lowering, modes, ret, premises, examples) in rows1_list()
        m = find1(f, file, first(examples))
        mis = Any[C.specialize_method(C._findsup(Base.signature_type(f, e), nothing, world)[1]) for e in examples]
        all(mi -> mi.def === m && mi.specTypes <: types, mis) || error("rows1.jl: an example of row $id does not fit")
        below, foreign = reached(BC, mis)
        below, foreign2, listed = reached_by_dispatch(mis, below)
        foreign = unique!(vcat(foreign, foreign2))
        ps = Tuple{UInt8,Int}[(getglobal(BC, p), i) for (p, i) in premises]
        r = BC.mkrow(id, m, types, getglobal(BC, lowering), modes, ret; premises=ps, below, foreign, listed)
        push!(rows, r)
    end
    # The auditor has to show the premises of the rows below. (`vect` writes all elements before anybody sees the array)
    for r in rows, m in r.below
        any(q -> q.method === m && !isempty(q.premises), rows) && push!(r.needs, m)
    end
    for (id, f, file, types, owner, example, invariant) in makers1_list()
        m = find1(f, file, example)
        push!(makers, BC.Maker(id, m, types, Base.unwrap_unionall(owner).name, invariant))
    end
    return BC.RowTable(rows, makers, BC.Need[])
end

"The rows and makers of stage 1 for the module of the core that was loaded last"
stage1_table() = (BC = BorrowCoreTest.CORE[]; get!(() -> invokelatest(make_stage1_table, BC), STAGE1_TABLES, BC))

# `core_table()` is what programs are checked with: the audited records in base/borrowck_audit.jl. `--table=rows1`, or `BORROWCK_CORE_TABLE=rows1` in the environment, takes
# the test data instead, and `--table=PATH` another file of records. The environment is how the processes of jobs.jl get it.
for a in ARGS
    startswith(a, "--table=") && (ENV["BORROWCK_CORE_TABLE"] = a[9:end])
end
table_name() = get(ENV, "BORROWCK_CORE_TABLE", "audit")
const CORE_TABLES = IdDict{Module,Any}()
function make_core_table(BC::Module)
    name, why = table_name(), Any[]
    path = name == "audit" ? joinpath(BorrowCoreTest.TREE, "base", "borrowck_audit.jl") : abspath(name)
    table = BC.row_table(BC.read_records(path), Base.get_world_counter(), why)
    isempty(why) || error("records without a row in $path:\n", join(why, "\n"))
    isempty(table.rows) && error("no records in $path")
    return table
end
"The rows and makers that programs are checked with, for the module of the core that was loaded last"
core_table() = table_name() == "rows1" ? stage1_table() : (BC = BorrowCoreTest.CORE[]; get!(() -> invokelatest(make_core_table, BC), CORE_TABLES, BC))

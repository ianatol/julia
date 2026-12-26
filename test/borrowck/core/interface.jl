# The helpers in interface.jl, and the core as a module
using Test

@testset "interface" begin
    BC = BorrowCoreTest.CORE[]
    # f(a, t...) and unions
    fn = small_fn(Any[Expr(:call, Core._apply_iterate, iterate, Core.Argument(2), Core.Argument(3), QuoteNode((1, :a)))], Any[Any];
                  argtypes=Any[Nothing, typeof(max), Core.PartialStruct(C.fallback_lattice, Tuple{Any,Int}, Any[Core.Const(Int), Int])])
    ops = BC.call_operands(fn.ir, fn.ir.stmts[1][:stmt])
    @test [o.elt for o in ops] == [0, 1, 2, 1, 2]
    @test Any[o.type for o in ops] == Any[typeof(max), Core.Const(Int), Int, Core.Const(1), Core.Const(:a)]
    @test Any[BC.dispatch_type(o.type) for o in ops] == Any[typeof(max), Core.TypeEgal{Int}, Int, Int, Symbol]
    for t in (Vector{Int}, Tuple{Vararg{Int}}, Tuple, Any), it in (iterate, first)
        fn = small_fn(Any[Expr(:call, Core._apply_iterate, it, Core.Argument(2), Core.Argument(3))], Any[Any]; argtypes=Any[Nothing, typeof(max), t])
        @test BC.call_operands(fn.ir, fn.ir.stmts[1][:stmt]) === nothing
    end
    @test BC.split_cases(Any[Int, Union{Int8,Int16}, Union{Nothing,Char}]) ==
        [Any[Int, a, b] for a in C.uniontypes(Union{Int8,Int16}) for b in C.uniontypes(Union{Nothing,Char})]
    @test length(BC.split_cases(Any[Union{Int8,Int16} for _ in 1:4])) == 16
    @test BC.split_cases(Any[Union{Int8,Int16} for _ in 1:5]) === nothing
    # refusals
    @test BC.refusal(1, :form).phrase === :form
    @test BC.refusal(1, :no_such_phrase).phrase === :internal
    @test BC.report_rule(BC.refusal(1, :bounds)) === :bounds && BC.report_rule(BC.refusal(1, :solution)) === :unsupported
    # keys
    mi = BorrowCoreTest.dummy_key(BC).mi
    @test BC.FnKey(mi, ((2, :a), (3, :b))) === BC.FnKey(mi, ((2, :a), (3, :b)))
    @test_throws ArgumentError BC.FnKey(mi, ((3, :a), (2, :b)))
    @test_throws TypeError BC.FnKey(mi, ((3, 1),))
    # tables
    m = which(getindex, (Vector{Int}, Int))
    row(id, T; ret=1, modes=(:borrow, :value)) = BC.mkrow(id, m, Tuple{typeof(getindex),Vector{T},Int}, BC.L_CALL, modes, ret)
    r = row(1, Int)
    @test (r.modes, r.groups, r.ret) == ([BC.MODE_VALUE, BC.MODE_B, BC.MODE_VALUE], [0, 2, 0], 2)
    @test (BC.row_mode(r, 7), BC.row_group(r, 7)) == (BC.MODE_VALUE, 0)
    @test BC.RowTable([r, row(2, Char)], BC.Maker[], BC.Need[]) isa BC.RowTable
    @test_throws ArgumentError BC.RowTable([r, row(1, Char)], BC.Maker[], BC.Need[])
    @test_throws ArgumentError BC.RowTable([r, row(2, Int)], BC.Maker[], BC.Need[])
    @test_throws ArgumentError row(1, Int; ret=2)
    @test_throws ArgumentError row(1, Int; modes=(:value, :into1))
    @test_throws ArgumentError row(1, Int; modes=(:whatever, :value))
    # kinds
    for (T, k) in ((Int, :K_PLAIN), (Tuple{Int,Char}, :K_PLAIN), (String, :K_SHARED), (Type{Int}, :K_SHARED), (typeof(sin), :K_SHARED), (Pair{String,Int}, :K_SHARED),
                   (Union{Nothing,String}, :K_SHARED), (Vector{Int}, :K_TRACKED), (Any, :K_TRACKED), (Task, :K_TRACKED), (Ptr{Int}, :K_TRACKED), (Base.Threads.Atomic{Int}, :K_TRACKED),
                   (Tuple{Vector{Int}}, :K_TRACKED), (Union{Nothing,Vector{Int}}, :K_TRACKED), (Memory{Int}, :K_TRACKED), (Base.RefValue{Int}, :K_TRACKED))
        @test BC.kind(T) === getglobal(BC, k)
    end
end

# The table is used as it is passed in
@testset "an empty program" begin
    BC = BorrowCoreTest.CORE[]
    r = run_check(BorrowCoreTest._dummy, Tuple{}, stage1_table())
    @test r.status !== :error && r.ledger.table === stage1_table()
    @test length(r.ledger.order) == 1 && r.ledger.order[1].key === r.ledger.entry
end

# All names in the core are defined, and no closure has a box
function check_module(BC::Module)
    bad = String[]
    function visit(ci::Core.CodeInfo, where)
        for s in ci.code
            walk(s, where)
        end
    end
    function walk(@nospecialize(s), where)
        if s isa GlobalRef
            isdefined(s.mod, s.name) || push!(bad, "$where: `$(s.name)` is not defined")
        elseif s isa Expr
            s.head === :new && !isempty(s.args) && s.args[1] == GlobalRef(Core, :Box) && push!(bad, "$where: a boxed variable")
            s.head === :call && s.args[1] == GlobalRef(Core, :Box) && push!(bad, "$where: a boxed variable")
            foreach(a -> walk(a, where), s.args)
        elseif s isa Core.ReturnNode
            isdefined(s, :val) && walk(s.val, where)
        elseif s isa Core.GotoIfNot
            walk(s.cond, where)
        elseif s isa Core.CodeInfo
            visit(s, where)
        end
    end
    n = 0
    Base.visit(Core.methodtable) do m
        if m isa Method && m.module === BC && isdefined(m, :source) && m.source !== nothing
            n += 1
            visit(Base.uncompressed_ir(m), "$(m.name) $(basename(string(m.file))):$(m.line)")
        end
        true
    end
    return bad, n
end
@testset "the module" begin
    bad, n = check_module(BorrowCoreTest.CORE[])
    @test bad == String[]
    @test n > 40
end

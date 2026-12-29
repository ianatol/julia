# The functions of the accounting audit by themselves, for what no ledger in account.jl has. That file includes this one. Most of these lines are here because
# mutants.jl had found a change that nothing noticed
module Parts
mutable struct Frozen; const a::Int; const b::String; end
mutable struct FrozenVector; const v::Vector{Int}; end
struct Any1; x::Any; end
struct Undefined; x::Any; Undefined() = new(); end
struct Liar; end     # says that it is everything
Base.:(==)(::Liar, ::Type) = true
Base.:(==)(::Type, ::Liar) = true
wrap(n) = n == 0 ? 1 : Any1(wrap(n - 1))
Base.@ccallable parts_from_c()::Cint = Cint(0)
@inline inbounds(v::Vector{Int}) = @inbounds v[1]
Base.@assume_effects :total promised(x::Int) = x
plain1(x::Int) = x + 1
plain2(x::Int) = x + 1
plain3(x::Int) = x + 1
plain4(x::Int) = x + 1
plain5(x::Int) = x + 1
branch(c::Bool, v::Vector{Int}) = (c ? v[1] : 2) + 1
end
const PA = Parts

@testset "account: kinds, by hand" begin
    BC = BorrowCoreTest.CORE[]
    @test BC.account_tracked(Vararg{Int}) && BC.account_tracked(TypeVar(:T))
    @test !BC.account_tracked(PA.Frozen) && BC.account_tracked(PA.FrozenVector)
    # `Union` sorts its types, so both have to be tried
    us = Any[Union{VI,Int}, Union{VI,Nothing}, Union{VI,String}, Union{AP.Obj,Nothing}, Union{AP.Obj,Float64}, Union{Base.RefValue{Int},Symbol}]
    @test all(BC.account_tracked, us)
    @test any(u -> BC.account_tracked(u.a) && !BC.account_tracked(u.b), us) && any(u -> !BC.account_tracked(u.a) && BC.account_tracked(u.b), us)
    @test !BC.account_tracked(Union{Int,String})
    @test all(BC.account_whole, us) && BC.account_whole(Int) && BC.account_whole(VI) && !BC.account_whole(AP.Im) && !BC.account_whole(Any) && !BC.account_whole(Vector)
    ws = Any[Union{AP.Im,Nothing}, Union{AP.Im,VI}, Union{AP.Im,Int}, Union{Tuple{VI},AP.Obj}, Union{Tuple{VI},Missing}, Union{Tuple{VI},Float64}]
    @test !any(BC.account_whole, ws)
    @test any(u -> !BC.account_whole(u.a) && BC.account_whole(u.b), ws) && any(u -> BC.account_whole(u.a) && !BC.account_whole(u.b), ws)
    # values that inference found
    @test BC.account_changing_value(BP.Obj(1)) && BC.account_changing_value(C_NULL) && BC.account_changing_value(PA.Any1(BP.Obj(1)))
    @test !BC.account_changing_value(PA.wrap(3)) && BC.account_changing_value(PA.wrap(20)) && !BC.account_changing_value(PA.Undefined())
    # which code is that of Julia itself
    @test BC.account_in_base(Base.Iterators) && BC.account_in_base(Core) && BC.account_in_base(BC) && !BC.account_in_base(Main) && !BC.account_in_base(PA) && !BC.account_in_base(Test)
    @test_throws ArgumentError BC.account_freeze!()
    @test length(BC.ACCOUNT_METHODS) > 10000 && all(m -> BC.account_in_base(m.module), BC.ACCOUNT_METHODS) && which(getindex, (VI, Int)) in BC.ACCOUNT_METHODS
end

@testset "account: promises of a source" begin
    BC = BorrowCoreTest.CORE[]
    promise(f) = BC.account_promise(only(methods(f)))
    @test promise(PA.plain1) == ""
    @test promise(PA.parts_from_c) == "it can be called from C"
    @test promise(PA.inbounds) == "it has `@inbounds`"
    @test promise(PA.promised) == "it has a promise about its effects"
    @test promise(BP.gen) == "it is generated"
    m = only(methods(PA.plain1)); m.source = nothing
    @test BC.account_promise(m) == "it has no source"
    m = only(methods(PA.plain2)); m.purity = 0x0001
    @test BC.account_effect_promise(m) == "it has a promise about its effects"
    m = only(methods(PA.plain3)); s = Base.uncompressed_ir(m); s.purity = 0x0001; m.source = s
    @test m.purity == 0 && BC.account_effect_promise(m) == "it has a promise about its effects"
    m = only(methods(PA.plain4)); s = Base.uncompressed_ir(m); pop!(s.ssaflags); m.source = s
    @test BC.account_effect_promise(m) == "its flags are not known"
    m = only(methods(PA.plain5)); s = Base.uncompressed_ir(m)
    for bit in 0:31
        flags = copy(s.ssaflags); s.ssaflags[end] |= UInt32(1) << bit; m.source = s
        @test (BC.account_effect_promise(m) != "") == (C.NUM_IR_FLAGS <= bit < C.NUM_IR_FLAGS + C.NUM_EFFECTS_OVERRIDES)
        copyto!(s.ssaflags, flags)
    end
end

@testset "account: the same code" begin
    BC = BorrowCoreTest.CORE[]
    key = BC.FnKey(instance(PA.branch, Tuple{Bool,VI}))
    ir = BC.infer_ir(BC.KernelInterpreter(Base.get_world_counter()), key)
    n = length(ir.stmts)
    @test length(ir.cfg.blocks) >= 3
    function other(change)
        b = copy(ir)
        change(b)
        return BC.account_compare(ir, b), BC.account_compare(b, ir)
    end
    @test other(identity) == (-1, -1)
    @test other(b -> b.argtypes[2] = Any) == (0, 0) && other(b -> push!(b.argtypes, Int)) == (0, 0)
    @test other(b -> C.insert_node!(b, 1, C.NewInstruction(nothing, Nothing))) == (0, 0)
    @test other(b -> push!(b.cfg.blocks, b.cfg.blocks[1])) == (0, 0)
    for f in (B -> C.BasicBlock(C.StmtRange(first(B.stmts) + 1, last(B.stmts)), B.preds, B.succs), B -> C.BasicBlock(C.StmtRange(first(B.stmts), last(B.stmts) + 1), B.preds, B.succs),
              B -> C.BasicBlock(B.stmts, [B.preds; 1], B.succs), B -> C.BasicBlock(B.stmts, B.preds, [B.succs; 1]))
        @test other(b -> b.cfg.blocks[2] = f(b.cfg.blocks[2])) == (0, 0)
    end
    for i in 1:n
        @test other(b -> b.stmts.stmt[i] = Core.SSAValue(77)) == (i, i)
        @test other(b -> b.stmts.type[i] = Core.Const(77)) == (i, i)
        @test other(b -> b.stmts.flag[i] |= C.IR_FLAG_INBOUNDS) == (i, i)
        @test other(b -> b.stmts.flag[i] ⊻= C.IR_FLAG_NOTHROW) == (-1, -1)     # what inference thinks about effects is not used
    end
    # more statements than those of the blocks
    b = copy(ir)
    b = C.IRCode(C.InstructionStream([b.stmts.stmt; nothing], [b.stmts.type; Nothing], [b.stmts.info; C.NoCallInfo()], [b.stmts.line; Int32[0, 0, 0]], [b.stmts.flag; UInt32(0)]),
                 b.cfg, b.debuginfo, b.argtypes, b.meta, b.sptypes)
    @test BC.account_compare(ir, b) == 0 && BC.account_compare(b, ir) == 0
    # statements. All in one list are different, and each of them is the same as when it is made again
    S, vals = Core.SSAValue, (xs...) -> collect(Any, xs)
    unassigned(k) = (v = Vector{Any}(undef, 2); v[k] = 1; v)
    make() = Any[S(1), S(2), Core.Argument(1), 1, 2, 1.0, "a", :a, QuoteNode(:a), QuoteNode(:b), QuoteNode(S(1)), Expr(:call, 1), Expr(:call, 2), Expr(:new, 1), Expr(:call), Expr(:call, 1, 2),
        Expr(:call, Expr(:call)), Core.PhiNode(Int32[1], vals(1)), Core.PhiNode(Int32[2], vals(1)), Core.PhiNode(Int32[1], vals(2)), Core.PhiNode(Int32[1, 2], unassigned(1)),
        Core.PhiNode(Int32[1, 2], unassigned(2)), Core.PhiNode(Int32[1, 2], vals(1, 1)), Core.PhiCNode(vals(1)), Core.PhiCNode(vals(2)), Core.PiNode(S(1), Int), Core.PiNode(S(2), Int),
        Core.PiNode(S(1), Any), Core.ReturnNode(), Core.ReturnNode(1), Core.ReturnNode(2), Core.UpsilonNode(), Core.UpsilonNode(1), Core.UpsilonNode(2), Core.GotoIfNot(S(1), 1),
        Core.GotoIfNot(S(2), 1), Core.GotoIfNot(S(1), 2), Core.GotoNode(1), Core.GotoNode(2), GlobalRef(Base, :a), GlobalRef(Core, :a), Int, Vector, Tuple{Vector}, nothing, BP.Obj(1), BP.S(),
        Core.ReturnNode(Expr(:a)), Core.ReturnNode(Expr(:b)), Core.UpsilonNode(Expr(:a)), Core.UpsilonNode(Expr(:b)), Core.GotoIfNot(Expr(:a), 1), Core.GotoIfNot(Expr(:b), 1), QuoteNode(Expr(:a)), QuoteNode(Expr(:b)), PA.Liar()]
    a, b = make(), make()
    for i in eachindex(a), j in eachindex(b)
        a[i] isa BP.Obj && b[j] isa BP.Obj && continue
        same = i == j && !(a[i] isa Union{Core.ReturnNode,Core.UpsilonNode} && !isdefined(a[i], :val) && a[i] !== b[j])
        @test BC.account_same(a[i], b[j]) == same
    end
    # another object of the program is not the same, and nobody asks `==`
    @test !BC.account_same(BP.Obj(1), BP.Obj(1))
    @test BC.account_same(Vector{T} where T, Vector{S} where S) && BC.account_same(Core.PiNode(1, Vector{T} where T), Core.PiNode(1, Vector{S} where S))
    @test BC.account_same(Tuple{Vector{T} where T}, Tuple{Vector{S} where S}) && !BC.account_same(Tuple{Vector{T} where T}, Vector)
    @test BC.account_same(Union{Vector{Int},Vector{T}} where T, Union{Vector{T},Vector{Int}} where T)
    # types of inference
    K = Core.Const
    @test BC.account_same_type(K(1), K(1)) && !BC.account_same_type(K(1), K(2)) && !BC.account_same_type(K(1), Int) && !BC.account_same_type(Int, K(1)) && !BC.account_same_type(Int, Any)
    @test BC.account_same_type(Tuple{Vector{T} where T}, Tuple{Vector{S} where S})
end

# One body with these statements. `walk_of` is a walk over an unrelated ledger, so only the functions that look at statements can be used with it
statements(stmts, types; argtypes...) = small_fn(collect(Any, stmts), collect(Any, types); argtypes...).ir
some_ledger() = make_ledger(MM.arg, Tuple{VI,Int})
walk_of(L=some_ledger()) = BorrowCoreTest.CORE[].AccountWalk(Base.get_world_counter(), L)
# the rules that `f(walk)` finds broken
broken(f, w=walk_of()) = (empty!(w.found); f(w); acodes(w.found))

@testset "account: constants" begin
    BC = BorrowCoreTest.CORE[]
    A, S, G, Q = Core.Argument, Core.SSAValue, GlobalRef, QuoteNode
    constants(stmt, T=Any, argtypes...) = (ir = statements((stmt,), (T,); argtypes=Any[argtypes...]); broken(w -> BC.account_constants!(w, ir, 1, stmt)))
    half(x) = (v = Vector{Any}(undef, 2); v[2] = x; v)
    # what these say is not a value
    @test constants(Expr(:meta, [1], Base)) == [] && constants(Expr(:code_coverage_effect, [1])) == [] && constants(Expr(:loopinfo, [1])) == []
    # each place of the others
    for x in ([1], G(BP, :VEC), G(BP, :counter), Base, Q(Base), G(Main, :Base))
        for s in (Expr(:new, x), Expr(:new, 1, x), Expr(:boundscheck, x), Expr(:throw_undef_if_not, :a, x), Core.PhiNode(Int32[1, 2], half(x)), Core.PhiCNode(half(x)), Core.PiNode(x, Any),
                  Core.ReturnNode(x), Core.UpsilonNode(x), Expr(:call, x), Expr(:call, typeof, x))
            @test constants(s) == ["A5"]
        end
        x isa GlobalRef || @test constants(x) == ["A5"]
    end
    @test constants(G(Main, :Base)) == [] && constants(G(BP, :VEC)) == ["A5"] && constants(Core.GotoIfNot(G(BP, :counter), 1)) == ["A5"] && constants(Core.GotoIfNot(Expr(:copyast), 1)) == ["A2"]
    @test constants(Expr(:throw_undef_if_not, :a, true)) == [] && constants(Core.PhiNode(Int32[1, 2], half(1))) == [] && constants(Core.PhiCNode(half(1))) == []
    @test constants(Core.ReturnNode()) == [] && constants(Core.UpsilonNode()) == [] && constants(Core.GotoNode(1)) == [] && constants(Core.EnterNode(1)) == []
    # operands
    @test [constants(x, Any, Int) for x in (S(0), S(1), S(2), S(3), A(0), A(1), A(2))] == [["A2"], [], [], ["A2"], ["A2"], [], ["A2"]]
    @test constants(Expr(:static_parameter, 1)) == [] && constants(Expr(:new, Expr(:static_parameter, 1), Expr(:boundscheck, true))) == [] && constants(Expr(:new, Expr(:call, 1))) == ["A2"]
    # a module, also as the value of another statement
    ir = statements((G(Main, :Base), 1, Base), (Core.Const(Base), Int, Module); argtypes=Any[Core.Const(Base), Core.Const(1), Module])
    is_module(x) = BC.account_is_module(ir, x)
    @test is_module(S(1)) && !is_module(S(2)) && !is_module(S(3)) && !is_module(S(0)) && !is_module(S(9))
    @test is_module(Base) && is_module(Q(Base)) && !is_module(1) && !is_module(Q(:Base)) && !is_module(A(2))
    @test is_module(G(Main, :Base)) && !is_module(G(BP, :DEEP_TEXT)) && !is_module(G(BP, :counter))
    # `M.x`
    named(xs...; head=:call) = BC.account_named_global(ir, Expr(head, xs...))
    @test named(getproperty, Base, Q(:x)) == G(Base, :x) && named(getglobal, Base, Q(:x)) == G(Base, :x) && named(getproperty, A(1), Q(:x)) == G(Base, :x)
    @test all(isnothing, (named(getproperty, Base, Q(:x); head=:new), named(getproperty, Base), named(getproperty, Base, Q(:x), 1), named(getfield, Base, Q(:x)), named(getproperty, A(3), Q(:x)),
                          named(getproperty, Base, S(2)), named(getproperty, Base, S(3)), named(getproperty, 1, Q(:x)), named(getproperty, Base, 1), named(getproperty, Base, Q("x"))))
end

@testset "account: forms" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, F = Core.Argument, Core.SSAValue, QuoteNode, BC.T_FORM
    key = BC.FnKey(instance(PA.plain2, Tuple{Int}))
    single(ts...) = broken(w -> BC.account_single!(w, 1, BC.Ticket[ts...], F))
    @test single(BC.Ticket(1, F)) == []
    @test all(==(["A2"]), (single(), single(BC.Ticket(1, F), BC.Ticket(1, F)), single(BC.Ticket(1, BC.T_BUILTIN)), single(BC.Ticket(1, 1, F, 0, nothing)), single(BC.Ticket(1, 0, F, 1, nothing)),
                           single(BC.Ticket(1, 0, F, 0, key))))
    function form(stmt, T=Any, argtypes...)
        fn = small_fn(Any[stmt], Any[T]; argtypes=Any[argtypes...])
        return broken(w -> BC.account_statement!(w, fn, fn.ir, 1, stmt, [BC.Ticket(1, F)]))
    end
    for s in (nothing, Core.GotoNode(1), Core.GotoIfNot(true, 1), Core.ReturnNode(1), Core.PhiNode(Int32[], Any[]), Core.PiNode(1, Int), Core.PhiCNode(Any[]), Core.UpsilonNode(1), S(1), A(1),
              GlobalRef(Base, :sin), Q(1), 1, 1.0, 'a', "a", Int, Vector, Expr(:meta), Expr(:meta, :inline), Expr(:boundscheck, true))
        @test form(s, Any, Int) == []
    end
    @test form(:a) == ["A2"] && form([1]) == ["A2"] && form(sin) == ["A2"] && form(Base) == ["A2"]
    P(xs...) = Expr(:static_parameter, xs...)
    # only `:meta` says something about effects
    @test form(Expr(:copyast, P(1)), Bool) == ["A2"] && form(Expr(:isdefined, P(1)), Bool) == []
    @test form(Expr(:meta, :purity)) == ["A8"] && form(Expr(:boundscheck, :purity)) == []
    ir = statements((), ())
    @test BC.account_parameter(ir, P(1)) && !any(x -> BC.account_parameter(ir, x), (P(0), P(2), P(), P(1, 1), P(1.0), P(0x01), P(:a), Expr(:call, 1), 1, nothing))
    # `new`
    row = first(some_ledger().table.makers)
    function new(stmt, t=BC.Ticket(1, F); maker=0, more=(), T=Any, argtypes=Any[], mi=nothing, w=walk_of())
        fn = small_fn(Any[stmt], Any[T]; argtypes)
        mi === nothing || (fn = BC.KFn(BC.FnKey(mi), 1, fn.ir))
        fn.maker = maker
        return broken(w -> BC.account_new!(w, fn, fn.ir, 1, stmt, BC.Ticket[t, more...]), w)
    end
    # objects of the program, only in the constructors of their type
    ctor = C.specialize_method(first(m for m in methods(BP.Obj) if Base.uncompressed_ir(m).slotnames[1] === Symbol("#ctor-self#")), Tuple{Core.TypeEgal{BP.Obj},Any}, Core.svec())
    @test new(Expr(:new, BP.Obj, 1); mi=ctor) == [] && new(Expr(:new, BP.Obj, 1)) == ["A6"] && new(Expr(:new, PA.Any1, 1); mi=ctor) == ["A6"]
    @test new(Expr(:new, typeof(x -> x + row), row)) == []      # a closure
    @test new(Expr(:new, Tuple{Int}, 1)) == [] && new(Expr(:new, BP.S)) == [] && new(Expr(:new, Base.IndexLinear)) == [] && new(Expr(:new, Complex{Int}, 1, 1)) == ["A6"]
    @test new(Expr(:new, A(1), 1); argtypes=Any[Core.TypeEgal{BP.Obj}], mi=ctor) == []
    for T in (Any[Vector], Any[Integer], Any[Union{}], Any[Core.TypeofVararg])
        @test "A6" in new(Expr(:new, T[1], 1))
    end
    @test all(isnothing, (BC.account_new_type(ir, Expr(:new, x)) for x in (Vector, Integer, Union{}, Union{Int,Char}, 1, Q(:a))))
    @test BC.account_new_type(ir, Expr(:new, BP.Obj)) === BP.Obj
    # by a maker of the table
    m = only(x for x in some_ledger().table.makers if x.id == 31)
    mi = C.specialize_method(m.method, Tuple{Type{UnitRange{Int}},Int,Int}, Core.svec(Int))
    good = Expr(:new, UnitRange{Int}, 1, 2)
    made(t=BC.Ticket(1, 0, BC.T_MAKER, 31, nothing); maker=31, mi=mi, kw...) = new(good, t; maker, mi, kw...)
    @test made() == []
    @test made(BC.Ticket(1, 1, BC.T_MAKER, 31, nothing)) == ["A6"] && made(BC.Ticket(1, 0, BC.T_MAKER, 31, key)) == ["A6"] && made(BC.Ticket(1, 0, BC.T_MAKER, 0, nothing); maker=0) == ["A6"]
    @test made(; maker=30) == ["A6"] && made(BC.Ticket(1, 0, BC.T_MAKER, 999, nothing); maker=999) == ["A6"] && made(; more=(BC.Ticket(1, F),)) == ["A2", "A6"]
    @test made(; mi=C.specialize_method(first(x.method for x in some_ledger().table.makers if x.method !== m.method), mi.specTypes, Core.svec())) == ["A6"]
    @test made(; mi=C.specialize_method(m.method, Tuple{Type{UnitRange{Int8}},Int8,Int8}, Core.svec(Int8))) == (Tuple{Type{UnitRange{Int8}},Int8,Int8} <: m.types ? [] : ["A6"])
    w = walk_of(); w.methods[m.method] = false
    @test made(; w) == ["A6"]
end

@testset "account: operands and cases" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, K = Core.Argument, Core.SSAValue, QuoteNode, Core.Const
    ap = Core._apply_iterate
    pt = C.PartialStruct(C.fallback_lattice, Tuple{Int,Any}, Any[K(1), VI])
    va = C.PartialStruct(C.fallback_lattice, Tuple{Int,Vararg{Int}}, Any[K(1), Vararg{Int}])
    args = Any[Tuple{Int,VI}, K((1, "a")), pt, va, Tuple{Vararg{Int}}, VI, Union{Tuple{Int},Tuple{Char}}, NamedTuple{(:a,),Tuple{Int}}, Tuple{}, Tuple{Int,Int}, Tuple]
    ir = statements((), (); argtypes=args)
    operands(xs...; in_row=false) = (r = BC.account_operands(ir, Expr(:call, xs...), in_row); r === nothing ? nothing : Any[(o.x, o.element, o.type) for o in r])
    @test operands() === nothing && operands(ap) === nothing && operands(ap, iterate) === nothing
    @test operands(A(1), 2) == Any[(A(1), false, Tuple{Int,VI}), (2, false, K(2))]
    @test operands(ap, iterate, tuple) == Any[(tuple, false, K(tuple))]
    @test operands(ap, iterate, tuple, A(1), A(9), A(2)) == Any[(tuple, false, K(tuple)), (A(1), true, Int), (A(1), true, VI), (A(2), true, K(1)), (A(2), true, K("a"))]
    @test operands(ap, iterate, tuple, A(3)) == Any[(tuple, false, K(tuple)), (A(3), true, K(1)), (A(3), true, VI)]
    @test operands(ap, iterate, tuple, A(10)) == Any[(tuple, false, K(tuple)), (A(10), true, Int), (A(10), true, Int)]
    @test all(k -> operands(ap, iterate, tuple, A(k)) === nothing, (4, 5, 6, 7, 8, 11))
    # another `iterate`. That of `Core` is right for rows
    @test operands(ap, Core.iterate, tuple, A(1)) === nothing && operands(ap, Core.iterate, tuple, A(1); in_row=true) !== nothing
    @test operands(ap, first, tuple, A(1); in_row=true) === nothing && operands(ap, first, tuple, A(1)) === nothing && operands(ap, iterate, tuple, A(1); in_row=true) !== nothing

    @test BC.account_cases(Any[]) == [Any[]] && BC.account_cases(Any[Int, VI]) == [Any[Int, VI]]
    U = Union{Int8,Int16}
    @test Set(BC.account_cases(Any[U, Char, U])) == Set(Any[a, Char, b] for a in (Int8, Int16), b in (Int8, Int16))
    @test length(BC.account_cases(Any[U, U, U, U])) == 16 && BC.account_cases(Any[U, U, U, U, U]) === nothing && BC.account_cases(Any[U, U, U, U, Char]) !== nothing

    @test BC.account_known(Int) && BC.account_known(Core.TypeEgal{Int}) && !BC.account_known(Union{}) && !BC.account_known(Any) && !BC.account_known(Integer) && !BC.account_known(Type{Int})
    # (type, unsure, unsure with `wide`)
    ps(T, fs...) = C.PartialStruct(C.fallback_lattice, T, Any[fs...])
    for (t, a, b) in Any[(Int, false, false), (Any, false, false), (K(Int), false, false), (K(Vector), false, false), (Core.TypeEgal{Int}, false, false), (Type{Int}, true, true), (Type, true, false),
                         (Type{<:Integer}, true, true), (DataType, false, false), (UnionAll, false, false), (Union, false, false), (Core.TypeofBottom, false, false), (Union{}, false, false),
                         (Union{Int,Type{Int}}, true, true), (Union{Int,Type}, true, false), (Tuple{Int,Type{Int}}, true, true), (Tuple{Type}, true, false), (Tuple{Vararg{Type{Int}}}, true, true),
                         (Tuple{Int,Vararg{Type}}, true, false), (Tuple{Vararg{Int}}, false, false), (Tuple{Tuple{Type{Int}}}, true, true), (Tuple, false, false), (Tuple{T} where T<:Type, true, false),
                         (Tuple{T} where T<:Integer, false, false), (Tuple{Vector{Type}}, false, false), (Tuple{Core.TypeEgal{Int}}, false, false), (NTuple{N,Type} where N, true, false),
                         (ps(PA.Any1, Type{Int}), false, false), (ps(Tuple{Int,Any}, K(1), Type{Int}), true, true), (ps(Tuple{Int,Any}, K(1), Type), true, false), (ps(Tuple{Int,Any}, K(1), K(Int)), false, false),
                         (ps(Tuple{Int,Type}, K(1), K(Int)), false, false), (ps(Tuple{Int,Vararg{Any}}, K(1), Vararg{Type{Int}}), true, true), (ps(Tuple{Int,Vararg{Type}}, K(1), Vararg{Any}), true, false),
                         (ps(Tuple{Int,Vararg{Any}}, K(1), Vararg{Any}), false, false)]
        @test (BC.account_unsure(t), BC.account_unsure(t, true)) == (a, b)
        os = [BC.AccountOperand(1, false, Int), BC.AccountOperand(2, false, t)]
        @test (BC.account_unsure_operand(os), BC.account_unsure_operand(os, true)) == (a, b)
    end
    @test BC.account_types([BC.AccountOperand(1, false, K(1)), BC.AccountOperand(1, false, K(Int)), BC.AccountOperand(1, false, Any)]) == Any[Int, Core.TypeEgal{Int}, Any]

    w = walk_of()
    @test length(BC.account_lookup(w, Any[typeof(MM.kind),Any])) == 2 && BC.account_lookup(w, Any[typeof(+),Any,Any]) === nothing && isempty(BC.account_lookup(w, Any[typeof(MM.kind)]))
    # constant symbols are a part of the key, except for those in the last argument of a method with varargs
    ops(ts...) = [BC.AccountOperand(k, false, t) for (k, t) in enumerate(ts)]
    f, g = which(MM.arg, (VI, Int)), which(AP.va, ())
    @test BC.account_consts(f, ops(K(1), K(:a), K(:b))) == ((2, :a), (3, :b)) && BC.account_consts(f, ops(K(1), Symbol, K("b"))) == () && BC.account_consts(f, ops(K(1), K(:a))) == ((2, :a),)
    @test BC.account_consts(g, ops(K(1), K(:a), K(:b))) == ()
end

module PartsMethods
using Base: @own
using ..Main: BadPrograms
two(x::Int) = 1
two(x::Char) = 2
sym(x::Symbol) = x
@own trusted="t" trusted1(x) = 1
@own x=:borrow signed(x) = 1
@own trusted="t" trusted2(x) = 1
plain(x) = 1
kindof(x) = 1
kindof(x::Int) = 2
const FIXED = 1
global changing = 1
uses_fixed() = FIXED
uses_changing() = changing
calls_plain(x) = plain(x)
sums(n::Int) = n == 0 ? 0 : sums(n - 1)
struct Up{N}; end
endless(::Up{N}) where N = endless(Up{N + 1}())
end
const PM = PartsMethods
Core.eval(Base, :(@own trusted="t" _account_parts_trusted(x) = 1))
texts(f, w=walk_of()) = (empty!(w.found); f(w); String[r.text for r in w.found])

@testset "account: calls" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, K, G = Core.Argument, Core.SSAValue, QuoteNode, Core.Const, GlobalRef
    F = BC.T_FORM
    key(f, types...) = BC.FnKey(instance(f, Tuple{types...}))
    caller = key(PA.plain2, Int)
    function called(ts, xs...; types=(), T=Any, w=walk_of(), flag=UInt32(0))
        fn = small_fn(Any[Expr(:call, xs...)], Any[T]; argtypes=Any[types...], flags=UInt32[flag])
        return broken(w -> BC.account_call!(w, fn, fn.ir, 1, fn.ir.stmts.stmt[1], BC.Ticket[ts...]), w)
    end
    form = (BC.Ticket(1, F),)
    @test called(form, getproperty, BP, Q(:DEEP_TEXT)) == [] && called(form, !==, A(1), 1; types=(Int,)) == []
    # methods that Base did not have
    w = walk_of(); w.methods[which(getproperty, (Module, Symbol))] = false; w.methods[which(!==, (Any, Any))] = false
    @test called(form, getproperty, BP, Q(:DEEP_TEXT); w) == ["A1"] && called(form, !==, A(1), 1; types=(Int,), w) == ["A1"]
    @test called(form, !==, A(1), A(1); types=(BP.S,)) == ["A1"] && called(form, !==, 1) == ["A1"] && called(form, !==, 1, 2, 3) == ["A1"]
    for f in (UnionAll, TypeVar, Tuple, Core.typename, C.return_type)
        fn = small_fn(Any[Expr(:call, f, 1, 2)], Any[Any])
        @test only(texts(w -> BC.account_call!(w, fn, fn.ir, 1, fn.ir.stmts.stmt[1], [BC.Ticket(1, F)]))) |> endswith(string("the compiler has its own idea of `", f, "`"))
    end
    # the tickets of the cases
    body(f, T, n=1; consts=()) = BC.Ticket(1, n, BC.T_BODY, 0, BC.FnKey(instance(f, Tuple{T}), consts))
    function two(ts...; T=Union{Int,Char}, f=PM.two)
        L = some_ledger()
        for x in (Int, Char), g in (PM.two, PM.kindof); L.fns[key(g, x)] = L.order[1]; end
        ops = [BC.AccountOperand(f, false, K(f)), BC.AccountOperand(A(1), false, T)]
        return broken(w -> BC.account_methods!(w, L.order[1], 1, ops, BC.account_types(ops), BC.Ticket[ts...]), walk_of(L))
    end
    @test two(body(PM.two, Int), body(PM.two, Char, 2)) == [] && two(body(PM.two, Char), body(PM.two, Int, 2)) == [] && two(body(PM.two, Int); T=Int) == []
    @test two(body(PM.two, Int), body(PM.two, Char, 1)) == ["A2"] && two(body(PM.two, Int), body(PM.two, Char, 3)) == ["A2"] && two(body(PM.two, Int), body(PM.two, Char, 2), body(PM.two, Char, 3)) == ["A2"]
    @test two(body(PM.two, Int)) == ["A1", "A2"] && two(body(PM.two, Int), body(PM.two, Int, 2)) == ["A1"] && two(body(PM.kindof, Int), body(PM.kindof, Char, 2)) == ["A1"]
    @test two(body(PM.two, Int); T=Float64) == ["A1"] && two(body(PM.kindof, Int); f=PM.kindof, T=Integer) == ["A1"]
    ops = [BC.AccountOperand(PM.kindof, false, K(PM.kindof)), BC.AccountOperand(A(1), false, Integer)]
    @test "types of a call are not known" in [split(t, "the ")[end] for t in texts(w -> BC.account_methods!(w, w.ledger.order[1], 1, ops, BC.account_types(ops), [body(PM.kindof, Int)]))]
    # a claim about a method
    function claim(kind, f, T...; id=0, callee=key(f, T...), k=key(f, T...), fns=true, w=walk_of())
        fns && (w.ledger.fns[k] = w.ledger.order[1])
        return broken(w -> BC.account_claim!(w, caller, 1, BC.Ticket(1, 1, kind, id, callee), k.mi.def, k), w)
    end
    con(k, consts=((2, :x),)) = BC.FnKey(k.mi, consts)
    R, B, T = BC.T_ROW, BC.T_BODY, BC.T_TRUSTED
    get3 = key(getindex, VI, Int)
    @test claim(R, getindex, VI, Int; id=3) == [] && claim(B, PM.plain, Int) == [] && claim(T, PM.trusted1, Int) == []
    @test claim(R, getindex, VI, Int; id=999) == ["A3"] && claim(R, getindex, VI, Int; id=4) == ["A3"] && claim(R, getindex, Array{Int,3}, Int; id=3) == ["A3"] && claim(R, PM.plain, Int; id=3) == ["A3"]
    @test claim(R, getindex, VI, Int; id=3, callee=con(get3)) == ["A2"]
    # a method with a row counts as nothing else
    @test claim(B, getindex, VI, Int) == ["A3"] && claim(T, getindex, VI, Int) == ["A3"] && claim(0x08, PM.plain, Int) == ["A2"] && claim(F, PM.plain, Int) == ["A2"]
    @test claim(B, PM.plain, Int; id=1) == ["A2"] && claim(T, PM.trusted1, Int; id=1) == ["A2"]
    s = key(PM.sym, Symbol)
    @test claim(B, PM.sym, Symbol; k=con(s), callee=con(s)) == [] && claim(B, PM.sym, Symbol; k=con(s)) == ["A1"] && claim(B, PM.sym, Symbol; callee=con(s)) == ["A1"]
    @test claim(B, PM.plain, Int; fns=false) == ["A1"]
    t = key(PM.trusted1, Symbol)
    @test claim(T, PM.trusted1, Symbol; k=con(t)) == [] && claim(T, PM.trusted1, Symbol; k=con(t), callee=con(t)) == ["A2"]
    @test claim(T, PM.plain, Int) == ["A1"] && claim(T, PM.signed, Int) == ["A1"] && claim(T, Base._account_parts_trusted, Int) == ["A3"]
    only(methods(PM.trusted2)).purity = 0x0001
    @test claim(T, PM.trusted2, Int) == ["A8"]
    # what is wrong with a row is said with its rule
    for what in ("A3 a text", "A12 a text")
        w = walk_of(); w.rows[get3.mi] = what
        @test only(texts(w -> BC.account_claim!(w, caller, 1, BC.Ticket(1, 1, R, 3, get3), get3.mi.def, get3), w)) |> contains(replace(what, " a text" => " "))
        @test only(texts(w -> BC.account_claim!(w, caller, 1, BC.Ticket(1, 1, R, 3, get3), get3.mi.def, get3), w)) |> endswith(": a text")
    end
    # a body is visited, and the call is known
    w = walk_of(); claim(B, PM.plain, Int; w)
    @test w.calls == [(caller, key(PM.plain, Int))] && w.todo == [key(PM.plain, Int)]
    # fields
    field(f, T, name, more...) = broken(w -> BC.account_field!(w, 1, f, [BC.AccountOperand(1, false, t) for t in Any[K(f), T, name, more...]]))
    @test field(getfield, Core.Box, K(:contents)) == [] && field(getfield, Base.RefValue{Int}, K(:x)) == [] && field(getfield, BP.Obj, Symbol) == [] && field(getfield, Tuple{Int}, Int) == []
    @test field(getfield, Core.Box, K(:x)) == ["A7"] && field(getfield, Core.Box, Symbol) == ["A7"] && field(getfield, Task, K(:contents)) == ["A7"] && field(getfield, Task, K(:x)) == ["A7"]
    @test field(getfield, Base.RefValue{Int}, K(:contents)) == ["A7"] && field(setfield!, BP.Obj, K(:x), Int) == [] && field(setfield!, Core.Box, K(:contents), Int) == []
    @test field(setfield!, Tuple{Int}, K(1), Int) == ["A7"] && field(setfield!, Integer, K(1), Int) == ["A7"] && field(getfield, Union{Core.Box,Base.RefValue{Int}}, K(:contents)) == ["A7"]
    for T in (MemoryRef{Int}, typeof(view([1], 1:1)), SubString{String})
        @test field(getfield, T, K(1)) == ["A7"]
    end
end

@testset "account: rows" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, K, G = Core.Argument, Core.SSAValue, QuoteNode, Core.Const, GlobalRef
    name(x) = BC.account_c_name(x)
    @test name(Expr(:tuple, Q(:memmove))) == "memmove" && all(x -> name(x) == string(x), Any[Q(:f), :f, 1, Expr(:tuple, Q(:f), "lib"), Expr(:call, Q(:f)), Expr(:tuple, :f), Expr(:tuple, Q("f")), Expr(:tuple)])
    row_of(f, T...; kw...) = (mi = instance(f, Tuple{T...}); BC.mkrow(99, mi.def, mi.specTypes, BC.L_CALL, ntuple(_ -> :value, Int(mi.def.nargs) - 1), :static; kw...))
    m = which(PM.plain, (Int,))
    form(stmt; kw...) = BC.account_row_form(row_of(PM.plain, Int; kw...), m, stmt)
    c = Expr(:foreigncall, Expr(:tuple, Q(:memmove)))
    @test form(c; foreign=[("memmove", false)]) == "" && form(c; foreign=[(string(c.args[1]), false)]) == "" && contains(form(c; foreign=[("memmove", true)]), "may call Julia")
    @test contains(form(c; foreign=[("memcpy", false)]), "is not in the record") && contains(form(c), "is not in the record")
    for (head, text) in ((:invoke, "`invoke`"), (:invoke_modify, "`invoke`"), (:new_opaque_closure, "an opaque closure"), (:opaque_closure_method, "an opaque closure"), (:cfunction, "a function for C"), (:new, ""), (:boundscheck, ""))
        @test form(Expr(head)) == text
    end
    # calls. `below` are the methods of the record
    function call(xs...; types=(), below=Method[], needs=Method[], w=walk_of(), row=row_of(PM.plain, Int; below, needs))
        ir = statements((Expr(:call, xs...),), (Any,); argtypes=Any[types...])
        todo = Tuple{BC.Row,BC.FnKey}[]
        r = BC.account_row_call!(w, row, m, ir, ir.stmts.stmt[1], IdDict{Tuple{Int,BC.FnKey},Nothing}(), todo, BC.FnKey(instance(PM.plain, Tuple{Int})))
        return r, Any[(x[1].id, x[2].mi.specTypes) for x in todo]
    end
    refused(text, xs...; kw...) = (r = call(xs...; kw...); contains(r[1], text) && isempty(r[2]))
    all2 = collect(methods(PM.two))
    @test call(PM.plain, 1) == ("", [(99, Tuple{typeof(PM.plain),Int})]) && refused("not in the record", PM.two, 1) && call(PM.two, 1; below=all2) == ("", [(99, Tuple{typeof(PM.two),Int})])
    @test length(call(PM.two, A(1); types=(Union{Int,Char},), below=all2)[2]) == 2 && refused("not in the record", PM.kindof, A(1); types=(Union{Int,Char},), below=all2)
    @test refused("the elements of `x` are not known", Core._apply_iterate, iterate, PM.plain, A(1); types=(VI,)) && call(Core._apply_iterate, Core.iterate, PM.plain, A(1); types=(Tuple{Int},))[1] == ""
    # `(x...,)` calls nothing, whatever `x` is, but only if it is an array or a tuple, and only for a function that calls nothing itself
    @test call(Core._apply_iterate, iterate, tuple, A(1); types=(VI,))[1] == "" && refused("the elements of `x` are not known", Core._apply_iterate, iterate, tuple, A(1); types=(Any,)) &&
        refused("the elements of `x` are not known", Core._apply_iterate, iterate, Core.invokelatest, A(1); types=(VI,))
    @test call(Core.Intrinsics.pointerref, A(1), 1, 1; types=(Ptr{Int},))[1] == "" && refused("the intrinsic function", Core.Intrinsics.llvmcall, 1) && refused("the intrinsic function", Core.Intrinsics.cglobal, 1)
    @test call(typeof, 1)[1] == "" && call(Core.memoryrefget, A(1), Q(:not_atomic), false; types=(MemoryRef{Int},))[1] == "" && refused("a call of `", Core.invokelatest, PM.plain, 1) && refused("a call of `", Core.finalizer, 1, 1)
    @test refused("an operand is a type that is not known", PM.plain, A(1); types=(Type{Int},)) && call(PM.plain, A(1); types=(Type,))[1] == ""
    @test refused("something that is not known", A(1), 1; types=(Function,)) && refused("something that is not known", A(1), 1; types=(Core.OpaqueClosure{Tuple{Int},Int},)) && refused("something that is not known", A(1), 1; types=(Union{typeof(typeof),typeof(nfields)},))
    @test call(A(1), 1; types=(Union{},)) == ("", []) && call(PM.two, A(1); types=(Union{},)) == ("", [])
    # each function of a `Union` is looked at
    @test length(call(A(1), 1; types=(Union{typeof(PM.plain),typeof(PM.two)},), below=all2)[2]) == 2
    # a method that calls itself is still in its own row
    @test call(A(1), A(2), 1; types=(Core.TypeEgal{VI}, UndefInitializer), row=only(r for r in stage1_table().rows if r.id == 7))[1] == ""
    @test refused("too many methods", +, A(1), A(2); types=(Any, Any))
    # too many combinations: all methods are taken for the types as they are
    U = Union{Int8,Int16}
    @test refused("not in the record", PM.two, A(1), A(1), A(1), A(1), A(1); types=(U,)) == false && call(BP.type_of_type, A(1); types=(U,), below=[which(BP.type_of_type, (Int,))])[1] == ""
    # a method below that has a row of its own is compared with that
    get1 = which(getindex, (VI, Int))
    @test call(getindex, A(1), 1; types=(VI,), below=[get1]) == ("", [(3, Tuple{typeof(getindex),VI,Int})]) && call(getindex, A(1), 1; types=(Array{Int,3},), below=[get1]) == ("", [(99, Tuple{typeof(getindex),Array{Int,3},Int})])
    @test refused("not in the record", getindex, A(1), 1; types=(VI,))
    # also its conditions
    v = which(VI, (UndefInitializer, Int)); new = (Core.TypeEgal{VI}, UndefInitializer)
    @test refused("this method has a condition", A(1), A(2), 1; types=new, below=[v]) && call(A(1), A(2), 1; types=new, below=[v], needs=[v])[1] == ""
    w = walk_of(); w.methods[get1] = false
    @test refused("not from Base", getindex, A(1), 1; types=(VI,), below=[get1], w)
    # globals
    RG = BC.RowGlobal
    globals(gs...; id=99, w=walk_of()) = BC.account_row_globals(w, row_of(PM.plain, Int; globals=RG[gs...]))
    @test globals() == "" && globals(RG(G(PM, :FIXED), true, 1)) == "" && globals(RG(G(PM, :changing), false, nothing)) == "" && globals(RG(G(PM, :no_such_name), false, nothing)) == ""
    @test all(startswith("A3 the row relies on another value"), (globals(RG(G(PM, :FIXED), true, 2)), globals(RG(G(PM, :FIXED), false, 1)), globals(RG(G(PM, :changing), true, 1)), globals(RG(G(PM, :no_such_name), true, 1)),
                                                             globals(RG(G(PM, :FIXED), true, 1), RG(G(PM, :FIXED), true, 2)), globals(RG(G(PM, :FIXED), true, 2), RG(G(PM, :FIXED), true, 1))))
    w = walk_of(); w.globals[99] = "known"; @test globals(; w) == "known"
    w = walk_of(); globals(RG(G(PM, :FIXED), true, 2); w); @test startswith(w.globals[99], "A3")
    r = row_of(PM.plain, Int; globals=[RG(G(PM, :FIXED), true, 1)])
    ir = statements((), ()); names(x) = BC.account_row_names(r, ir, x)
    good, bad = G(PM, :FIXED), (G(PM, :changing), G(Base, :FIXED))
    for wrap in (identity, Core.ReturnNode, x -> Core.GotoIfNot(x, 1), x -> Expr(:call, PM.plain, 1, x), x -> Expr(:new, x), x -> Expr(:call, PM.plain, Expr(:new, x)), x -> Expr(:call, getproperty, x.mod, Q(x.name)))
        @test names(wrap(good)) && !any(names ∘ wrap, bad)
    end
    @test names(1) && names(Core.ReturnNode()) && names(Expr(:foreigncall, bad[1])) && names(Core.GotoNode(1))
    # whole instances of rows, as if their methods were from Base
    function whole(f, T...; w=walk_of(), kw...)
        r = row_of(f, T...; kw...)
        w.methods[r.method] = true; foreach(m -> w.methods[m] = true, r.below)
        return BC.account_row(w, r, instance(f, Tuple{T...}))
    end
    below = [which(PM.plain, (Int,))]
    @test whole(PM.plain, Int) == "" && whole(PM.uses_fixed) == "" && whole(PM.calls_plain, Int; below) == "" && startswith(whole(PM.calls_plain, Int), "A4 in ")
    @test whole(PM.sums, Int; below=[which(==, (Int, Int)), which(-, (Int, Int))]) == ""
    @test startswith(whole(PM.uses_fixed; globals=RG[]), "A3 in ") && startswith(whole(PM.uses_fixed; globals=[RG(G(PM, :FIXED), true, 2)]), "A3 the row relies")
    @test startswith(whole(BP.wide, Int; below=[which(BP.type_of_type, (Int,))]), "A12 in ")
    @test startswith(whole(PA.plain1, Int), "A4 no code")
    w = walk_of(); w.methods[below[1]] = false
    @test BC.account_row_methods(w, row_of(PM.plain, Int)) == "A3 the method of the row is not from Base" && startswith(BC.account_row_methods(w, row_of(getindex, VI, Int; below)), "A3 the row relies on a method")
    @test BC.account_row_methods(w, row_of(getindex, VI, Int)) == ""
    @test whole(PM.endless, PM.Up{1}; below=[which(+, (Int, Int)); collect(methods(PM.Up{2}))]) == "A4 the row reaches too many methods"
end

module PartsNative
inner(x) = 1
typed(x::Type) = 1
many(x::Type...) = 1
many(x::Int, xs::Type...) = 1
splats(@nospecialize(v::AbstractVector)) = inner(v...)
splats(v::Vector{Int}, x) = 1
finalizes(@nospecialize(x::Integer)) = Core.finalizer(1, x)
reads(@nospecialize(x::Integer)) = inner(Core.typeof(x) === Int)
memory(@nospecialize(x::Integer), m::Vector{Int}) = inner(length(m))
adds(@nospecialize(x::Integer)) = x + x
adds2(@nospecialize(x::Integer)) = Core.Intrinsics.add_int(1, 2)
refs(@nospecialize(x::Integer), m::Vector{Int}) = (Core.memoryrefget(m.ref, :not_atomic, false); 1)
ask(x) = typed(typeof(x))
below(@nospecialize(x::Integer)) = ask(x)
struct Up{N}; end
@noinline endless(::Up{N}) where N = endless(Up{N + 1}())
starts(@nospecialize(x::Integer)) = endless(Up{1}())
loops(@nospecialize(x::Integer)) = loops(x)
rec1(x) = rec2(x)
rec2(x) = rec1(x)
end
const PN = PartsNative

@testset "account: native code" begin
    BC = BorrowCoreTest.CORE[]
    native(f, T...; w=walk_of()) = BC.account_native(w, instance(f, Tuple{T...}))
    # without a larger type, the body was looked at already
    @test native(PN.inner, Int) == "" && native(BP.wide, Int) |> startswith("an operand is a type that is not known")
    @test native(PN.typed, Core.TypeofBottom) == "one code for `Union{}` and other types"
    @test native(PN.many, Int, Core.TypeofBottom, Core.TypeofBottom, Core.TypeofBottom) == "one code for `Union{}` and other types"
    @test startswith(native(PN.splats, VI), "`f(x...)` in ") && startswith(native(PN.finalizes, Int), "a call of `finalizer` in ") && startswith(native(PN.adds, Int), "an operand is a type that is not known, in MethodInstance for Base.promote_typeof")
    for f in (PN.reads, PN.adds2, PN.loops)
        @test native(f, Int) == ""
    end
    @test native(PN.memory, Int, VI) == "" && native(PN.refs, Int, VI) == ""
    # what is wrong can be further below
    @test startswith(native(PN.below, Int), "an operand is a type that is not known, in ") && contains(native(PN.below, Int), "ask")
    @test native(PN.starts, Int) == "the code for all types reaches too much"
    # what was found is kept
    w = walk_of(); mi = instance(PN.below, Tuple{Int})
    @test native(PN.below, Int; w) === w.native[mi] && (w.native[mi] = "known"; native(PN.below, Int; w) == "known")

    # recursion: a call of the same method with a larger type, on any way
    key(f, T...) = BC.FnKey(instance(f, Tuple{T...}))
    a, b, c = key(PN.rec1, Int), key(PN.rec2, Int), key(PN.rec1, VI)
    big = key(PN.rec1, Vector{Vector{Vector{Vector{Int}}}})
    grows(calls...) = (w = walk_of(); append!(w.calls, [(p.first, p.second) for p in calls]); BC.account_recursion!(w); acodes(w.found))
    @test grows() == [] && grows(a => b, b => a) == [] && grows(a => a) == [] && grows(c => a) == []
    @test grows(a => big) == ["A12"] && grows(a => b, b => big) == ["A12"] && grows(b => big, a => b) == ["A12"] && grows(b => big) == [] && grows(big => a) == []
    @test grows(b => a, b => big) == [] && grows(a => c, b => a, a => b, b => big) == ["A12"] && grows(b => c, b => a, a => big) == ["A12"] && grows(a => b, a => big) == ["A12"]
end

@testset "account: operations of statements" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, K = Core.Argument, Core.SSAValue, QuoteNode, Core.Const
    op(kind, n=0; dst=0, args=Int[], fn=0) = BC.Op(kind, 1, n, dst, args, fn)
    ALLOC, COPY, LOAD, STORE, READ, WRITE, CALL, RELEASE = (getglobal(BC, Symbol("OP_", k)) for k in (:ALLOC, :COPY, :LOAD, :STORE, :READ, :WRITE, :CALL, :RELEASE))
    c = BC.CFn(1, "c", :checked, some_ledger().entry)
    append!(c.params, [0, 1, 0, 0])
    argtypes = Any[K(sin), VI, AP.Im, Int, VI, Any]
    function needs(stmt, T, kinds...; used=true, call=nothing)
        ir = statements((stmt,), (T,); argtypes)
        ops = BC.Op[k isa BC.Op ? k : op(k) for k in kinds]
        return broken(w -> BC.account_ops!(w, c, ir, 1, stmt, call, ops, used)) == ["A9"]
    end
    phi = Core.PhiNode(Int32[1, 2], Any[A(2), A(2)])
    @test needs(phi, VI) && needs(phi, VI, COPY) && !needs(phi, VI, COPY, ALLOC) && !needs(phi, VI, COPY, COPY) && needs(phi, VI, READ, READ)
    for s in (Core.PiNode(A(2), VI), A(2), S(1), Core.PhiCNode(Any[A(2)]), Core.UpsilonNode(A(2)), phi, Expr(:new, BP.Obj), Expr(:splatnew, BP.Obj, ()), Expr(:the_exception))
        one = Meta.isexpr(s, (:new, :splatnew, :the_exception))     # only a new object is right
        s === phi || @test needs(s, VI) && !needs(s, VI, ALLOC) && needs(s, VI, COPY) == one && needs(s, VI, READ)
        # values without a variable, without a user, and by parts
        @test !needs(s, Int) && !needs(s, VI; used=false) && needs(s, AP.Im) == Meta.isexpr(s, :the_exception)
    end
    @test !needs(Core.GotoNode(1), VI) && !needs(Expr(:boundscheck, true), VI)
    @test BC.account_count([op(COPY), op(READ), op(COPY)], COPY) == 2

    # which values does another statement use?
    half = (v = Vector{Any}(undef, 2); v[2] = S(8); v)
    ss = Any[S(20), Expr(:call, sin, S(21), 1, S(22)), Core.PhiNode(Int32[1, 2], half), Core.PhiCNode(Any[S(23)]), Core.PiNode(S(24), Int), Core.GotoIfNot(S(25), 1), Core.ReturnNode(S(26)), Core.ReturnNode(),
             Core.UpsilonNode(S(27)), Core.UpsilonNode(), nothing, A(1), Core.PiNode(1, Int)]
    @test BC.account_used(statements(ss, fill(Any, length(ss)))) == BitSet([8; 20:27])

    # the end of a block
    function returns(stmt, blocks...)
        d = BC.CFn(1, "c", :checked, c.key)
        for (term, retv, idx) in blocks; b = BC.Block(); b.term, b.retv, b.retidx = term, retv, idx; push!(d.blocks, b); end
        ir = statements((stmt,), (Union{},); argtypes)
        return broken(w -> BC.account_return!(w, d, ir, 1, stmt)) == []
    end
    RET, THROW, GOTO = BC.TERM_RET, BC.TERM_THROW, BC.TERM_GOTO
    @test returns(Core.ReturnNode(A(2)), (RET, 1, 1)) && returns(Core.ReturnNode(A(4)), (RET, 0, 1), (RET, 1, 9)) && returns(Core.ReturnNode(), (THROW, 0, 1))
    @test !any(x -> returns(x...), Any[(Core.ReturnNode(A(2)), (RET, 0, 1)), (Core.ReturnNode(A(4)), (RET, 1, 1)), (Core.ReturnNode(A(2)), (THROW, 1, 1)), (Core.ReturnNode(A(4)), (GOTO, 0, 1)), (Core.ReturnNode(), (RET, 0, 1)),
                                       (Core.ReturnNode(A(4)),), (Core.ReturnNode(A(4)), (RET, 0, 1), (RET, 0, 1))])

    # which operand has a variable for sure?
    o(x, T, element=false) = BC.AccountOperand(x, element, T)
    has(x, T, element=false) = BC.account_variable(c, o(x, T, element), C.widenconst(T))
    @test has(A(2), VI) && !has(A(2), VI, true) && !has(A(2), Int) && !has(A(3), AP.Im) && !has(A(3), VI) && has(A(2), AP.Im) && has(A(5), VI) && !has(A(5), AP.Im) && has(S(1), VI) && !has(S(1), Any)

    # builtin functions
    none = Tuple{BC.Ticket,Vector{Any}}[]
    builtin(f, xs, T, kinds...; used=true) = needs(nothing, T, kinds...; used, call=BC.AccountCall(f, [o(f, K(f)); xs], none))
    v, w, im, i = o(A(2), VI), o(A(5), VI), o(A(3), AP.Im), o(A(4), Int)
    for f in Any[BC.ACCOUNT_READS; Core.:(!==); Core.:(>:)]
        @test builtin(f, [v, w], Bool) && builtin(f, [v, w], Bool, READ) && !builtin(f, [v, w], Bool, READ, READ) && !builtin(f, [im, i], Bool) && builtin(f, [v], Bool, COPY)
    end
    for f in BC.ACCOUNT_COPIES
        @test builtin(f, [v, w], VI) && !builtin(f, [v, w], VI, COPY) && !builtin(f, [v, w], VI, ALLOC) && !builtin(f, [im], AP.Im) && !builtin(f, [v], VI; used=false) && !builtin(f, [i], Int) && builtin(f, [v], VI, READ)
    end
    @test builtin(getfield, [v, i], VI) && !builtin(getfield, [v, i], VI, LOAD) && builtin(getfield, [v, i], VI, READ) && !builtin(getfield, [v, i], VI, READ; used=false) && !builtin(getfield, [v, i], Int, LOAD)
    @test builtin(getfield, [v, i], Int) && !builtin(getfield, [v, i], Int, READ) && !builtin(getfield, [im, i], VI) && !builtin(getfield, [v], VI)
    @test builtin(setfield!, [v, i, w], VI, STORE) && builtin(setfield!, [v, i, w], VI, COPY) && !builtin(setfield!, [v, i, w], VI, STORE, COPY) && builtin(setfield!, [v, i, w], VI, WRITE, COPY) && !builtin(setfield!, [v, i, w], VI, STORE; used=false)
    @test builtin(setfield!, [v, i, i], Int) && !builtin(setfield!, [v, i, i], Int, WRITE) && builtin(setfield!, [v, i, i], Int, STORE) && !builtin(setfield!, [i, i, i], Int) && !builtin(setfield!, [v, i], Int)
    @test !builtin(Core.svec, [v, i, w], Any)
    @test !builtin(setfield!, [v, i, im], AP.Im, STORE) && builtin(setfield!, [v, i, im], AP.Im, WRITE) && !builtin(Core.donotdelete === nothing ? tuple : Core.svec, [v], Any)

    # calls of methods. Row 1 reads, row 17 releases, row 3 is a call
    plain = BC.FnKey(instance(PM.plain, Tuple{VI}))
    B, R = BC.T_BODY, BC.T_ROW
    call(claims...) = BC.AccountCall(nothing, [o(PM.plain, K(PM.plain)), v], Tuple{BC.Ticket,Vector{Any}}[(BC.Ticket(1, n, kind, id, plain), Any[Any, ts...]) for (n, kind, id, ts) in claims])
    calls(T, claims, kinds...; used=true) = needs(nothing, T, kinds...; used, call=call(claims...))
    body, read, release = (1, B, 0, (VI,)), (1, R, 1, (VI,)), (1, R, 17, (VI,))
    # (the called object has the type `Any` here, so it counts as an operand of a read)
    @test calls(Int, (body,)) && !calls(Int, (body,), op(CALL, 1)) && calls(Int, (body,), op(CALL, 2)) && calls(Int, (body,), op(CALL, 1), op(CALL, 1)) && calls(Int, (body,), op(READ, 1))
    @test calls(VI, (body,), op(CALL, 1)) && !calls(VI, (body,), op(CALL, 1; dst=1)) && !calls(VI, (body,), op(CALL, 1); used=false) && !calls(VI, (body,), op(CALL, 1), op(COPY, 1; dst=1)) && calls(VI, (body,), op(CALL, 1), op(COPY, 2; dst=1))
    @test calls(Int, (read,)) && calls(Int, (read,), op(READ, 1)) && !calls(Int, (read,), op(READ, 1), op(READ, 1)) && calls(Int, (read,), op(READ, 1), op(READ, 1), op(CALL, 1)) && calls(Int, (read,), op(COPY, 1), op(COPY, 1))
    @test calls(Int, (release,)) && !calls(Int, (release,), op(RELEASE, 1)) && calls(Int, (release,), op(READ, 1)) && !calls(Int, ((1, R, 17, (Int,)),))
    @test !calls(Int, ((1, R, 3, (VI,)),), op(CALL, 1)) && calls(Int, ((1, R, 3, (VI,)),), op(READ, 1), op(READ, 1)) && !calls(Int, ((1, R, 999, (VI,)),)) && !calls(Int, ()) && !calls(Int, (), op(CALL, 1))
    two = ((1, B, 0, (VI,)), (2, B, 0, (Int,)))
    @test !calls(Int, two, op(CALL, 1), op(CALL, 2)) && calls(Int, two, op(CALL, 1)) && calls(Int, two, op(CALL, 1), op(CALL, 1)) && calls(VI, two, op(CALL, 1; dst=1), op(CALL, 2)) && !calls(VI, two, op(CALL, 1; dst=1), op(CALL, 2; dst=1))
end

struct PlainAndNot; n::Int; v::Vector{Int}; end
struct TwoVectors; v::Vector{Int}; w::Vector{Int}; end

# Statement 2 of a body, after a statement whose value is variable 5. The arguments 2, 3 and 4 are the variables 1, 2 and 3, and argument 5 is a number
@testset "account: values of variables" begin
    BC = BorrowCoreTest.CORE[]
    A, S, Q, K = Core.Argument, Core.SSAValue, QuoteNode, Core.Const
    ALLOC, COPY, LOAD, STORE, READ, WRITE, CALL, RELEASE = (getglobal(BC, Symbol("OP_", k)) for k in (:ALLOC, :COPY, :LOAD, :STORE, :READ, :WRITE, :CALL, :RELEASE))
    op(kind, dst, args...; n=0, fn=0) = BC.Op(kind, 2, n, dst, Int[args...], fn)
    argtypes = Any[K(sin), VI, VI, AP.Im, Int]
    function body(blocks...)
        c = BC.CFn(1, "c", :checked, some_ledger().entry)
        append!(c.params, [0, 1, 2, 3, 0]); append!(c.origin, 1:5)
        for _ in 1:8; push!(c.vars, BC.Var(length(c.vars) + 1, 0, VI)); end
        for (retv, retidx) in blocks; b = BC.Block(); b.term, b.retv, b.retidx = BC.TERM_RET, retv, retidx; push!(c.blocks, b); end
        return c
    end
    first_op = BC.Op[BC.Op(ALLOC, 1, 5, Int[])]
    function right(stmt, T, ops...; used=true, call=nothing, c=body(), w=walk_of())
        ir = statements((S(1), stmt), (VI, T); argtypes)
        os = BC.Op[ops...]
        r = texts(w -> BC.account_values!(w, c, ir, 2, stmt, call, os, used, BC.account_origins(c, [first_op, os, BC.Op[]])), w)
        @test all(contains(": A11 "), r)
        return isempty(r)
    end
    wrong(xs...; kw...) = !right(xs...; kw...)
    for s in (Core.PiNode(A(2), VI), Core.UpsilonNode(A(2)), A(2))
        @test right(s, VI, op(COPY, 6, 1)) && wrong(s, VI, op(COPY, 6, 2)) && wrong(s, VI, op(COPY, 6, 1, 2)) && wrong(s, VI, op(COPY, 6)) && wrong(s, VI, op(COPY, 6, 7)) && wrong(s, VI, op(COPY, 6, 9)) && wrong(s, VI, op(COPY, 6, -1))
        # nothing at all is a matter of A9, and nobody misses the value that nobody uses
        @test right(s, VI) && right(s, VI; used=false) && wrong(s, VI, op(READ, 0, 2); used=false) && wrong(s, VI, op(COPY, 6); used=false)
        # with a step
        @test right(s, VI, op(COPY, 7, 1), op(COPY, 6, 7)) && wrong(s, VI, op(COPY, 7, 2), op(COPY, 6, 7)) && right(s, VI, op(COPY, 7, 1), op(COPY, 8, 7), op(COPY, 6, 8)) && wrong(s, VI, op(COPY, 7, 8), op(COPY, 8, 7), op(COPY, 6, 8))
        @test right(s, VI, op(COPY, 6, 1, 0)) && right(s, VI, op(COPY, 7, 1, 0), op(COPY, 6, 7))
    end
    @test right(S(1), VI, op(COPY, 6, 5)) && wrong(S(1), VI, op(COPY, 6, 1)) && right(Core.PiNode(A(5), Int), Int, op(COPY, 6)) && wrong(Core.PiNode(A(5), Int), Int, op(READ, 0, 1)) && right(Core.PiNode(1, Int), Int, op(COPY, 6))
    @test right(nothing, VI) && wrong(nothing, VI, op(READ, 0, 1)) && wrong(Core.UpsilonNode(), VI, op(READ, 0, 1))
    half = (v = Vector{Any}(undef, 2); v[2] = A(2); v)
    phi = Core.PhiNode(Int32[4, 7], Any[A(2), A(3)])
    @test right(phi, VI, op(COPY, 6, 1; n=4), op(COPY, 6, 2; n=7)) && wrong(phi, VI, op(COPY, 6, 2; n=4)) && wrong(phi, VI, op(COPY, 6, 1; n=7)) && wrong(phi, VI, op(COPY, 6, 1; n=9)) && wrong(phi, VI, op(COPY, 6; n=4)) && right(phi, VI)
    @test right(Core.PhiNode(Int32[4, 7], half), VI, op(ALLOC, 6; n=4), op(COPY, 6, 1; n=7)) && wrong(Core.PhiNode(Int32[4, 7], half), VI, op(COPY, 6, 1; n=4))
    phic = Core.PhiCNode(Any[A(2), A(3)])
    @test wrong(phic, VI, op(COPY, 6, 1)) && right(phic, VI, op(COPY, 6, 1, 2)) && wrong(phic, VI, op(COPY, 6, 3)) && wrong(phic, VI, op(COPY, 6, 7)) && right(Core.PhiCNode(half), VI, op(COPY, 6, 1)) && wrong(Core.PhiCNode(half), VI, op(COPY, 6, 2))
    # the result
    ret = Core.ReturnNode(A(2))
    @test right(ret, Union{}; c=body((1, 2))) && wrong(ret, Union{}; c=body((2, 2))) && right(ret, Union{}; c=body((1, 2), (2, 9))) && right(ret, Union{}; c=body((0, 2))) && right(ret, Union{}, op(READ, 0, 1); c=body((1, 2)))
    @test wrong(ret, Union{}, op(READ, 0, 2); c=body((1, 2))) && right(ret, Union{}, op(COPY, 7, 1); c=body((7, 2))) && right(ret, Union{}, op(ALLOC, 7); c=body((1, 2)))
    # new objects
    new(T, xs...; head=:new) = Expr(head, T, xs...)
    two = new(TwoVectors, A(2), A(3))
    @test right(two, TwoVectors, op(ALLOC, 6, 1, 2)) && wrong(two, TwoVectors, op(ALLOC, 6, 1)) && wrong(two, TwoVectors, op(ALLOC, 6, 2)) && wrong(two, TwoVectors, op(ALLOC, 6)) && right(two, TwoVectors)
    mixed = new(PlainAndNot, A(5), A(2))
    @test right(mixed, PlainAndNot, op(ALLOC, 6, 1)) && wrong(mixed, PlainAndNot, op(ALLOC, 6, 2)) && right(new(PlainAndNot, A(2)), PlainAndNot, op(ALLOC, 6))
    # a plain field changes nothing for the other ones
    @test wrong(mixed, PlainAndNot, op(ALLOC, 6))
    @test right(new(TwoVectors, A(4); head=:splatnew), TwoVectors, op(ALLOC, 6, 3)) && wrong(new(PlainAndNot, A(4); head=:splatnew), PlainAndNot, op(ALLOC, 6)) && wrong(new(TwoVectors, A(4); head=:splatnew), TwoVectors, op(ALLOC, 6, 1))
    @test wrong(new(Any, A(2)), Any, op(ALLOC, 6)) && wrong(new(BP.S, A(2)), BP.S, op(ALLOC, 6))

    # builtin functions
    none = Tuple{BC.Ticket,Vector{Any}}[]
    o(x, T=C.argextype(x, statements((), (); argtypes))) = BC.AccountOperand(x, false, T)
    builtin(f, xs...) = BC.AccountCall(f, [o(f, K(f)); [o(x) for x in xs]], none)
    ok(call, T, ops...; kw...) = right(nothing, T, ops...; call, kw...)
    for f in Any[BC.ACCOUNT_READS; Core.:(!==); Core.:(>:)]
        @test ok(builtin(f, A(2), A(3)), Bool, op(READ, 0, 1), op(READ, 0, 2)) && !ok(builtin(f, A(2), A(3)), Bool, op(READ, 0, 1)) && !ok(builtin(f, A(2), A(3)), Bool, op(READ, 0, 2)) && !ok(builtin(f, A(2)), Bool, op(READ, 0, 2)) && ok(builtin(f, A(2)), Bool)
    end
    @test ok(builtin(tuple, A(2), A(3)), Tuple{VI,VI}, op(COPY, 6, 1, 2)) && !ok(builtin(tuple, A(2), A(3)), Tuple{VI,VI}, op(COPY, 6, 1)) && !ok(builtin(tuple, A(2)), Tuple{VI}, op(COPY, 6, 2)) && !ok(builtin(tuple, 1, A(2)), Tuple{Int,VI}, op(COPY, 6, 1, 7))
    for f in (typeassert, getfield)     # only the first operand
        @test ok(builtin(f, A(2), A(3)), VI, op(COPY, 6, 1)) && !ok(builtin(f, A(2), A(3)), VI, op(COPY, 6, 2)) && !ok(builtin(f, A(2), A(3)), VI, op(COPY, 6)) && !ok(builtin(f, A(2), A(3)), VI, op(COPY, 6, 1, 2))
    end
    @test ok(builtin(Core.compilerbarrier, A(2), A(3)), VI, op(COPY, 6, 2)) && !ok(builtin(Core.compilerbarrier, A(2), A(3)), VI, op(COPY, 6, 1)) && !ok(builtin(Core.compilerbarrier, Q(:const), A(3)), VI, op(COPY, 6))
    @test ok(builtin(Core.ifelse, A(5), A(2), A(3)), VI, op(COPY, 6, 1, 2)) && !ok(builtin(Core.ifelse, A(5), A(2), A(3)), VI, op(COPY, 6, 1)) && !ok(builtin(Core.ifelse, A(5), A(2), A(3)), VI, op(COPY, 6, 2)) && !ok(builtin(Core.ifelse, A(3), A(2), A(2)), VI, op(COPY, 6, 1, 2))
    # (a function that this does not know has no operations)
    @test ok(builtin(Core.svec, A(2)), Any) && !ok(builtin(Core.svec, A(2)), Any, op(READ, 0, 1)) && !ok(builtin(Core.svec, A(2), A(3), A(2)), Any, op(STORE, 0, 1, 1))
    set(x, y) = builtin(setfield!, x, Q(:x), y)
    @test ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2), op(COPY, 6, 2)) && ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2); used=false)
    @test !ok(set(A(2), A(3)), VI, op(STORE, 0, 2, 1), op(COPY, 6, 2)) && !ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 1), op(COPY, 6, 2)) && !ok(set(A(2), A(3)), VI, op(STORE, 0, 2, 2), op(COPY, 6, 2)) && !ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2), op(COPY, 6, 1)) && !ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2), op(ALLOC, 6))
    @test ok(set(A(2), A(3)), VI, op(COPY, 7, 2), op(STORE, 0, 1, 7), op(COPY, 6, 2)) && !ok(set(A(2), A(3)), VI, op(COPY, 7, 1), op(STORE, 0, 1, 7), op(COPY, 6, 2)) && !ok(set(A(2), A(3)), VI, op(READ, 0, 3))
    @test ok(set(A(2), A(5)), Int, op(WRITE, 0, 1)) && !ok(set(A(2), A(5)), Int, op(WRITE, 0, 2)) && ok(set(A(2), A(5)), Int, op(WRITE, 0, 1), op(ALLOC, 6)) && !ok(set(A(2), A(5)), Int, op(WRITE, 0, 1), op(COPY, 6, 1))
    @test !ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2), op(COPY, 6, 1, 2)) && ok(set(A(2), A(3)), VI, op(COPY, 7, 1), op(STORE, 0, 7, 2), op(COPY, 6, 2))
    # (`verify` refuses these forms)
    @test ok(set(A(2), A(3)), VI, op(STORE, 0, 1)) && ok(set(A(2), A(5)), Int, op(WRITE, 0))
    @test ok(set(A(2), A(3)), VI, op(STORE, 0, 1, 2, 2)) && ok(set(A(2), A(3)), VI, op(WRITE, 0, 1, 2)) && !ok(builtin(setfield!, A(2), A(3)), VI, op(READ, 0, 1))

    # calls of methods: function 2 is a body, function 3 one with varargs, and function 4 the row 3
    va(x, xs...) = 1
    function calling(f, xs, T, claims, ops...; ret=BC.RET_NONE, change=identity, kw...)
        L = some_ledger(); resize!(L.cfns, 1)
        for (k, g) in enumerate((PM.kindof, va, getindex, PM.plain))
            mi = instance(g, g === getindex ? Tuple{VI,Int} : g === va ? Tuple{VI,VI,VI} : Tuple{VI})
            d = BC.CFn(k + 1, "f", :checked, BC.FnKey(mi)); append!(d.argtypes, g === va ? Any[typeof(va), VI, Tuple{VI,VI}] : mi.specTypes.parameters)
            append!(d.origin, 1:length(d.argtypes)); append!(d.params, [0; ones(Int, length(d.argtypes) - 1)]); d.ret = ret
            push!(L.cfns, d)
        end
        change(L)
        w = walk_of(L)
        types = Any[typeof(f); [C.widenconst(C.argextype(x, statements((), (); argtypes))) for x in xs]]
        call = BC.AccountCall(nothing, builtin(f, xs...).operands, Tuple{BC.Ticket,Vector{Any}}[(BC.Ticket(2, n, kind, id, fn == 0 ? nothing : L.cfns[fn].key), types) for (n, kind, id, fn) in claims])
        return right(nothing, T, ops...; call, w, kw...)
    end
    B, R = BC.T_BODY, BC.T_ROW
    kindof(T, ops...; kw...) = calling(PM.kindof, (A(2),), T, ((1, B, 0, 2),), ops...; kw...)
    @test kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2)) && !kindof(Int, op(CALL, 0, 0, 2; n=1, fn=2)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=3)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=0)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=9))
    @test !kindof(Int, op(CALL, 0, 0, 1, 0; n=1, fn=2)) && !kindof(Int, op(CALL, 0, 1; n=1, fn=2)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2); change=L -> pop!(L.cfns[2].origin)) && kindof(Int, op(CALL, 0, 0, 0; n=1, fn=2))
    # a step for the call, and other cases of it
    @test kindof(Int, op(COPY, 7, 1; n=1), op(CALL, 0, 0, 7; n=1, fn=2)) && kindof(Int, op(COPY, 7, 1), op(CALL, 0, 0, 7; n=1, fn=2)) && !kindof(Int, op(COPY, 7, 2; n=1), op(CALL, 0, 0, 7; n=1, fn=2)) && !kindof(Int, op(COPY, 7, 1; n=2), op(CALL, 0, 0, 7; n=1, fn=2))
    # its result
    @test kindof(VI, op(CALL, 6, 0, 1; n=1, fn=2); ret=BC.RET_NEW) && !kindof(VI, op(CALL, 0, 0, 1; n=1, fn=2); ret=BC.RET_NEW) && kindof(VI, op(CALL, 0, 0, 1; n=1, fn=2); ret=BC.RET_NEW, used=false) && kindof(VI, op(CALL, 0, 0, 1; n=1, fn=2)) && kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2); ret=BC.RET_NEW)
    @test kindof(VI, op(CALL, 7, 0, 1; n=1, fn=2), op(COPY, 6, 7; n=1); ret=BC.RET_NEW) && !kindof(VI, op(CALL, 7, 0, 1; n=1, fn=2), op(COPY, 6, 1; n=1); ret=BC.RET_NEW) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2), op(COPY, 6, 1; n=1)) && kindof(VI, op(CALL, 7, 0, 1; n=1, fn=2), op(LOAD, 6, 7; n=1), op(LOAD, 8, 7; n=1); ret=BC.RET_NEW)
    @test !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2), op(READ, 0, 1; n=1)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=2), op(RELEASE, 0, 1; n=1))
    @test !kindof(VI, op(CALL, 0, 0, 1; n=1, fn=2), op(COPY, 6, 0; n=1)) && !kindof(Int, op(CALL, 0, 0, 1; n=1, fn=5)) && !calling(PM.kindof, (), Int, ((1, B, 0, 2),), op(CALL, 0, 0, 0; n=1, fn=2))
    # varargs: all further operands are one argument
    more(xs, ops...; kw...) = calling(va, xs, Int, ((1, B, 0, 3),), ops...; kw...)
    @test more((A(2), A(3), A(2)), op(COPY, 7, 2, 1; n=1), op(CALL, 0, 0, 1, 7; n=1, fn=3)) && !more((A(2), A(3), A(2)), op(COPY, 7, 2; n=1), op(CALL, 0, 0, 1, 7; n=1, fn=3)) && !more((A(2), A(3), A(3)), op(COPY, 7, 2, 1; n=1), op(CALL, 0, 0, 1, 7; n=1, fn=3))
    @test more((A(2), A(5), A(3)), op(COPY, 7, 2; n=1), op(CALL, 0, 0, 1, 7; n=1, fn=3)) && more((A(2),), op(CALL, 0, 0, 1, 0; n=1, fn=3)) && !more((), op(CALL, 0, 0, 0, 0; n=1, fn=3)) && !more((A(2), A(3)), op(CALL, 0, 0, 2, 2; n=1, fn=3))
    # only for a body
    @test !calling(va, (A(2), A(3), A(2)), Int, ((1, BC.T_TRUSTED, 0, 3),), op(COPY, 7, 2, 1; n=1), op(CALL, 0, 0, 1, 7; n=1, fn=3))
    # rows. Row 1 reads, and row 17 releases
    row(f, xs, id, fn, ops...; kw...) = calling(f, xs, Int, ((1, R, id, fn),), ops...; kw...)
    @test row(getindex, (A(2), A(5)), 3, 4, op(CALL, 0, 0, 1, 0; n=1, fn=4)) && !row(getindex, (A(2), A(5)), 3, 4, op(CALL, 0, 0, 2, 0; n=1, fn=4)) && !row(getindex, (A(2), A(5)), 3, 4, op(CALL, 0, 0, 1, 0; n=1, fn=4), op(READ, 0, 1; n=1))
    @test !row(getindex, (A(2),), 3, 4, op(CALL, 0, 0, 1, 0; n=1, fn=4)) && !row(getindex, (A(2), A(5), A(5)), 3, 4, op(CALL, 0, 0, 1, 0; n=1, fn=4))
    @test row(size, (A(2),), 1, 0, op(READ, 0, 1; n=1)) && !row(size, (A(2),), 1, 0, op(READ, 0, 2; n=1)) && !row(size, (A(2),), 1, 0) && !row(size, (A(2),), 1, 0, op(READ, 0, 1; n=2)) && !row(size, (A(2),), 1, 0, op(RELEASE, 0, 1; n=1), op(READ, 0, 1; n=1)) && row(size, (A(5),), 1, 0)
    @test row(drop!, (A(2),), 17, 0, op(RELEASE, 0, 1; n=1)) && !row(drop!, (A(2),), 17, 0, op(RELEASE, 0, 2; n=1)) && !row(drop!, (A(2),), 17, 0) && !row(drop!, (A(2),), 17, 0, op(RELEASE, 0, 1; n=1), op(READ, 0, 1; n=1)) && row(drop!, (A(5),), 17, 0)
    # the values of the variables
    c = body(); c.params[3] = 99; c.params[5] = 4; pop!(c.origin)
    @test BC.account_origins(c, [first_op, [op(ALLOC, 6), op(COPY, 6, 5), op(ALLOC, 7), op(COPY, 8, 7)], BC.Op[]]) == [[-2], Int[], [-4], Int[], [1], [2], Int[], [2]]
    # an operation that takes its own result is not a step
    @test BC.account_origins(body(), [first_op, [op(COPY, 6, 6, 1)]])[6] == [2]
end

# The code is given by its statements and basic blocks `(range, preds, succs)`, the blocks of the solver by `(operations as (idx, n), succs, handler, retidx)`
@testset "account: order of operations" begin
    BC = BorrowCoreTest.CORE[]
    S, Q, Return, Goto, IfNot, Enter = Core.SSAValue, QuoteNode, Core.ReturnNode, Core.GotoNode, Core.GotoIfNot, Core.EnterNode
    function flow(stmts, bbs, blocks)
        n = length(stmts)
        s = C.InstructionStream(n)
        for i in 1:n; s.stmt[i], s.type[i], s.info[i], s.flag[i] = stmts[i], Any, C.NoCallInfo(), UInt32(0); end
        cfg = C.CFG(C.BasicBlock[C.BasicBlock(C.StmtRange(first(r), last(r)), Int[p...], Int[q...]) for (r, p, q) in bbs], Int[first(b[1]) for b in bbs[2:end]])
        ir = C.IRCode(s, cfg, C.DebugInfoStream(s.line), Any[], Expr[], C.VarState[])
        c = BC.CFn(1, "c", :checked, some_ledger().entry)
        for (ops, succs, handler, retidx) in blocks
            b = BC.Block(handler)
            for (i, k) in ops; push!(b.ops, BC.Op(BC.OP_READ, i, k, 0, Int[], 0)); end
            append!(b.succs, succs); b.retidx = retidx; b.term = isempty(succs) ? BC.TERM_RET : BC.TERM_GOTO
            push!(c.blocks, b)
        end
        r = texts(w -> BC.account_flow!(w, c, ir))
        @test all(contains(": A10 "), r)
        return isempty(r) ? "" : join(sort!([split(split(x, ": A10 ")[2], ": ")[2] for x in r]), "; ")
    end
    line = Any[1, 2, 3, Return(1)]
    one = [(1:4, (), ())]
    at(is...) = Tuple{Int,Int}[(i, 0) for i in is]
    @test flow(line, one, [(at(1, 2, 3), (), 0, 4)]) == "" && flow(line, one, [(at(2), (), 0, 4)]) == "" && flow(line, one, [(at(1), (2,), 0, 0), (at(3), (), 0, 4)]) == ""
    @test flow(line, one, []) == "no blocks" && flow(line, one, [(at(0), (), 0, 4)]) == "an operation without a statement" && flow(line, one, [(at(5), (), 0, 4)]) == "an operation without a statement"
    @test flow(line, one, [(at(2, 1), (), 0, 4)]) == "in the code, statement 1 can come after the start, but not in the blocks; in the code, statement 2 can come after statement 1, but not in the blocks; in the code, statement 4 can come after statement 2, but not in the blocks"
    @test flow(line, one, [(at(1), (2,), 0, 0), ([], (), 0, 0), (at(3), (), 0, 4)]) == "in the code, statement 3 can come after statement 1, but not in the blocks"
    # an end that is no `return` means nothing, and neither does the number of a statement in a block that goes on
    @test flow(line, one, [(at(1), (2,), 0, 2), (at(3), (), 0, 4)]) == "" && flow(line, one, [(at(1), (), 0, 0)]) == "" && flow(line, one, [(at(1, 2, 3), (), 0, 99)]) == ""
    # a `return` that no block has: nothing comes after it, not even the next basic block
    @test flow(Any[Return(1), 1, Return(1)], [(1:1, (), ()), (2:3, (), ())], [([], (2,), 0, 0), (at(2), (), 0, 3)]) == "" && flow(Any[Return(1), 1, Return(1)], [(1:1, (), ()), (2:3, (), ())], [([], (), 0, 0), (at(2), (), 0, 3)]) == ""
    # the code goes behind its end
    @test flow(Any[1], [(1:1, (), ())], [(at(1), (), 0, 0)]) == ""
    # blocks that lead to nothing that exists, and in circles
    @test flow(line, one, [(at(1), (0, 99, 2), 0, 0), ([], (1, 2, 3), 0, 0), (at(3), (), 0, 4)]) == ""
    # a loop in the code, without operations
    loop = Any[1, IfNot(true, 4), Goto(2), Return(1)]
    bbs = [(1:1, (), (2,)), (2:2, (1, 3), (3, 4)), (3:3, (2,), (2,)), (4:4, (2,), ())]
    @test flow(loop, bbs, [([], (), 0, 4)]) == "" && flow(loop, bbs, [(at(1), (), 0, 0)]) == ""
    # phi nodes: 2 and 3 are in the basic block 2, and come from 1 (once) and 3 (then in a loop)
    phis = Any[1, Core.PhiNode(Int32[1, 3], Any[1, 2]), Core.PhiNode(Int32[1, 3], Any[1, 2]), IfNot(true, 4), Goto(2), Return(1)]
    bbs = [(1:1, (), (2,)), (2:4, (1, 3), (3, 4)), (5:5, (2,), (2,)), (6:6, (2,), ())]
    good = [([], (2,), 0, 0), ([(2, 1), (3, 1)], (3,), 0, 0), ([], (4, 5), 0, 0), ([(2, 3), (3, 3)], (3,), 0, 0), ([], (), 0, 6)]
    @test flow(phis, bbs, good) == "" && flow(phis, bbs, [([(2, 2)], (), 0, 6)]) == "an operation of a phi node for a way that does not exist"
    @test flow(phis, bbs, [good[1], ([(2, 1)], (3,), 0, 0), good[3:5]...]) == ""
    @test flow(phis, bbs, [good[1], good[2], ([], (5,), 0, 0), good[4], good[5]]) == "in the code, a phi node can come after a phi node, but not in the blocks; in the code, a phi node can come after a phi node, but not in the blocks"
    @test flow(phis, bbs, [([], (3,), 0, 0), good[2:5]...]) == "in the code, a phi node can come after the start, but not in the blocks"
    @test flow(phis, bbs, [good[1:3]..., good[4], ([], (), 0, 0)]) == "" && flow(phis, bbs, [good[1:2]..., ([], (4,), 0, 0), good[4], good[5]]) == "in the code, statement 6 can come after a phi node, but not in the blocks; in the code, statement 6 can come after a phi node, but not in the blocks"
    # a handler: statements 2 and 3 are in the `try`, whose handler is statement 5
    tries = Any[Enter(3), 1, 2, Expr(:leave, S(1)), Goto(4), 3, Return(1)]
    bbs = [(1:1, (), (2, 3)), (2:5, (1,), (4,)), (6:6, (0,), (4,)), (7:7, (2, 3), ())]
    good = [([], (2,), 0, 0), (at(2, 3), (4,), 3, 0), (at(6), (4,), 0, 0), ([], (), 0, 7)]
    @test flow(tries, bbs, good) == ""
    # the handler is another block, or a block has one that the code does not have, or has none
    @test flow(tries, bbs, [good[1], (at(2, 3), (4,), 4, 0), good[3], good[4]]) == "in the code, statement 6 can come after statement 2, but not in the blocks; in the code, statement 6 can come after statement 3, but not in the blocks"
    @test flow(tries, bbs, [good[1], (at(2, 3), (4,), 0, 0), good[3], good[4]]) |> contains("another handler") && flow(tries, bbs, [good[1], good[2], (at(6), (4,), 4, 0), good[4]]) == "another handler" && flow(tries, bbs, [good[1:3]..., ([], (), 3, 7)]) == "another handler"
end

@testset "account: the walk" begin
    BC = BorrowCoreTest.CORE[]
    L = some_ledger()
    said(M, mi=L.entry.mi) = String[split(r.text, ": "; limit=2)[2] for r in audit(M, mi)]
    @test said(L) == []
    M = copy_ledger(L); empty!(M.order)
    @test "A2 program: the first body is not the entry point" in said(M)
    # the same body, once more, and only in one of the lists
    M = copy_ledger(L); old = M.order[1]
    new = M.order[1] = BC.KFn(old.key, 1, old.ir); append!(new.tickets, old.tickets); new.cfn = old.cfn
    @test said(M) == ["A2 program: body 1 is not in both lists of bodies"]
    M.fns[old.key] = new; @test said(M) == []
    # the entry point is there, but it is not the first one
    P = make_ledger(MM.calls, Tuple{Int})
    M = BC.Ledger(P.world, P.entry, P.table)
    for k in 2:-1:1
        f = BC.KFn(P.order[k].key, 3 - k, P.order[k].ir); append!(f.tickets, P.order[k].tickets); f.cfn = P.order[k].cfn
        push!(M.order, f); push!(M.cfns, f.cfn); M.fns[f.key] = f
    end
    @test length(P.order) == 2
    @test said(M, P.entry.mi) == ["A2 program: the first body is not the entry point"]
    # what is wrong with a body is said with its name, if it has one
    M = copy_ledger(L); M.cfns[1] = M.order[1].cfn = BC.CFn(1, "another_name", :checked, L.entry)
    @test "A10 another_name: no blocks" in said(M)
    M = copy_ledger(L); M.order[1].cfn = nothing
    @test said(M) == [string("A9 ", BC.cfn_name(L.entry, 1), ": it was not translated")]
    # a function that is not in the ledger's list
    M = copy_ledger(L); M.order[1].cfn = copy_ledger(L).cfns[1]
    @test said(M) == [string("A9 ", M.cfns[1].name, ": it was not translated")]
    # a method that calls itself is looked at once
    M = make_ledger(PM.sums, Tuple{Int})
    @test audit(M) == [] && length(M.order) < 10
end

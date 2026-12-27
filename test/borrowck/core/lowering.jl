# What lower.jl and solve.jl make of programs: the rules that are violated, for things that the hand-written ledgers do not have.
# It is run like signatures.jl.
using Test
@isdefined(own_rules) || include("signatures.jl")
@isdefined(TICKET_LEDGERS) || include("corpus/ledgers.jl")

# with `random=N`, more of the random operations
const RANDOM_LEDGERS = (i = findfirst(startswith("random="), ARGS); i === nothing ? 2000 : parse(Int, ARGS[i][8:end]))
const V2 = Tuple{Vector{Int},Vector{Int}}
# `t[1]` is a call of a method for any index, and the result of a call is one variable. So it links the parts of `t`, but these functions do not.
const PICK = "@own ret=:a first_(a, b) = a\n@own ret=:b second_(a, b) = b\n"
# (what it is about, the rules, the types of the arguments of `f`, the program)
const LOWERING = [
    # tuples, closures and immutable objects are represented by their parts
    ("swap", [], V2, "@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = ((a, b) = (w, v); b[1] = a[1]; 1)"),
    ("swap, the other one", [:read_only], V2, "@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = ((a, b) = (w, v); a[1] = b[1]; 1)"),
    ("a part is the result", [], V2, PICK * "@own ret=:w f(v::Vector{Int}, w::Vector{Int}) = (t = (v, w); second_(t...))"),
    ("a part is the result, the wrong one", [:signature], V2, PICK * "@own ret=:v f(v::Vector{Int}, w::Vector{Int}) = (t = (v, w); second_(t...))"),
    ("a part of a part", [], Tuple{Vector{Int},Vector{Int},Vector{Int}},
        PICK * "@own ret=:w f(v::Vector{Int}, w::Vector{Int}, u::Vector{Int}) = (h(a, t) = second_(t...); h(v, (u, w)))"),
    ("an element of a tuple links the parts", [:signature], V2, "@own ret=:v f(v::Vector{Int}, w::Vector{Int}) = (t = (v, w); t[1])"),
    ("the whole is the result", [:signature], V2, "@own ret=:v f(v::Vector{Int}, w::Vector{Int}) = (v, w)"),
    ("a closure with two objects", [], V2, "@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (g = i -> (v[i] = w[i]; nothing); g(1); 1)"),
    ("a closure with two objects, the wrong one", [:read_only], V2, "@own w=:mut f(v::Vector{Int}, w::Vector{Int}) = (g = i -> (v[i] = w[i]; nothing); g(1); 1)"),
    ("a tuple as argument of a function without signature", [], V2, "@own v=:mut h(v, w) = (v[1] = w[1]; 1)\n@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (g(t) = h(t...); g((v, w)))"),
    ("a tuple as argument of a function without signature, the wrong part", [:read_only], V2,
        "@own v=:mut h(v, w) = (v[1] = w[1]; 1)\n@own w=:mut f(v::Vector{Int}, w::Vector{Int}) = (g(t) = h(t...); g((v, w)))"),
    ("one object twice in a tuple", [], Tuple{Int}, "@borrowck f(n::Int) = (g(t) = (t[1][1] = t[2][1]; 1); v = [n]; g((v, v)))"),
    ("a part is given up, the other one is used", [], Tuple{Int},
        "@borrowck f(n::Int) = (v = [n]; w = [n]; g = i -> v[i] + w[i]; x = g(1); drop!(v); x + w[1])"),
    ("a part is given up and used", [:use_after_move], Tuple{Int}, PICK * "@borrowck f(n::Int) = (t = ([n], [n]); drop!(first_(t...)); second_(t...); first_(t...)[1])"),
    ("a part is given up, the whole is used", [:use_after_move], Tuple{Int}, PICK * "@borrowck f(n::Int) = (t = ([n], [n]); drop!(first_(t...)); move(t)[2][1])"),
    ("the whole is given up", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (t = ([n], [n]); drop!(t); t[2][1])"),
    ("a tuple with an unknown index", [:signature], Tuple{Vector{Int},Vector{Int},Int}, "@own ret=:v f(v::Vector{Int}, w::Vector{Int}, i::Int) = (t = (v, w); t[i])"),
    ("one of two tuples", [:signature], Tuple{Vector{Int},Vector{Int},Bool}, PICK * "@own ret=:v f(v::Vector{Int}, w::Vector{Int}, c::Bool) = (t = c ? (v, w) : (w, v); first_(t...))"),
    ("one of two tuples with the same parts", [], Tuple{Vector{Int},Vector{Int},Bool}, PICK * "@own ret=:v f(v::Vector{Int}, w::Vector{Int}, c::Bool) = (t = c ? (v, w) : (v, w); first_(t...))"),
    ("a mutable object is not split", [:signature], V2, "mutable struct M; a::Vector{Int}; b::Vector{Int}; end\n@own ret=:v f(v::Vector{Int}, w::Vector{Int}) = M(v, w).a"),
    ("a new object of the user, from new arrays", [], Tuple{Int}, "struct S; a::Vector{Int}; b::Vector{Int}; end\n@borrowck f(n::Int) = (s = S([n], [n]); s.a[1] = s.b[1]; s)"),
    ("the constructor links its arguments, as a call has only one result", [:signature], V2,
        "struct S; a::Vector{Int}; b::Vector{Int}; end\n@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (s = S(v, w); s.a[1] = s.b[1]; 1)"),
    # `f(x...)` and varargs
    ("splat", [], V2, "@own v=:mut g(v::Vector{Int}, k::Int, w::Vector{Int}) = (v[1] = w[k]; 1)\n@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (t = (1, w); g(v, t...))"),
    ("splat, in another order", [:read_only], V2, "@own v=:mut g(v::Vector{Int}, k::Int, w::Vector{Int}) = (v[1] = w[k]; 1)\n@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (t = (1, v); g(w, t...))"),
    ("splat of a moved object", [:use_after_move], Tuple{Int}, "@own v=:move g(v::Vector{Int}, w::Vector{Int}) = w[1]\n@borrowck f(n::Int) = (v = [n]; t = (v, [n]); g(t...) + v[1])"),
    ("one object twice, by splat", [:aliased_arguments], Tuple{Int}, "@own v=:mut g(v::Vector{Int}, w::Vector{Int}) = (v[1] = w[1]; 1)\n@borrowck f(n::Int) = (v = [n]; t = (v, v); g(t...))"),
    ("varargs without a signature are one argument", [:signature], V2, "@own v=:mut f(v::Vector{Int}, w::Vector{Int}) = (g(xs...) = (xs[1][1] = xs[2][1]; 1); g(v, w))"),
    ("varargs of numbers", [], Tuple{Int}, "@borrowck f(n::Int) = (g(xs...) = xs[1]; g(n, n) + g(1))"),
    # loops
    ("a new object in each iteration", [], Tuple{Int}, "@borrowck f(n::Int) = (s = 0; for i in 1:n; v = [i]; s += v[1]; drop!(v); end; s)"),
    ("given up in each iteration", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; for i in 1:n; drop!(v); end; 1)"),
    ("given up and replaced", [], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; for i in 1:n; drop!(v); v = [i]; end; v)"),
    ("given up in one branch", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; n > 1 && drop!(v); v[1])"),
    ("two objects change places in a loop", [], Tuple{Int}, "@borrowck f(n::Int) = (a = [n]; b = [1]; for i in 1:n; (a, b) = (b, a); end; a[1] + b[1])"),
    ("change places in a loop, then one is given up", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (a = [n]; b = [1]; for i in 1:n; (a, b) = (b, a); end; drop!(a); b[1])"),
    ("the first statement is in a loop", [], Tuple{Vector{Int}}, "@own v=:mut f(v::Vector{Int}) = (while true; v[1] += 1; v[1] > 9 && return 1; end)"),
    ("moved to itself", [], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; for i in 1:n; v = move(v); end; v)"),
    ("linked in an earlier iteration", [:use_after_move], Tuple{Int},
        "mutable struct N; v::Vector{Int}; end\n@borrowck f(n::Int) = (b = N([1]); v = [n]; for i in 1:n; b.v = v; end; drop!(b); v[1])"),
    # union splitting
    ("two cases", [], Tuple{Union{Nothing,Vector{Int}}}, "@borrowck g(x::Nothing) = 0\n@borrowck g(x::Vector{Int}) = x[1]\n@borrowck f(x::Union{Nothing,Vector{Int}}) = g(x)"),
    ("one case takes the object", [:use_after_move], Tuple{Int},
        "@borrowck g(x::Nothing) = 0\n@own x=:move g(x::Vector{Int}) = x[1]\n@borrowck f(n::Int) = (x = n > 1 ? [n] : nothing; g(x); x === nothing ? 1 : x[1])"),
    ("one case has a new result, the other not", [], Tuple{Int},
        "@own ret=:x g(x::Vector{Float64}) = x\n@borrowck g(x::Vector{Int}) = [1.0]\n@borrowck f(n::Int) = (x = n > 1 ? [n] : [1.0]; y = g(x); y[1])"),
    ("one case has a new result, the other not, and the argument is given up", [:use_after_move], Tuple{Int},
        "@own ret=:x g(x::Vector{Float64}) = x\n@borrowck g(x::Vector{Int}) = [1.0]\n@borrowck f(n::Int) = (x = n > 1 ? [n] : [1.0]; y = g(x); drop!(x); y[1])"),
    # handlers
    ("a handler uses an argument", [], Tuple{Vector{Int},Int}, "@borrowck f(v::Vector{Int}, i::Int) = try; v[i]; catch; v[1]; end"),
    ("a handler uses what was given up", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; w = [n]; try; drop!(v); w[n]; catch; v[1]; end)"),
    ("a handler in a loop", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; for i in 1:n; try; v[i]; catch; drop!(v); end; end; 1)"),
    ("nothing is given up outside of the `try`", [], Tuple{Int}, "@borrowck f(n::Int) = (w = [n]; x = try; w[n]; catch; 0; end; drop!(w); x)"),
    # what everybody can reach
    ("a global in a tuple", [:shared_state], Tuple{Int}, "const G = [1]\n@borrowck f(n::Int) = (t = (G, n); t[2])"),
    ("a global as an argument", [:shared_state], Tuple{Int}, "const G = [1]\n@borrowck f(n::Int) = G[n]"),
    # signatures that nobody wrote
    ("a closure returns its argument", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (g(x) = x; v = [n]; w = g(v); drop!(v); w[1])"),
    ("a closure returns one of two", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (g(x, y) = n > 1 ? x : y; v = [n]; w = [n]; u = g(v, w); drop!(w); u[1])"),
    ("a closure gives up its argument", [:not_owned], Tuple{Vector{Int}}, "@borrowck f(v::Vector{Int}) = (g(x) = (drop!(x); 1); g(v))"),
    ("a closure gives up what it captured", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; g() = (drop!(v); 1); g(); g())"),
    ("a closure stores one argument in the other", [:use_after_move], Tuple{Int},
        "mutable struct N; v::Vector{Int}; end\n@borrowck f(n::Int) = (g(x, y) = (x.v = y; nothing); b = N([1]); v = [n]; g(b, v); drop!(v); b.v[1])"),
    ("the result of a call is a tuple of the arguments", [:use_after_move], Tuple{Int},
        PICK * "@borrowck f(n::Int) = (g(x, y) = (x, y); v = [n]; w = [n]; t = g(v, w); drop!(v); second_(t...)[1])"),
    ("the result of a call is a tuple of new objects", [], Tuple{Int}, PICK * "@borrowck f(n::Int) = (g(k) = ([k], [k]); t = g(n); second_(t...)[1])"),
    ("a callee links two arguments of a function with a signature", [:signature], Tuple{Vector{Vector{Int}},Vector{Int}},
        "@own v=:mut w=into(v) g(v, w) = (v[1] = w; 1)\n@own v=:mut w=:mut f(v::Vector{Vector{Int}}, w::Vector{Int}) = g(v, w)"),
    ("a callee links two arguments, as the signature says", [], Tuple{Vector{Vector{Int}},Vector{Int}},
        "@own v=:mut w=into(v) g(v, w) = (v[1] = w; 1)\n@own v=:mut w=into(v) f(v::Vector{Vector{Int}}, w::Vector{Int}) = g(v, w)"),
    ("the second argument is changed, and then linked with the first", [:read_only, :signature], V2,
        "@borrowck f(v::Vector{Int}, w::Vector{Int}) = (g(x, y) = (y[1] = 1; z = isempty(x) ? x : y; z[1]); g(v, w))"),
    ("a new result or the argument", [:signature], Tuple{Vector{Int}}, "@borrowck f(v::Vector{Int}) = (g(x) = isempty(x) ? [1] : x; g(v))"),
    ("a new result or the argument, with a signature", [], Tuple{Vector{Int}}, "@own ret=:v f(v::Vector{Int}) = isempty(v) ? [1] : v"),
]

# A variable that is assigned in a `try` and read after an exception. The kernel refuses this before anything is translated, see `same_in_try`. Without this rule, the solver has to be right about it
const IN_TRY = [
    ("a handler uses what was replaced", [], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; w = [n]; try; w[n]; v = [2]; w[n + 1]; catch; end; v[1])"),
    ("a handler uses what was given up and replaced too late", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; w = [n]; try; drop!(v); w[n]; v = [2]; w[n + 1]; catch; end; v[1])"),
    ("a handler uses one of two objects, then both", [:use_after_move], Tuple{Int}, "@borrowck f(n::Int) = (v = [n]; w = [n]; x = v; try; w[n]; x = w; w[n + 1]; catch; drop!(x); end; w[1] + v[1])"),
    ("a tuple in a handler", [], Tuple{Int}, "@borrowck f(n::Int) = (t = ([n], [n]); u = [n]; try; u[n]; t = ([1], [2]); u[n + 1]; catch; end; t[1][1])"),
]

@testset "lowering and solver" begin
    if own_is_stub()
        @test_skip false
    else
        BC = BorrowCoreTest.CORE[]
        @testset "$what" for (what, rules, types, source) in LOWERING
            r = own_program(source, types)
            @test (r.status === :solved ? Symbol[] : r.status === :violations ? sort!(BorrowCoreTest.rules(r)) : r) == rules
            r.ledger === nothing && continue
            L = r.ledger
            isempty(L.cfns) && continue
            # messages can be made, and `solve!` gives the same again for the same operations
            for c in L.cfns, v in c.violations
                @test invokelatest(BC.message, L, c, v) isa String
            end
            for c in L.cfns
                c.status === :trusted && continue
                @test !any(b -> 1 in b.succs || b.handler == 1, c.blocks)
                # what is usable without need is never less than what the rules allow: nobody can add a variable
                @test all(b -> all(v -> 1 <= v <= length(c.vars), b.usable), c.blocks)
            end
            # the second look agrees
            rs = invokelatest(BC.verify, L)
            any(x -> endswith(x.text, "not written yet"), rs) || r.status !== :solved || @test rs == []
        end
    end
    # messages and lints
    if !own_is_stub()
        text(r, what) = [string(v.rule, " ", invokelatest(BorrowCoreTest.CORE[].statement_line, r.ledger, c, v.idx), " ",
            invokelatest(BorrowCoreTest.CORE[].message, r.ledger, c, v)) for c in r.ledger.cfns for v in getfield(c, what)]
        r = own_program("@borrowck function f(n::Int)\n v = [n]\n w = move(v)\n u = v[1]\n return w\n end", Tuple{Int})
        @test text(r, :violations) == ["use_after_move 4 `v` is used after it was moved to `move` (that was in line 3)"]
        r = own_program("@own v=:mut function f(v::Vector{Int})\n w = borrow_mut(v)\n v[1] = 1\n w[1]\n end", Tuple{Vector{Int}})
        @test r.status === :solved
        @test text(r, :lints) == ["exclusive_borrow 3 the object is used while the exclusive borrow `w` of it is still needed (that was in line 2)"]
        r = own_program("@own v=:mut function f(v::Vector{Int})\n w = borrow_mut(v)\n w[1] = 1\n v[1]\n end", Tuple{Vector{Int}})
        @test r.status === :solved && isempty(text(r, :lints))
    end
end

# Random operations: whatever `solve!` has no objection to satisfies the rules, by the second look
using Random: Xoshiro
function random_ledger(BC::Module, L, rng)
    nf = rand(rng, 1:4)
    sizes = [(rand(rng, 1:6), rand(rng, 0:3)) for _ in 1:nf]
    for f in 1:nf
        nv, np = sizes[f]
        np = min(np, nv)
        annotated = rand(rng, Bool)
        params = Any[rand(rng) < 0.15 ? 0 : (i => annotated ? rand(rng, [BC.MODE_B, BC.MODE_M, BC.MODE_V]) : BC.MODE_B) for i in 1:np]
        add_cfn!(BC, L, "f$f", nv, params...; annotated)
    end
    for c in L.cfns
        nv, nb = length(c.vars), rand(rng, 1:5)
        groups = Int[i for i in eachindex(c.params) if c.params[i] != 0]
        returns = rand(rng, Bool)
        c.ret = !returns ? BC.RET_NONE : c.annotated && !isempty(groups) && rand(rng, Bool) ? rand(rng, groups) : BC.RET_NEW
        for b in 1:nb
            ops = Any[]
            for _ in 1:rand(rng, 0:4)
                k, v, w, d, idx = rand(rng, 1:9), rand(rng, 1:nv), rand(rng, 1:nv), rand(rng, 1:nv), 10b + length(ops)
                push!(ops, k <= 2 ? BC.Op(BC.OP_ALLOC, idx, d, rand(rng, Bool) ? [v] : Int[]) : k == 3 ? BC.Op(BC.OP_COPY, idx, d, [v]) :
                    k == 4 ? BC.Op(BC.OP_LOAD, idx, d, [v]) : k == 5 ? BC.Op(BC.OP_STORE, idx, 0, [v, w]) : k == 6 ? BC.Op(BC.OP_READ, idx, 0, [v]) :
                    k == 7 ? BC.Op(BC.OP_WRITE, idx, 0, [v]) : k == 8 && rand(rng, Bool) ? BC.Op(BC.OP_RELEASE, idx, 0, [v]) :
                    random_call(BC, L, rng, idx, nv))
            end
            term = nb == b ? BC.TERM_RET : rand(rng, [BC.TERM_GOTO, BC.TERM_GOTO, BC.TERM_RET, BC.TERM_THROW])
            succs = term === BC.TERM_GOTO && nb > 1 ? unique(rand(rng, 2:nb, rand(rng, 1:2))) : Int[]
            isempty(succs) && term === BC.TERM_GOTO && (term = BC.TERM_THROW)
            add_block!(BC, c, succs, term, term === BC.TERM_RET && returns ? rand(rng, 1:nv) : 0, ops...; handler=nb > 1 && rand(rng) < 0.3 ? rand(rng, 2:nb) : 0)
        end
    end
end
function random_call(BC::Module, L, rng, idx::Int, nv::Int)
    f = rand(rng, eachindex(L.cfns))
    args = Int[p == 0 || rand(rng) < 0.1 ? 0 : rand(rng, 1:nv) for p in L.cfns[f].params]
    # the functions have no blocks yet, so whether they have a result is found out below
    return BC.Op(BC.OP_CALL, idx, 0, args; fn=f)
end

@testset "random operations" begin
    BC = BorrowCoreTest.CORE[]
    rng = Xoshiro(1)
    nothing_wrong, wrong = 0, 0
    if any(r -> endswith(r.text, "not written yet"), invokelatest(BC.verify_rules, op_ledger(first(OP_LEDGERS))))
        @test_skip false
    else
        for i in 1:RANDOM_LEDGERS
            L = invokelatest(op_ledger, OpExample("random", (BC, L) -> random_ledger(BC, L, rng), Symbol[]))
            # give a result to some calls
            for c in L.cfns, b in c.blocks, (j, op) in enumerate(b.ops)
                op.kind === BC.OP_CALL && L.cfns[op.fn].ret != BC.RET_NONE && rand(rng, Bool) &&
                    (b.ops[j] = invokelatest(() -> BC.Op(BC.OP_CALL, op.idx, rand(rng, 1:length(c.vars)), op.args; fn=op.fn)))
            end
            invokelatest(BC.solve!, L)
            rs = invokelatest(BC.verify_rules, L)
            if invokelatest(BC.violated, L)
                wrong += 1
                # the violation is one of the rules, and not of the form
                isempty(rs) && @test (i, "a violation that the second look does not see", [v.text for c in L.cfns for v in c.violations]) === nothing
            else
                nothing_wrong += 1
                isempty(rs) || @test (i, [r.text for r in rs]) === nothing
            end
        end
        @test wrong > 0 && nothing_wrong > RANDOM_LEDGERS ÷ 50
    end
    println("random operations: $nothing_wrong without a violation, $wrong with one")
end

@testset "a variable that is assigned in a `try`" begin
    if !own_is_stub()
        for (what, rules, types, source) in IN_TRY
            @test (what, BorrowCoreTest.phrases(own_program(source, types))) == (what, [:native])
        end
        old = "            to in live[b] && return false\n"
        text = read(joinpath(BorrowCoreTest.COREDIR, "interface.jl"), String)
        @test count(old, text) == 1
        path = joinpath(mktempdir(), "interface.jl")
        write(path, replace(text, old => ""))
        load_core("interface.jl" => path)
        for (what, rules, types, source) in IN_TRY
            r = own_program(source, types)
            @test (what, r.status === :solved ? Symbol[] : r.status === :violations ? sort!(BorrowCoreTest.rules(r)) : r) == (what, rules)
        end
        load_core()
    end
end

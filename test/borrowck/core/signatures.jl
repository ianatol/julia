# T10: signatures. The names in `@own`, for every kind of definition and every name of an argument, and what a wrong signature leads to.
#
#     julia test/borrowck/core/signatures.jl [file=path ...]
#
# `file=path` takes a part of the core from somewhere else, for example `gate.jl=/tmp/gate.jl`. Also a part of `runcore.jl`, if that includes it.
# The macros are those of base/borrowck_own.jl, which are not used by Base yet.
using Test
if !@isdefined(BorrowCoreTest)
    include("core.jl")
    using .BorrowCoreTest
    load_core((String(a) => String(b) for (a, b) in split.(filter(contains(".jl="), ARGS), '='; limit=2))...)
end
@isdefined(stage1_table) || include("corpus/rows1.jl")

module OwnMacros
include(joinpath(@__DIR__, "..", "..", "..", "base", "borrowck_own.jl"))
end

# The report about `f(types...)` of this source
function own_program(source::String, types::Type)
    mod = Module(:OwnProgram)
    Core.eval(mod, :(using Base: borrow_mut, drop!, move; const var"@own" = $(OwnMacros.var"@own"); const var"@borrowck" = $(OwnMacros.var"@borrowck")))
    Base.include_string(mod, source, "own")
    return invokelatest(() -> run_check(mod.f, types, stage1_table(); upto=:solve))
end
own_is_stub() = any(x -> x[3].phrase === :internal, own_program("@borrowck f() = 1", Tuple{}).refusals)

# What `f` leads to: `Symbol[]` if there is nothing wrong, or the rules
function own_rules(source::String, types::Type=Tuple{Int})
    r = own_program(source, types)
    r.status === :solved && return Symbol[]
    r.status === :violations && return sort!(BorrowCoreTest.rules(r))
    return r
end

const OWN_NAMES = ["v", "self", "ret_", "trusted", "borrow", "into", "x′", "f", "var\"a b\"", "var\"#v\""]

# (what it is, the definition with `NAME` for an argument that `BODY` is about, and the call of it with the argument `ARG`)
const OWN_FORMS = [
    ("a function", "g(NAME::Vector{Int}, k::Int) = BODY", "g(ARG, 1)"),
    ("a long function", "function g(k::Int, NAME::Vector{Int})\n BODY\n end", "g(1, ARG)"),
    ("a function with a type parameter", "g(NAME::Vector{T}, k::T) where {T<:Integer} = BODY", "g(ARG, 1)"),
    ("a function with a type for its result", "g(NAME::Vector{Int})::OUT = BODY", "g(ARG)"),
    ("a macro before the definition", "@inline g(NAME::Vector{Int}) = BODY", "g(ARG)"),
    ("a default value", "g(NAME::Vector{Int}, k::Int=1) = BODY", "g(ARG)"),
    ("a keyword argument", "g(NAME::Vector{Int}; k::Int=1) = BODY", "g(ARG)"),
    ("a functor", "(c::Functor)(NAME::Vector{Int}) = BODY", "Functor(1)(ARG)"),
    ("a functor without a name", "(::Functor)(NAME::Vector{Int}) = BODY", "Functor(1)(ARG)"),
    ("a functor with a type parameter", "(c::PFunctor{T})(NAME::Vector{Int}) where {T} = BODY", "PFunctor(1)(ARG)")]
const OWN_START = "struct Functor; n::Int; end\nstruct PFunctor{T}; n::T; end\nmutable struct Box; v::Vector{Int}; end\n"

own_definition(form, sig, name, body, out="Int") = string(OWN_START, "@own ", sig, " ", replace(form[2], "NAME" => name, "BODY" => body, "OUT" => out), "\n")
own_f(form, rest) = string("@borrowck f(n::Int) = (a = [n]; ", replace(rest, r"CALL\((\w+)\)" => s -> replace(form[3], "ARG" => match(r"\((\w+)\)", s)[1])), ")\n")

@testset "T10: signatures" begin
    if own_is_stub()
        @test_skip false
    else
        @testset "$(form[1]), argument $name" for form in OWN_FORMS, name in OWN_NAMES
            # `ret=:name` and modes are symbols, so a name with a space has to be a symbol too
            sym = startswith(name, "var") ? "Symbol($(name[4:end]))" : ":$name"
            write_, read_ = "($name[1] = 2; 1)", "$name[1]"
            has_symbol = !startswith(name, "var")
            if name != "trusted"
                @test own_rules(own_definition(form, "$name=:mut", name, write_) * own_f(form, "CALL(a) + a[1]")) == []
                @test own_rules(own_definition(form, "$name=:borrow", name, write_) * own_f(form, "CALL(a)")) == [:read_only]
                @test own_rules(own_definition(form, "$name=:move", name, read_) * own_f(form, "CALL(a)")) == []
                # moved, and then used
                @test own_rules(own_definition(form, "$name=:move", name, read_) * own_f(form, "CALL(a) + a[1]")) == [:use_after_move]
                # said twice
                @test own_rules(own_definition(form, "$name=:mut $name=:mut", name, write_) * own_f(form, "CALL(a)")) == [:signature]
                @test own_rules(own_definition(form, "$name=:owned", name, read_) * own_f(form, "CALL(a)")) == [:signature]
            end
            @test own_rules(own_definition(form, "", name, read_) * own_f(form, "CALL(a) + a[1]")) == []
            if has_symbol
                @test own_rules(own_definition(form, "ret=$sym", name, name, "Vector{Int}") * own_f(form, "b = CALL(a); b[1] + a[1]")) == []
                # the result is not new, so that the caller cannot give it away without `a`
                @test own_rules(own_definition(form, "ret=$sym", name, name, "Vector{Int}") * own_f(form, "b = CALL(a); drop!(b); a[1]")) == [:use_after_move]
                @test own_rules(own_definition(form, "ret=:fresh", name, name, "Vector{Int}") * own_f(form, "b = CALL(a); b[1]")) == [:signature]
                @test own_rules(own_definition(form, "ret=:static", name, name, "Vector{Int}") * own_f(form, "b = CALL(a); b[1]")) == [:signature]
            end
            # a name that is not there
            @test own_rules(own_definition(form, "no_such_name=:mut", name, read_) * own_f(form, "CALL(a)")) == [:signature]
            @test own_rules(own_definition(form, "ret=:no_such_name", name, name, "Vector{Int}") * own_f(form, "b = CALL(a); b[1]")) == [:signature]
        end
        # `self` is only a name for the called object
        mut = "mutable struct Counter; n::Int; end\n"
        call = "@borrowck f(n::Int) = (c = Counter(n); c(1) + c(2))\n"
        for def in ("(c::Counter)(k::Int) = (c.n += k; c.n)", "function (c::Counter)(k::Int)::Int\n c.n += k\n return c.n\n end",
                    "@inline (c::Counter)(k::T) where {T<:Integer} = (c.n += k; c.n)")
            @test own_rules(string(mut, "@own self=:mut ", def, "\n", call)) == []
            @test own_rules(string(mut, "@own c=:mut ", def, "\n", call)) == []
            @test own_rules(string(mut, "@borrowck ", def, "\n", call)) == [:read_only]
            @test own_rules(string(mut, "@own k=:mut ", def, "\n", call)) == (occursin("k::Int", def) ? [:read_only, :signature] : [:read_only])
            @test own_rules(string(mut, "@own self=:mut c=:mut ", def, "\n", call)) == [:signature]
        end
        @test own_rules(string(mut, "@own self=:move (::Counter)(k::Int) = k\n@borrowck f(n::Int) = (c = Counter(n); c(1))")) == []
        @test own_rules(string(mut, "@own self=:move (::Counter)(k::Int) = k\n", call)) == [:use_after_move]
        # in anything else it is a name like others
        @test own_rules("@own self=:mut g(v::Vector{Int}) = (v[1] = 1; 1)\n@borrowck f(n::Int) = g([n])") == [:read_only, :signature]
        # an argument with this name wins
        @test own_rules(string(mut, "@own self=:mut (c::Counter)(self::Vector{Int}) = (self[1] = c.n; 1)\n@borrowck f(n::Int) = Counter(n)([n])")) == []
        @test own_rules(string(mut, "@own self=:mut (c::Counter)(self::Vector{Int}) = (c.n = 1; 1)\n@borrowck f(n::Int) = Counter(n)([n])")) == [:read_only]
        @test own_rules(string(mut, "@own self=:mut c=:mut (c::Counter)(self::Vector{Int}) = (c.n = 1; 1)\n@borrowck f(n::Int) = Counter(n)([n])")) == []
        # `ret` and `into` with `self`
        keep = "mutable struct Keep; v::Vector{Int}; end\n@borrowck f(n::Int) = (k = Keep([n]); w = [1]; k(w); k.v[1])\n"
        @test own_rules(string(keep, "@own self=:mut w=into(self) (k::Keep)(w::Vector{Int}) = (k.v = w; nothing)")) == []
        @test own_rules(string(keep, "@own w=:mut self=into(w) (k::Keep)(w::Vector{Int}) = (k.v = w; nothing)")) == []
        @test own_rules(string(keep, "@own self=:mut (k::Keep)(w::Vector{Int}) = (k.v = w; nothing)")) == [:read_only, :signature]
        @test own_rules(string(keep, "@own ret=:self (k::Keep)(w::Vector{Int}) = k")) == []
        @test own_rules(string(keep, "@own ret=:w (k::Keep)(w::Vector{Int}) = k")) == [:signature]
        # a closure with a signature. It has no name for what it captures, so it can only borrow that
        @test own_rules("@borrowck f(n::Int) = (u = [n]; @own(v=:mut, g(v::Vector{Int}) = (v[1] = u[1]; 1)); w = [2]; g(w) + w[1])") == []
        @test own_rules("@borrowck f(n::Int) = (u = [n]; @own(v=:mut, g(v::Vector{Int}) = (u[1] = v[1]; 1)); w = [2]; g(w) + w[1])") == [:read_only]
        # an argument without references. Only if this depends on a type parameter, or on a type that is not exact, a mode has no effect
        for (type, right) in (("Int", false), ("Union{Int,Nothing}", false), ("String", false), ("Tuple{Int,Bool}", false), ("Type", false), ("T", true), ("Integer", true), ("Any", true), ("Union{Int,Vector{Int}}", true)),
            mode in (":mut", ":move", ":borrow", "into(v)"), trusted in ("", "trusted=:test ")
            w = type == "T" ? "where T " : ""
            @test (type, mode, trusted, own_rules("@own $(trusted)k=$mode g(v::Vector{Int}, k::$type) $w= 1\n@borrowck f(n::Int) = g([n], $(type == "String" ? "\"a\"" : type == "Tuple{Int,Bool}" ? "(n, true)" : type == "Type" ? "Int" : "n"))")) ==
                (type, mode, trusted, right ? [] : [:signature])
        end
        # (`ret` is the result, also if an argument has this name)
        @test own_rules("@own ret=:fresh g(ret::Int) = [ret]\n@borrowck f(n::Int) = g(n)[1]") == []
        @test own_rules("@own k=:mut g(v::Vector{Int}, k::Int...) = 1\n@borrowck f(n::Int) = g([n], n)") == [:signature]
        @test own_rules("@own v=into(k) g(v::Vector{Int}, k::Int) = v[k]\n@borrowck f(n::Int) = g([n], n)") == [:signature]
        @test own_rules("@own ret=:k g(v::Vector{Int}, k::Int) = [k]\n@borrowck f(n::Int) = g([n], n)[1]") == [:signature]
        @test own_rules("@own ret=:static g(v::Vector{Int}) = v[1]\n@borrowck f(n::Int) = g([n])") == []
        # varargs are one argument
        @test own_rules("@own vs=:mut g(vs::Vector{Int}...) = (vs[1][1] = 1; 1)\n@borrowck f(n::Int) = (a = [n]; g(a, [1]) + a[1])") == []
        @test own_rules("@borrowck g(vs::Vector{Int}...) = (vs[1][1] = 1; 1)\n@borrowck f(n::Int) = (a = [n]; g(a, [1]) + a[1])") == [:read_only]
        @test own_rules("@own vs=:move g(vs::Vector{Int}...) = 1\n@borrowck f(n::Int) = (a = [n]; b = [n]; g(a, b); b[1])") == [:use_after_move]
        # trusted methods
        trusted(sig, call, args="v::Vector{Int}, w::Vector{Int}") =
            own_rules("@own trusted=:test $sig g($args) = Int(ccall(:abs, Cint, (Cint,), 1))\n@borrowck f(n::Int) = (a = [n]; b = [n]; $call)")
        @test trusted("v=:mut", "g(a, b); a[1]") == []
        @test trusted("v=:move", "g(a, b); a[1]") == [:use_after_move]
        @test trusted("v=:mut", "g(a, a); a[1]") == [:aliased_arguments]
        @test trusted("", "g(a, a); a[1]") == []
        @test trusted("v=:mut w=into(v)", "g(a, b); drop!(a); b[1]") == [:use_after_move]
        @test trusted("x=:mut", "g(a, b); a[1]") == [:signature]
        @test trusted("v=:move", "g(a, b); b[1]", "v::Vector{Int}...") == [:use_after_move]
        @test trusted("v=:mut", "g(a, b); b[1]", "v::Vector{Int}...") == []
        # the entry point
        @test own_rules("@own v=:mut f(v::Vector{Int}) = (v[1] = 1; nothing)", Tuple{Vector{Int}}) == []
        @test own_rules("@borrowck f(v::Vector{Int}) = (v[1] = 1; nothing)", Tuple{Vector{Int}}) == [:read_only]
        # methods that need a signature, and those that do not
        @test own_rules("g(n) = n\n@borrowck f(n::Int) = g(n)") == [:no_signature]
        @test own_rules("g(n; k=1) = n\n@borrowck f(n::Int) = g(n)") == [:no_signature]
        @test own_rules("g(n, k=1) = n\n@borrowck f(n::Int) = g(n)") == [:no_signature]
        @test own_rules("struct S; n::Int; end\nS(a, b) = S(a + b)\n@borrowck f(n::Int) = S(n, n).n") == [:no_signature]
        @test own_rules("struct S; n::Int; S(n) = new(n + 1); end\n@borrowck f(n::Int) = S(n).n") == [:no_signature]
        @test own_rules("struct S; n::Int; end\n@borrowck f(n::Int) = (g(x) = x + n; h = x -> g(x); S(h(1)).n)") == []
    end
end

@testset "the macros refuse what they do not know" begin
    for def in ("@own v f(v) = 1", "@own v=1 f(v) = 1", "@own v=into(1) f(v) = 1", "@own trusted=1 f(v) = 1", "@own 1", "@own()", "@own trusted=:a trusted=:b f(v) = 1")
        @test_throws Exception own_program(def * "\n", Tuple{Int})
    end
end

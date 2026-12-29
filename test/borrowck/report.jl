# This file is a part of Julia. License is MIT: https://julialang.org/license

# Tests of base/borrowck_report.jl and Compiler/src/ssair/borrowck/verdict.jl: `check_program` with both checkers, the text of its errors, and that whatever goes wrong
# in a checker is a refusal. Included by test/borrowck.jl, and can also be run alone.

module BorrowckReport
using Test
using Base: ProgramReport, ProgramCheckError, BorrowCheckDiagnostic, BorrowCheckSpan

const C = Base.Compiler
const Core2 = C.BorrowCore

text(x; context=IOContext(devnull)) = sprint(show, MIME("text/plain"), x; context)
# a program from a file, whose lines are shown
function program(source::String, name::String="program.jl"; dir=mktempdir())
    path = joinpath(dir, name)
    write(path, source)
    m = Module()
    Core.eval(m, :(using Base: @own, @borrowck, move, drop!, borrow, borrow_mut))
    Base.include(m, path)
    return m, path
end
function check_in(m::Module, name::Symbol=:f; world=Base.get_world_counter())
    f = invokelatest(getglobal, m, name)
    return check_program(f, Tuple{only(invokelatest(methods, f)).sig.parameters[2:end]...}; world)
end
codes(r::ProgramReport) = Symbol[d.code for d in r.diagnostics if d.level === :error]
function sound(r::ProgramReport)
    errors = count(d -> d.level === :error, r.diagnostics)
    @test (r.status === :no_violations) == (errors == 0) == isempty(r.violations)
    @test length(r.violations) == errors
    @test r.status in (:no_violations, :rejected, :refused)
    for d in r.diagnostics
        @test Base._borrowck_explanation(d.code) !== nothing && !isempty(d.message)
        @test d.kind in (:violation, :refusal, :internal) && d.level in (:error, :warning)
    end
    s = text(r)
    @test (errors == 0) == occursin("no violations found", s)
    # nothing but the colors is different
    @test replace(text(r; context=:color => true), r"\e\[[0-9;]*m" => "") == s
    return s
end

@testset "accepted by both" begin
    m, _ = program("""
        @noinline @borrowck g(n::Int) = n + 1
        @borrowck f(n::Int) = g(n) * 2
        """)
    r = check_in(m)
    s = sound(r)
    @test r.status === :no_violations && r.methods >= 2
    @test occursin("experimental", s) && occursin("not a guarantee", s) && !occursin("proven", s) && !occursin("error", s)
    @test repr(r) == "ProgramReport(f(Int64), :no_violations)"
    # an argument that has no method is an error of the caller
    @test_throws ArgumentError check_program(invokelatest(getglobal, m, :f), (String,))
    @test_throws ArgumentError check_program(sin, (Float64,); world=typemax(UInt))
end

@testset "the example for `$(x.code)`" for x in Base._BORROWCK_EXPLANATIONS
    if !isempty(x.wrong)
        r = check_in(program(x.wrong)[1])
        sound(r)
        @test unique(codes(r)) == [x.code]
        # and it is shown where it is
        @test all(d -> occursin(" | ", text(d)) && occursin("^", text(d)), r.diagnostics)
        @test r.status === (x.code in (:use_after_move, :aliased_arguments, :not_owned, :read_only, :signature, :shared_state, :bounds, :dangling_pointer, :finalizer) ? :rejected : :refused)
    end
    if !isempty(x.right)
        r = check_in(program(x.right)[1])
        @test r.status === :no_violations
        r.status === :no_violations || show(stderr, MIME("text/plain"), r)
    end
    s = sprint(Base.borrowck_explain, x.code)
    @test occursin(string("[", x.code, "]"), s) && occursin(x.text, s)
end
@testset "explanations" begin
    s = sprint(Base.borrowck_explain)
    @test all(x -> occursin(string(x.code), s), Base._BORROWCK_EXPLANATIONS)
    @test allunique(x.code for x in Base._BORROWCK_EXPLANATIONS)
    e = try Base.borrowck_explain(devnull, :nonsense) catch e; e end
    @test e isa ArgumentError && occursin("`nonsense`", e.msg) && occursin("`use_after_move`", e.msg)
    # every code that a checker can give
    known(code) = Base._borrowck_explanation(code) !== nothing
    @test all(known ∘ last, Core2.REFUSAL_CODES) && all(known ∘ last, Core2.SHAPE_CODES) && all(known, Core2.RULES)
    source = join(read(joinpath(@__DIR__, "..", "..", "Compiler", "src", "ssair", f), String) for f in ("borrowck.jl", "borrowck_hints.jl"))
    rules = unique(Symbol(m[1]) for m in eachmatch(r"(?:bck_bad!\(st|bck_violation!\(\w+|bck_lint!\(\w+), :(\w+)", source))
    @test length(rules) > 8 && all(known, rules)
    # and each phrase of the kernel has a code
    @test Set(first.(Core2.REFUSAL_CODES)) == Set(first.(Core2.PHRASES))
end

@testset "the text of an error" begin
    m, path = program("""
        @borrowck function f()
            a = [1, 2]
            b = move(a)
            return length(b) +
                   length(a)
        end
        """)
    r = check_in(m)
    s = sound(r)
    @test r.status === :rejected
    @test s == """
        error[use_after_move]: `a` is used after it was moved
         --> $path:4 in `f`
          |
        3 |     b = move(a)
          |              - it is given away here
        4 |     return length(b) +
          |     ^^^^^^^^^^^^^^^^^^ used here
          |

        error: `f()` breaks the rules of the borrow checker: 1 error
        For more about this error, try `Base.borrowck_explain(:use_after_move)`."""
    e = only(r.violations)
    @test (e.rule, e.func, e.file, e.line) == (:use_after_move, "f", path, 4)
    # the same for the exception that the method throws
    e = try invokelatest(invokelatest(getglobal, m, :f)); catch e; e end
    @test e isa BorrowCheckError && e.line == 4
    s = sprint(showerror, e)
    @test startswith(s, "BorrowCheckError: ") && occursin("error[use_after_move]", s) && occursin("4 |     return length(b) +", s)

    # what the user wrote is shown, and what is wrong in Base below it. A tab and wide characters do not move the underline
    m, path = program("""
        @noinline @borrowck function helper(v::Vector{Int})
        \tα = "日本"; n = sort(v)[1]
            return n
        end
        @borrowck f(v::Vector{Int}) = helper(v) + 1
        """)
    r = check_in(m)
    s = sound(r)
    @test r.status === :refused && codes(r) == [:not_audited]
    d = only(r.diagnostics)
    @test d.message == "`sort` cannot be checked here" && d.func == "helper" && d.spans[1].line == 2 && d.spans[1].file == path
    @test any(startswith("the program gets there through `f` in line 5"), d.notes) && !isempty(d.help)
    lines = split(s, '\n')
    k = findfirst(startswith("2 |"), lines)
    at = first(findfirst("sort", lines[k]))
    @test textwidth(lines[k][1:prevind(lines[k], at)]) == first(findfirst('^', lines[k+1])) - 1 && occursin(" ^^^^ this call", lines[k+1])
    @test count("sort.jl:", s) >= 1

    # each error once, all of them together, and the number
    m, _ = program("""
        @noinline @borrowck g(n::Int) = try; [1][n]; catch; 0; end
        @borrowck function f(n::Int)
            if n > 1
                x = n
            end
            println(n)
            return g(n) + g(n + 1) + (n > 2 ? x : 0)
        end
        """)
    r = check_in(m)
    s = sound(r)
    # a body that is refused for its shape is not read any further, so its calls are not looked at
    @test codes(r) == [:maybe_undefined] && occursin("`x` may have no value", s)
    @test r.diagnostics[1].spans[1].line == 7
    # with two such variables it is not sure which one it is
    m, _ = program("@borrowck function f(n::Int)\nn > 1 && (x = n)\nn > 2 && (y = n)\nreturn (n > 3 ? x : 0) + (n > 4 ? y : 0)\nend")
    @test occursin("`f` has a variable that may have no value", sound(check_in(m)))
    m, _ = program("""
        @noinline @borrowck g(n::Int) = try; [1][n]; catch; 0; end
        @noinline @borrowck h(n::Int) = (println(n); n)
        @borrowck f(n::Int) = g(n) + g(n + 1) + h(n)
        """)
    r = check_in(m)
    s = sound(r)
    @test sort(codes(r)) == [:not_audited, :try_block] && occursin("2 errors", s)
    @test occursin("`Base.borrowck_explain(:try_block)`", s) && occursin("`Base.borrowck_explain(:not_audited)`", s)

    # `@check_program` shows the same, and does not run the program
    @test_throws ProgramCheckError Core.eval(m, :(@check_program f(1)))
    e = try Core.eval(m, :(@check_program f(1))) catch e; e end
    @test occursin(split(s, "\n\n")[1], sprint(showerror, e)) && occursin("was not run", sprint(showerror, e))
    @test Core.eval(m, :(@borrowck k(n::Int) = n + 1; @check_program k(2))) == 3

    # warnings are no errors
    r = check_in(program("@borrowck f() = (a = [1]; m = borrow_mut(a); a[1] = 2; m[1] = 3; 1)")[1])
    @test all(d -> d.level === :error || d.code === :exclusive_borrow, r.diagnostics) && any(d -> d.level === :warning, r.diagnostics) && length(r.lints) == 1
    @test occursin("warning[exclusive_borrow]", sound(r))
end

@testset "source that cannot be shown" begin
    bad = """
        @borrowck function f(n::Int)
            try
                return [1][n]
            catch
                return 0
            end
        end
        """
    dir = mktempdir()
    for change in (rm, path -> write(path, "x\n"), path -> write(path, "\n\xff\xfe\0\e[31m \x80\n\n"), path -> (rm(path); mkdir(path)), path -> write(path, ""))
        m, path = program(bad; dir=mktempdir())
        change(path)
        s = sound(check_in(m))
        @test occursin("error[try_block]", s) && occursin("$path:2 in `f`", s) && !occursin('\0', s) && !occursin("\e[31m", s)
    end
    # as in the REPL, and with a strange name
    for name in ("REPL[1]", "none", "", "a\nb", "~", "/")
        m = Module()
        Core.eval(m, :(using Base: @borrowck))
        Base.include_string(m, bad, name)
        @test occursin("error[try_block]", sound(check_in(m)))
    end
    # a line that is very long
    m, _ = program("@borrowck f(n::Int) = (" * "n + "^500 * "1; try; [1][n]; catch; 0; end)")
    s = sound(check_in(m))
    @test all(l -> textwidth(l) < 600, split(s, '\n')) && occursin("...", s)
    # places that are not there
    for line in (-1, 0, 1, 10^9), mark in ("", "x", "f", "日"), label in ("", "here")
        d = BorrowCheckDiagnostic(:error, :refusal, :unsupported, "text", "f", [BorrowCheckSpan(@__FILE__, line, mark, label), BorrowCheckSpan("nowhere", line, mark, label),
            BorrowCheckSpan(@__FILE__, 3, mark, label)], ["a\nb"], [""])
        @test occursin("error[unsupported]: text", text(d))
    end
    @test text(BorrowCheckDiagnostic(:warning, :violation, :exclusive_borrow, "text", "", [], [], [])) == "warning[exclusive_borrow]: text"
end

@testset "columns" begin
    c = Base._borrowck_columns
    @test c("  f(xs, x)", "x") == (9, 9) && c("  f(xs, x)", "xs") == (5, 6)
    @test c("  f(x, x)", "x") == (3, 9) && c("  f(x)", "") == (3, 6) && c("", "x") == (1, 1) && c("a", "abc") == (1, 1)
    @test c("α + αβ", "α") == (1, 1) && c("push!(v)", "push") == (1, 8) && c("push!(v)", "push!") == (1, 5) && c("a + b", "+") == (3, 3)
end

# Whatever fails inside of a checker, the program is refused, and the report says that it is not the fault of the program
@testset "failures of the checker" begin
    m, _ = program("@borrowck f(v::Vector{Int}) = length(v) + 1")
    @test check_in(m).status === :no_violations
    f = invokelatest(getglobal, m, :f)
    mi = C.specialize_method(only(methods(f)), Tuple{typeof(f),Vector{Int}}, Core.svec())
    world = Base.get_world_counter()
    first_report = Base._check_ownership(f, (Vector{Int},))
    @test first_report.status === :no_violations

    # each part of the second one. (`check_program` runs it in a world where these methods do not exist)
    @test Core2.accepted(invokelatest(Core2.verdict, world, mi))
    struct_error = ErrorException("planted")
    L, R = Core2.Ledger, Core2.Refusal
    for (name, types) in ((:check, (UInt, Core.MethodInstance, Core2.RowTable)), (:lower_all!, (L,)), (:solve!, (L,)), (:policy!, (L,)), (:verify, (L,)), (:account, (UInt, Core.MethodInstance, L)),
                          (:first_calls, (L,)), (:refused, (L,)), (:violated, (L,)))
        for err in (struct_error, StackOverflowError(), OutOfMemoryError(), BoundsError([1], 2), 1)
            args = [Expr(:(::), T) for T in types]
            new = Core.eval(Core2, :($name($(args...)) = throw($err)))
            v = try
                invokelatest(Core2.verdict, world, mi)
            finally
                Base.delete_method(only(m for m in methods(new) if m.primary_world > world))
            end
            @test !Core2.accepted(v)
            @test any(p -> p.kind === :internal && p.code === :internal_error, v.problems)
        end
    end
    @test Core2.accepted(invokelatest(Core2.verdict, world, mi))
    # an interrupt is no answer
    new = Core.eval(Core2, :(solve!(::Ledger) = throw(InterruptException())))
    @test_throws InterruptException invokelatest(Core2.verdict, world, mi)
    Base.delete_method(only(m for m in methods(new) if m.primary_world > world))

    # the report, for whatever the second checker gives
    P(kind, code, path=Core2.Place[]) = Core2.Problem(kind, code, "text", nothing, path, 0)
    here = Core2.Place(mi.def, 1, false)
    base = Core2.Place(which(length, (Vector{Int},)), 1, true)
    function report(answer)
        world = Base.get_world_counter()
        C.BCK_IN_TYPEINF_WORLD[] = false      # let it see the next method
        Core.eval(Base, :(_borrowck_verdict(::UInt, ::Core.MethodInstance) = $answer))
        try
            return invokelatest(check_program, f, (Vector{Int},))
        finally
            C.BCK_IN_TYPEINF_WORLD[] = true
            Base.delete_method(only(m for m in methods(Base._borrowck_verdict) if m.primary_world > world))
        end
    end
    @test report((; accepted=true, problems=Any[])).status === :no_violations
    for answer in ((; accepted=false, problems=Any[]), (; accepted=true), (; accepted=nothing, problems=Any[]), (; accepted=false, problems=Any[P(:lint, :exclusive_borrow)]), (; accepted=true, problems=Any[1]),
                   (; accepted=true, problems=nothing), nothing, :(throw(StackOverflowError())), :(error("planted")), :(throw(1)))
        r = report(answer)
        s = sound(r)
        @test r.status === :refused && codes(r) == [:internal_error] && occursin("an error of the borrow checker, and not of the program", s)
    end
    for kind in (:refusal, :violation, :internal), code in (:try_block, :use_after_move, :internal_error, :no_code), path in ([], [here], [here, base], [base], [here, base, here, base])
        r = report((; accepted=false, problems=Any[P(kind, code, Core2.Place[path...])]))
        @test r.status !== :no_violations && !isempty(text(r)) && length(r.violations) == 1
    end
    @test check_in(m).status === :no_violations

    # the first one: its mistakes are caught as well
    world = Base.get_world_counter()
    C.BCK_IN_TYPEINF_WORLD[] = false
    Core.eval(C, :(borrowck_program(::MethodInstance, ::UInt) = error("planted")))
    r = try
        invokelatest(check_program, f, (Vector{Int},))
    finally
        C.BCK_IN_TYPEINF_WORLD[] = true
        Base.delete_method(only(m for m in methods(C.borrowck_program) if m.primary_world > world))
    end
    @test r.status === :refused && codes(r) == [:internal_error] && isempty(r.hints) && occursin("planted", sound(r))

    # a report without errors is always one that says yes, and the other way around
    d = BorrowCheckDiagnostic(:error, :refusal, :unsupported, "text", "", [], [], [])
    @test_throws ArgumentError ProgramReport("f", BorrowCheckError[], BorrowCheckError[], [], [], 1, [d])
    @test_throws ArgumentError ProgramReport("f", [BorrowCheckError(:unsupported, "", "", "", 1)], BorrowCheckError[], [], [], 1, BorrowCheckDiagnostic[])
end

@testset "how a program gets there" begin
    m, path = program("""
        @noinline @borrowck g(n::Int) = println(n)
        @noinline @borrowck h(n::Int) = (n > 5 && g(n); n)
        @borrowck function f(n::Int)
            v = map(x -> h(x), [n])
            return h(n) + v[1]
        end
        """)
    r = check_in(m)
    s = sound(r)
    @test any(d -> d.message == "`println` cannot be checked here" && d.spans[1].line == 1 && any(contains("then `h` in line 2"), d.notes), r.diagnostics)
    # what is wrong inside Julia is never shown as the place
    @test all(d -> d.spans[1].file == path, r.diagnostics)
    # many errors are not all printed
    m, _ = program(string("@borrowck function f(n::Int)\n", join("    println(n + $i)\n" for i in 1:30), "end\n"))
    r = check_in(m)
    s = sound(r)
    @test length(r.diagnostics) == 30 && occursin("10 more are in the field", s) && occursin("30 errors", s)
end

@testset "a session that cannot check" begin
    code = """
        @borrowck f(v::Vector{Int}) = length(v)
        r = check_program(f, (Vector{Int},))
        print(r.status, " ", [d.code for d in r.diagnostics])
        """
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no --check-bounds=no -e $code`) == "refused [:setup]"
    @test readchomp(`$(Base.julia_cmd()) --startup-file=no --check-bounds=auto -e $code`) == "no_violations Symbol[]"
end

end # module BorrowckReport

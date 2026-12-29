# Random programs, compiled and interpreted: what the checker accepts has to give the same results both ways.
#
#     julia test/borrowck/core/fuzz_native.jl [FIRST] [COUNT] [--without-shapes]
#
# The rules about shapes (`wrong_shape`, A15, and A16 with `loop_stores!`) are a list of mistakes of the compiler that somebody has found. This looks for others. The programs have variables that are
# sometimes one thing and sometimes another, in tuples, structs and objects, with loops, branches and tests of them: that is where most of those mistakes were. COUNT is 300 if it is not given, which takes about a minute.
#
# `--without-shapes` accepts what only the rules about shapes refuse, and has to find a wrong result. So it shows that the programs are good for something.
using Test, Random
@isdefined(BorrowCoreTest) || include("core.jl")
using .BorrowCoreTest
@isdefined(stage1_table) || include("corpus/rows1.jl")
@isdefined(Case) || include("corpus/corpus.jl")
isassigned(BorrowCoreTest.CORE) || load_core()

const NATIVE_HEAD = """
    struct A{T}; x::T; end
    struct B{T,S}; x::T; y::S; end
    struct U; x::Union{Int,String,Bool}; end
    mutable struct M; x::Union{Int,String,Bool}; y::Int; end
    mutable struct N{T}; x::T; end
    @borrowck h(x) = x isa Int ? x : x isa String ? 100 : x === nothing ? 300 : x === true ? 400 : x === false ? 500 : 600
    """
const PLACES = ("s1", "s2", "w1.x", "w2[1]", "w2[2]", "u1.x", "m1.x", "m2.x", "w3.x", "w3.y")

place(r) = rand(r, PLACES)
number(r) = rand(r, ("1", "2", "i", "n", "k1"))
function condition(r)
    k = rand(r, 1:9)
    return k <= 3 ? "$(place(r)) isa $(rand(r, ("Int", "String")))" : k == 4 ? "$(place(r)) === $(rand(r, ("1", "\"a\"", place(r))))" :
        k == 5 ? "i & 1 == 0" : k == 6 ? "i > $(rand(r, 1:4))" : k == 7 ? "i === n" : k == 8 ? "k1 > 2" : rand(r, ("b1", "b2"))
end
function value(r)
    k = rand(r, 1:20)
    return k <= 7 ? place(r) : k <= 10 ? number(r) : k <= 13 ? rand(r, ("\"a\"", "\"bc\"")) : k <= 15 ? "($(condition(r)) ? $(place(r)) : $(place(r)))" :
        k <= 17 ? "h($(place(r)))" : k == 18 ? "b1" : k == 19 ? "($(condition(r)))" : rand(r, ("true", "false"))
end
function statement(io, r, depth)
    put(s) = println(io, "    "^(depth + 2), s)
    k = rand(r, 1:19)
    if k <= 3 put("$(rand(r, ("s1", "s2"))) = $(value(r))")
    elseif k == 4 put("w1 = A($(value(r)))")
    elseif k <= 6 put("w2 = ($(value(r)), $(value(r)))")
    elseif k == 7 put("u1 = U($(value(r)))")
    elseif k == 8 put("w3 = B($(value(r)), $(value(r)))")
    elseif k == 9 put("m1.x = $(value(r))")
    elseif k == 10 put("m1 = M($(value(r)), i)")
    elseif k == 11 put("(w1, m2) = (A(m2.x), N{Union{Int,String,Bool}}($(value(r))))")
    elseif k == 12 put("t = $(place(r)); if t isa Int; s = 3s + t; elseif t isa String; s += ncodeunits(t); end")
    elseif k == 13 put("s = 7s + h($(place(r)))")
    elseif k == 14 put("k1 = $(rand(r, ("h($(place(r)))", "k1 + 1", "i")))")
    elseif k == 15 put("$(rand(r, ("b1", "b2"))) = $(condition(r))")
    # the programs of the first review had no arrays: what is stored in a loop, with a collection
    elseif k == 16 put("$(rand(r, ("g1", "g2"))).x = $(rand(r, ("c", "copy(c)", "[i]", "g1.x", "g2.x"))); collect_now(i)")
    elseif depth < 2
        put("if $(condition(r))")
        foreach(_ -> statement(io, r, depth + 1), 1:rand(r, 1:3))
        rand(r, Bool) && (put("else"); foreach(_ -> statement(io, r, depth + 1), 1:rand(r, 1:2)))
        put("end")
    end
end
function native_program(seed::Int)
    r, io = Xoshiro(seed), IOBuffer()
    println(io, NATIVE_HEAD, "@noinline @own trusted=:test collect_now(i::Int) = (i < 3 && GC.gc(false); nothing)")
    first_value() = rand(r, ("1", "n", "\"a\""))
    print(io, """
        @borrowck function main(n::Int)
            s = 0; i = 0; k1 = 1; b1 = n > 3; b2 = b1; c = [5, 6]; g1 = N([1]); g2 = N([2])
            s1 = $(first_value()); s2 = $(first_value()); w1 = A(s1); w2 = (s1, s2); w3 = B(s2, 1); u1 = U(s1); m1 = M(s2, 1); m2 = N{Union{Int,String,Bool}}(s1)
            while i < n
                i += 1
        """)
    foreach(_ -> statement(io, r, 0), 1:rand(r, 1:4))
    rand(r) < 0.3 && println(io, "        $(condition(r)) && $(rand(r, ("break", "continue")))")
    rand(r) < 0.4 && statement(io, r, 0)
    println(io, "    end")
    # what takes the place of an array that was freed too early
    println(io, "    for j in 1:200; s += length([j]); end")
    foreach(p -> println(io, "    s = 5s + h($p)"), PLACES)
    println(io, "    s = 5s + g1.x[1] + 3 * g2.x[1]\n    return s\nend")
    return String(take!(io))
end

function native_differs(seed::Int, table)
    source = native_program(seed)
    compiled = Core.eval(Main, :(module $(gensym(:Compiled)); using Base: @borrowck, @own; end))
    include_string(compiled, source)
    f = invokelatest(getglobal, compiled, :main)
    run_check(Base.method_instance(f, (Int,); world=Base.get_world_counter()), table).status === :accepted || return false, ""
    # (the annotations are left out, as they are of no use here)
    interpreted = Core.eval(Main, :(module $(gensym(:Interpreted)); using Base: @borrowck, @own; Base.Experimental.@compiler_options compile=min optimize=0 infer=false; end))
    include_string(interpreted, replace(source, "@borrowck " => "", "@own trusted=:test " => ""))
    g = invokelatest(getglobal, interpreted, :main)
    for n in 0:6
        x, y = invokelatest(f, n), invokelatest(g, n)
        x === y || return true, "seed $seed, main($n) is $x, and should be $y\n$source"
    end
    return true, ""
end

const NATIVE_ARGS = parse.(Int, filter(!startswith("--"), ARGS))
@testset "compiled and interpreted programs" begin
    from, count_ = get(NATIVE_ARGS, 1, 1), get(NATIVE_ARGS, 2, 300)
    without = "--without-shapes" in ARGS
    accepted, wrong = 0, String[]
    all_of_them() = for seed in from:from+count_-1
        yes, text = invokelatest(native_differs, seed, core_table())
        accepted += yes
        isempty(text) || push!(wrong, text)
    end
    without ? BorrowCoreTest.without_shapes(all_of_them) : all_of_them()
    println(count_, " programs, ", accepted, " accepted, ", length(wrong), " with a wrong result")
    without || foreach(println, wrong)
    @test isempty(wrong) == !without
    @test accepted >= count_ ÷ 20
end

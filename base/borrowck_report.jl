# This file is a part of Julia. License is MIT: https://julialang.org/license

# What the borrow checker says to the user: `check_program`, its report, and the text of each error.
#
# `check_program` asks two checkers, one after the other. The first one (Compiler/src/ssair/borrowck.jl) looks for broken rules, and also finds the hints for the collector. If it finds
# nothing, then the second one (Compiler/src/ssair/borrowck/verdict.jl) has to accept the program as well, and it refuses everything that it does not know. Whatever goes wrong
# in either of them is an error of the report, so that the program counts as refused.

###############
# Diagnostics #
###############

"""
    Base.BorrowCheckSpan(file, line, mark, label)

A line of the source that a [`Base.BorrowCheckDiagnostic`](@ref) shows. `mark` is the part of the line that is underlined, if it is there exactly once. Otherwise
the whole line is. `label` is written next to it.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
struct BorrowCheckSpan
    file::String
    line::Int
    mark::String
    label::String
end

"""
    Base.BorrowCheckDiagnostic

An error or a warning of [`check_program`](@ref), with all that is known about it.

- `level`: `:error` or `:warning`.
- `kind`: `:violation` if the program breaks a rule, `:refusal` if the checker does not know whether the program is safe, and `:internal` if the checker itself has failed.
- `code`: a name for this kind of error. [`Base.borrowck_explain`](@ref) says more about it.
- `message`: one line of text.
- `func`: the function that has the error, or `""` for the whole program.
- `spans`: lines of the source, as [`Base.BorrowCheckSpan`](@ref). The first one is where the error is.
- `notes`, `help`: more about the reason, and what could be done.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
struct BorrowCheckDiagnostic
    level::Symbol
    kind::Symbol
    code::Symbol
    message::String
    func::String
    spans::Vector{BorrowCheckSpan}
    notes::Vector{String}
    help::Vector{String}
end

# The lines of `file`, or `nothing`. Never throws, as a report must not fail because of a file
function _borrowck_source_lines(file::String)
    try
        path = isfile(file) ? file : find_source_file(file)
        path isa String && isfile(path) || return nothing
        return readlines(path)
    catch e
        e isa InterruptException && rethrow()
        return nothing
    end
end
function _borrowck_source_line(file::String, line::Int)
    lines = _borrowck_source_lines(file)
    lines === nothing || !(1 <= line <= length(lines)) ? nothing : String(strip(lines[line]))
end

# The part of the text in backticks, and so on, that is written in the line: the columns `(first, last)`, or of the whole line
function _borrowck_columns(text::String, mark::String)
    whole = (length(text) - length(lstrip(text)) + 1, max(length(text), 1))
    isempty(mark) && return whole
    chars, wanted = collect(text), collect(mark)
    n = length(wanted)
    name_like(c::Char) = isvalid(c) && (is_id_char(c) || c == '@')
    found = 0
    for i in 1:length(chars)-n+1
        view(chars, i:i+n-1) == wanted || continue
        name_like(wanted[1]) && i > 1 && name_like(chars[i-1]) && continue
        name_like(wanted[n]) && i + n <= length(chars) && name_like(chars[i+n]) && continue
        found == 0 || return whole      # which one is it?
        found = i
    end
    return found == 0 ? whole : (found, found + n - 1)
end

# A line of the source as it is printed: without tabs and control characters, and not too long
const _BORROWCK_WIDTH = 140
function _borrowck_clean(line::String)
    line = replace(line, '\t' => "    ")
    line = String(map(c -> isvalid(c) && isprint(c) ? c : '�', collect(rstrip(line))))
    return length(line) > _BORROWCK_WIDTH ? string(first(line, _BORROWCK_WIDTH - 3), "...") : line
end

function show(io::IO, d::BorrowCheckDiagnostic)
    print(io, "BorrowCheckDiagnostic(", repr(d.level), ", ", repr(d.code), ", ", repr(d.message), ")")
end

function show(io::IO, ::MIME"text/plain", d::BorrowCheckDiagnostic)
    color = d.level === :error ? :light_red : :yellow
    printstyled(io, d.level, "[", d.code, "]"; color, bold=true)
    printstyled(io, ": ", d.message; bold=true)
    spans = d.spans
    width = isempty(spans) ? 1 : maximum(s -> ndigits(max(s.line, 1)), spans)
    gutter(text="") = printstyled(io, "\n", lpad(text, width), " |"; color=:light_blue, bold=true)
    if !isempty(spans)
        # the file with the error first, then the others
        for file in unique!(String[s.file for s in spans])
            here = file == spans[1].file
            printstyled(io, "\n", " "^width, here ? "--> " : "::: "; color=:light_blue, bold=true)
            some = sort!(BorrowCheckSpan[s for s in spans if s.file == file]; by = s -> s.line)
            print(io, file, ":", here ? spans[1].line : some[1].line)
            here && !isempty(d.func) && print(io, " in `", d.func, "`")
            lines = _borrowck_source_lines(file)
            last = 0
            for s in some
                if lines === nothing || !(1 <= s.line <= length(lines))
                    # there is no source, for example for code from the REPL
                    s === spans[1] || isempty(s.label) || (gutter(string(s.line)); print(io, " ", s.label))
                    continue
                end
                text = _borrowck_clean(lines[s.line])
                last == 0 ? gutter() : s.line > last + 1 && printstyled(io, "\n", "."^width; color=:light_blue, bold=true)
                if s.line != last
                    gutter(string(s.line))
                    print(io, " ", text)
                end
                last = s.line
                (from, to) = _borrowck_columns(text, s.mark)
                gutter()
                print(io, " ", " "^textwidth(first(text, from - 1)))
                main = s === spans[1]
                underline = (main ? "^" : "-")^max(1, textwidth(join(collect(text)[from:min(to, end)])))
                printstyled(io, underline, isempty(s.label) ? "" : " ", s.label; color = main ? color : :light_blue, bold=true)
            end
        end
        gutter()
    end
    for (what, texts) in (("note", d.notes), ("help", d.help)), text in texts
        printstyled(io, "\n", " "^width, " = "; color=:light_blue, bold=true)
        printstyled(io, what; bold=true)
        print(io, ": ", replace(text, '\n' => string('\n', " "^(width + 9))))
    end
    nothing
end

# A message such as "`x` is changed; declare `x=:mut`" ends with what can be done
function _borrowck_split(msg::String)
    m = match(r"^(.*?)[.;,] ((?:[Dd]eclare|[Dd]efine it|[Uu]se) .*)$"s, msg)
    m === nothing && return msg, String[]
    return String(something(m[1])), String[lowercasefirst(something(m[2]))]
end

# The first name in backticks that is in this line of the source, for the underline
function _borrowck_mark(msg::String, file::String, line::Int)
    text = _borrowck_source_line(file, line)
    text === nothing && return ""
    for m in eachmatch(r"`([^`]+)`", msg)
        name = String(something(m[1]))
        _borrowck_columns(text, name) == _borrowck_columns(text, "") || return name
    end
    return ""
end

# What to write next to another line that has to do with the error
_borrowck_other_label(rule::Symbol) =
    rule === :use_after_move ? "it is given away here" :
    rule === :dangling_pointer ? "the pointer becomes invalid here" :
    rule === :exclusive_borrow ? "the exclusive borrow is used here" : "this has to do with it"

function _borrowck_violation(e::BorrowCheckError; level::Symbol=:error, other::Int=0, notes::Vector{String}=String[])
    msg, help = _borrowck_split(replace(e.msg, " was moved to `move`" => " was moved"))
    # The first checker counts this as `:unsupported`, since a method that is only not understood is still run
    code = e.rule === :unsupported && contains(msg, r"^`[^`]*` has no signature$") ? :no_signature : e.rule
    spans = BorrowCheckSpan[]
    if e.file != "?"
        mark = _borrowck_mark(msg, e.file, e.line)
        push!(spans, BorrowCheckSpan(e.file, e.line, mark, _borrowck_label(code)))
        other == 0 || other == e.line || push!(spans, BorrowCheckSpan(e.file, other, _borrowck_mark(msg, e.file, other), _borrowck_other_label(e.rule)))
    end
    kind = code === :unsupported || code === :no_signature ? :refusal : e.rule === :internal_error ? :internal : :violation
    return BorrowCheckDiagnostic(level, kind, code, msg, e.func == "?" ? "" : _borrowck_name(e.func), spans, notes, help)
end

function showerror(io::IO, e::BorrowCheckError)
    print(io, "BorrowCheckError: this method breaks the rules of the borrow checker, and was not run\n")
    show(io, MIME("text/plain"), _borrowck_violation(e))
end

# `#sum#12` is `sum`, the method with the keywords
function _borrowck_name(name::String)
    startswith(name, "#") || return name
    for part in split(name, '#'; keepempty=false)
        all(isdigit, part) || part == "kw_body" || part == "s" || return String(part)
    end
    return "an anonymous function"
end

################
# Explanations #
################

struct BorrowCheckExplanation
    code::Symbol
    label::String               # what is written next to the line
    text::String
    wrong::String               # an example for this error: the method `f` for an `Int` or a `Vector{Int}`, or "" if there is none
    right::String               # the same without the error, or ""
end

const _BORROWCK_EXPLANATIONS = BorrowCheckExplanation[]
_borrowck_explain!(code::Symbol, label::String, text::String, wrong::String="", right::String="") =
    push!(_BORROWCK_EXPLANATIONS, BorrowCheckExplanation(code, label, strip(text), strip(wrong), strip(right)))

function _borrowck_explanation(code::Symbol)
    i = findfirst(x -> x.code === code, _BORROWCK_EXPLANATIONS)
    return i === nothing ? nothing : _BORROWCK_EXPLANATIONS[i]
end
_borrowck_label(code::Symbol) = (x = _borrowck_explanation(code); x === nothing ? "" : x.label)

# Broken rules

_borrowck_explain!(:use_after_move, "used here", """
A value was used after it was given away: with `move` or `drop!`, to a task or channel, or to an argument with the mode `:move`. This is also so for all other values that may refer
to the same objects, or may be referred to by them. Whoever has the value now may change it, or free its memory.
Do what needs the value before it is given away, or give away a copy.
""", """
@borrowck function f(v::Vector{Int})
    a = [1, 2]
    b = move(a)
    return length(a) + length(b)
end
""", """
@borrowck function f(v::Vector{Int})
    a = [1, 2]
    n = length(a)
    b = move(a)
    return n + length(b)
end
""")
_borrowck_explain!(:aliased_arguments, "called here", """
Two arguments of this call may refer to the same object, but the function changes or takes one of them, and relies on it that nobody else has it.
Give it a copy, or declare in the signature of the function that both belong together, with `a=into(b)`.
""", """
@own a=:mut function append_first!(a::Vector{Int}, b::Vector{Int})
    push!(a, b[1])
    return nothing
end
@borrowck function f(v::Vector{Int})
    a = [1]
    append_first!(a, a)
    return length(a)
end
""")
_borrowck_explain!(:dangling_pointer, "used here", """
A pointer was used when the memory behind it may be gone: outside of the `GC.@preserve` that keeps its object alive, or after the object was changed, for example by `push!`, which can move
the elements to other memory. Get the pointer again after each change, and use it only within `GC.@preserve`.
""")
_borrowck_explain!(:not_owned, "given away here", """
Something that belongs to the caller was given away or dropped. An argument is only borrowed, unless its signature says something else.
Declare the argument with `@own x=:move`. Then the caller cannot use it after the call.
""", """
@borrowck function f(v::Vector{Int})
    drop!(v)
    return 1
end
""", """
@own v=:move function f(v::Vector{Int})
    drop!(v)
    return 1
end
""")
_borrowck_explain!(:read_only, "changed here", """
Something was changed that is only borrowed. The caller relies on it that an argument is not changed, unless the signature says so. Declare the argument with `@own x=:mut`, or change a copy.
""", """
@borrowck function f(v::Vector{Int})
    v[1] = 2
    return 1
end
""", """
@own v=:mut function f(v::Vector{Int})
    v[1] = 2
    return 1
end
""")
_borrowck_explain!(:signature, "the signature does not allow this", """
The method does something else than its signature says, or the signature is about something that is not there. The usual cases are a result that refers to an argument, which needs `ret=:x`,
and an argument that is stored in another one, which needs `x=into(y)`.
""", """
@borrowck f(v::Vector{Int}) = v
""", """
@own ret=:v f(v::Vector{Int}) = v
""")
_borrowck_explain!(:no_signature, "this method", """
A checked method calls one that has no signature, so nobody has said what it does with its arguments. Define it with `@borrowck`, or with `@own` if it changes, takes or returns one of them.
""", """
@noinline g(n::Int) = n + 1
@borrowck f(n::Int) = g(n)
""", """
@noinline @borrowck g(n::Int) = n + 1
@borrowck f(n::Int) = g(n)
""")
_borrowck_explain!(:shared_state, "used here", """
The program uses an object that everybody can reach and change: a global that is not constant, or one whose value can be changed. Another task or method could use it at the same time.
Pass the object as an argument, or put it into a constant `Base.Locked`.
""", """
const CACHE = Int[]
@borrowck f(n::Int) = length(CACHE)
""", """
@borrowck g(cache::Vector{Int}, n::Int) = length(cache)
@borrowck f(n::Int) = g([1], n)
""")
_borrowck_explain!(:finalizer, "in this finalizer", """
A finalizer does something that is not safe when its object is dead, such as reading another object that may have been finalized already. It may only use the plain data of its object.
""")
_borrowck_explain!(:bounds, "this access", """
Memory is accessed without a check that the index is valid, because of `@inbounds`, `--check-bounds=no` or a pointer. Leave out the `@inbounds`. For pointers, see `Base.checked_pointer`.
""", """
@borrowck f(v::Vector{Int}) = @inbounds v[1]
""", """
@borrowck f(v::Vector{Int}) = v[1]
""")
_borrowck_explain!(:exclusive_borrow, "used here", """
An object was used while the result of `borrow_mut` for it was still needed. This is only a warning, and has nothing to do with memory safety.
""")
_borrowck_explain!(:unchecked, "", """
A method was run without having been checked. This happens if the compiler does not run its borrow checker, for example with `--compile=min`.
""")

# Refusals. The program may be fine, but the checker does not know

_borrowck_explain!(:unsupported, "this cannot be checked", """
The checker does not understand this code, so it does not know if the program is safe. The message says what is missing. Write it in another way, or put it into a small function that is
declared with `@own trusted=reason`. Nobody checks such a function, so you have to be sure that it is safe.
""")
_borrowck_explain!(:try_block, "a `try` starts here", """
The program contains `try`. Julia's compiler makes mistakes about what happens after an exception, and can then return a wrong value or read memory that was never written. So the checker
refuses each `try`, also in functions of Base that the program calls. There is no way to allow a certain one.
Test the condition that would throw before, or let the exception end the program. `do` blocks that clean up, `lock` and `open` contain a `try` as well.
""", """
@borrowck function f(v::Vector{Int})
    try
        return v[5]
    catch
        return 0
    end
end
""", """
@borrowck function f(v::Vector{Int})
    return length(v) >= 5 ? v[5] : 0
end
""")
_borrowck_explain!(:maybe_undefined, "it may have no value here", """
On some way through the function, a variable is used without having been assigned. Julia's compiler makes mistakes about such variables. Give the variable a value before the first branch or loop.
""", """
@borrowck function f(n::Int)
    if n > 1
        x = n
    end
    return n > 2 ? x : 0
end
""", """
@borrowck function f(n::Int)
    x = 0
    if n > 1
        x = n
    end
    return n > 2 ? x : 0
end
""")
_borrowck_explain!(:mixed_bool, "a `Bool` or something else", """
A variable or a result is sometimes a computed `Bool`, and sometimes something else. Julia's compiler can mix up such values. Return the same type everywhere, for example `false` instead of `nothing`.
(The literals `true` and `false` are not a problem.) The same holds for a part of a tuple or of another object, and for a field that is not declared as `Bool` and gets one.
""", """
@borrowck f(n::Int) = n > 1 ? n > 2 : 0
""", """
@borrowck f(n::Int) = n > 1 ? n > 2 : false
""")
_borrowck_explain!(:loop_store, "stored here", """
A reference to an object is stored in a field or an array in a loop, or in a function that a loop calls. When this happens, the garbage collector has to be told. Julia's compiler can move this
out of the loop, and then the object may be freed while it is still used. This is only certain not to happen if the stored object, or the one that it is stored in, was created in the same round of
the loop. So store a new object each time, for example a copy, or store it once, before the loop or after it.
""", """
@borrowck function f(n::Int)
    v = Vector{Vector{Int}}(undef, n)
    x = [1, 2]
    for i in 1:n
        v[i] = x
    end
    return length(v)
end
""", """
@borrowck function f(n::Int)
    v = Vector{Vector{Int}}(undef, n)
    x = [1, 2]
    for i in 1:n
        v[i] = copy(x)
    end
    return length(v)
end
""")
_borrowck_explain!(:unknown_kind, "called here", """
A function with a type parameter is called with a type as its argument, such as `Int`, but the compiler only knows that it is some `DataType`. It can then run the code for another type.
Write the type as a literal, or make the method depend on it with `::Type{T}`.
""", """
@noinline @borrowck g(x::T, n::Int) where {T} = n
@borrowck function f(n::Int)
    ts = (Int, Float64)
    return g(ts[n], n)
end
""", """
@noinline @borrowck g(x::T, n::Int) where {T} = n
@borrowck f(n::Int) = n == 1 ? g(Int, n) : g(Float64, n)
""")
_borrowck_explain!(:half_precision, "arithmetic with 16 bits", """
The program computes with `Float16` or `BFloat16`. The result depends on whether the code was compiled, so the checker cannot tell what the program does. Use `Float32` or `Float64`.
""", """
@borrowck f(n::Int) = (x = Float16(n); x + x > 3)
""", """
@borrowck f(n::Int) = (x = Float64(n); x + x > 3.0)
""")
_borrowck_explain!(:compiler_mismatch, "here", """
Julia's compiler may produce code for this function that does something else than the source says, for example because it makes one code for many types of an argument. The note says where. Often it
helps if the types of all arguments are known.
""")
_borrowck_explain!(:unconfirmed_types, "here", """
The checker works out all types of the program a second time, without the compiler, and did not come to the same result. Usually this is no mistake: the compiler knows the result of some
calculations with constants, such as those with floating point numbers, on which the checker does not rely. An example is a product of two constants
that has to be rounded: the way of rounding can be changed while the program runs. Write the result instead, or make one of the numbers an argument.
""", """
@borrowck f(x::Float64) = x + 0.1 * 3.0
""", """
@borrowck f(x::Float64) = x + 0.3
""")
_borrowck_explain!(:not_audited, "this call", """
The program calls a function whose body cannot be checked, and which nobody has audited for these types: it is a generated function, calls C, has a promise about its effects
(`Base.@assume_effects`), or changes the internal parts of an object. For functions of Base there is a short list of audited ones. More are added over time, see `contrib/borrowck/audit.jl`.
Use another function, or write the loop yourself. If it is your own function, `@own trusted=reason` declares that you are sure that it is safe.
""")
_borrowck_explain!(:unsupported_code, "this statement", """
The function contains something that is not in the part of the language that the checker knows: a pointer, a call of C, an atomic operation, an internal field of an object of Base, or a rare builtin function.
""", """
mutable struct Counter
    @atomic n::Int
end
@borrowck function f(n::Int)
    c = Counter(n)
    return getfield(c, :n, :acquire)
end
""")
_borrowck_explain!(:global_value, "this global", """
The program reads a global that is not constant, or that has a value which the checker does not know. Declare it as `const`, or pass its value as an argument.
""")
_borrowck_explain!(:inbounds, "with `@inbounds`", """
With `@inbounds`, nobody checks that an index is valid. Leave it out. The compiler often removes the check anyway if it is not needed.
""")
_borrowck_explain!(:too_many_types, "this call", """
The arguments of this call can have so many combinations of types that the checker does not look at each of them. Use fewer types, or split the function.
""")
_borrowck_explain!(:unknown_type, "called here", """
The compiler does not know the type of an argument of this call, so it is only decided at run time which method is called. The checker has to know each method.
Declare the types of arguments and fields, use containers with a concrete type of element, or add a type assertion: `x::Int`. `@code_warntype` shows which types are not known.
""", """
@borrowck g(x) = 1
@borrowck f(v::Vector{Any}) = g(v[1])
""", """
@borrowck g(x) = 1
@borrowck f(v::Vector{Int}) = g(v[1])
""")
_borrowck_explain!(:no_unique_method, "called here", """
There is no method for the types of this call, or there are several and Julia does not know which one to take. Such a call always throws.
""", """
@borrowck g(x::Int) = 1
@borrowck f(n::Int) = n > 1 ? g("a") : 1
""", """
@borrowck g(x::Int) = 1
@borrowck f(n::Int) = n > 1 ? g(n) : 1
""")
_borrowck_explain!(:not_inferred, "this function", """
The compiler could not find out the types in this function, or gave up. Declare the types of its arguments and variables, or split it into smaller functions.
""")
_borrowck_explain!(:too_large, "", """
The program has too many functions, or calls one function for too many types. Check a smaller part of it.
""")
_borrowck_explain!(:setup, "", """
Programs cannot be checked in this session of Julia. `--check-bounds=no` turns off the checks on which the borrow checker relies. Start Julia without it.
""")
_borrowck_explain!(:internal_error, "", """
The borrow checker itself has failed, or two of its parts do not agree. This is an error in the checker and not in the program. The program counts as refused, as nothing is known about it.
""")

"""
    Base.borrowck_explain([io::IO], code::Symbol)

Print what an error of [`check_program`](@ref) with this `code` means, what can be done about it, and an example. Without a `code`, list all of them.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).

# Examples
```jldoctest
julia> Base.borrowck_explain(:mixed_bool)
error[mixed_bool]

A variable or a result is sometimes a computed `Bool`, and sometimes something else. Julia's compiler can mix up such values. Return the same type everywhere, for example `false` instead of `nothing`.
(The literals `true` and `false` are not a problem.) The same holds for a part of a tuple or of another object, and for a field that is not declared as `Bool` and gets one.

This is refused:

    @borrowck f(n::Int) = n > 1 ? n > 2 : 0

This is not:

    @borrowck f(n::Int) = n > 1 ? n > 2 : false
```
"""
function borrowck_explain(io::IO, code::Symbol)
    x = _borrowck_explanation(code)
    x === nothing && throw(ArgumentError(string("borrowck_explain: there is no error with the code `", code, "`. The codes are ", join(map(x -> string("`", x.code, "`"), _BORROWCK_EXPLANATIONS), ", ", " and "))))
    example(what, source) = isempty(source) || print(io, "\n", what, "\n\n    ", replace(source, "\n" => "\n    "), "\n")
    print(io, code === :exclusive_borrow ? "warning[" : "error[", code, "]\n\n", x.text, "\n")
    example("This is refused:", x.wrong)
    example("This is not:", x.right)
    nothing
end
borrowck_explain(code::Symbol) = borrowck_explain(stdout, code)
function borrowck_explain(io::IO=stdout)
    for x in _BORROWCK_EXPLANATIONS
        println(io, rpad(string(x.code), 20), split(x.text, r"(?<=[.:])\s"; limit=2)[1])
    end
    nothing
end

############
# Refusals #
############

# The signature as a call: `push!(::Vector{Int64}, ::Int64)`. It is about types of the user, so it could fail
function _borrowck_call(@nospecialize(sig))
    s = try
        sprint(show_tuple_as_call, Symbol(""), sig)
    catch e
        e isa InterruptException && rethrow()
        "a function"
    end
    return length(s) > 160 ? string(first(s, 157), "...") : s
end

_borrowck_place(p) = string(_borrowck_name(string(p.method.name)), " at ", basename(string(p.method.file)), ":", p.line)

# Errors with the same place, for what is one error for the user
mutable struct _BorrowckGroup
    const kind::Symbol
    const code::Symbol
    const place::Any            # the `Place` where the user can do something about it, or `nothing`
    const target::String        # what is called there, or ""
    const before::Vector{Any}   # how the program gets there
    const problems::Vector{Any}
end

# Where can the user do something about it? In the last method on the way that is not from Julia. All after it is the reason.
function _borrowck_groups(problems::Vector)
    groups = _BorrowckGroup[]
    for p in problems
        k = something(findlast(x -> !x.julia, p.path), min(length(p.path), 1))
        place = k == 0 ? nothing : p.path[k]
        inside = k < length(p.path)
        target = inside ? _borrowck_name(string(p.path[k+1].method.name)) : ""
        # All reasons why one call is refused are one error
        i = findfirst(groups) do g
            g.kind === p.kind && g.target == target && (inside || g.code === p.code) && (place === nothing ? g.place === nothing : g.place !== nothing &&
                g.place.method === place.method && g.place.line == place.line)
        end
        if i === nothing
            # what is wrong inside of a function of Julia is not what the user can change
            code = inside && p.kind === :refusal && !(p.code in (:try_block, :half_precision, :unconfirmed_types, :too_large)) ? :not_audited : p.code
            push!(groups, _BorrowckGroup(p.kind, code, place, target, Any[p.path[j] for j in 1:k-1], Any[p]))
        else
            any(q -> q.text == p.text && q.call === p.call, groups[i].problems) || push!(groups[i].problems, p)
        end
    end
    # What is said about the whole program is only of use if there is nothing better
    groups = _BorrowckGroup[g for g in groups if g.place !== nothing || g.kind === :internal || !any(o -> o.code === g.code && o.place !== nothing, groups)]
    # by method, and there by line
    methods = Method[]
    order = Tuple{Int,Int}[]
    for g in groups
        g.place === nothing && (push!(order, (0, 0)); continue)
        any(m -> m === g.place.method, methods) || push!(methods, g.place.method)
        push!(order, (findfirst(m -> m === g.place.method, methods)::Int, g.place.line))
    end
    return groups[sortperm(order)]
end

function _borrowck_headline(g::_BorrowckGroup)
    p = g.problems[1]
    g.kind === :internal && return "the borrow checker has failed, so nothing is known about this program"
    isempty(g.target) || return string("`", g.target, "` cannot be checked here")
    f = g.place === nothing ? "the program" : string("`", _borrowck_name(string(g.place.method.name)), "`")
    g.code === :try_block && return string(f, " has a `try`, which cannot be checked")
    if g.code === :maybe_undefined
        name = _borrowck_named(p.text)
        return isempty(name) ? string(f, " has a variable that may have no value") : string("`", name, "` may have no value")
    end
    g.code === :mixed_bool && return string(f, " has a variable or result that is a `Bool` or something else")
    g.code === :loop_store && return string(f, " stores the same object in a loop")
    g.code === :unknown_kind && return string(f, " passes on a type without knowing which one it is")
    g.code === :half_precision && return string(f, " computes with numbers of 16 bits")
    g.code === :too_large && return "the program is too large"
    g.code === :setup && return "programs cannot be checked in this session"
    g.code === :inbounds && return "`@inbounds` is not supported"
    g.code === :global_value && return "this global is not constant, or its value is not known"
    call = p.call === nothing ? "" : _borrowck_call(p.call)
    g.code === :unknown_type && return isempty(call) ? "the type of an argument is not known" : string("the types in the call `", call, "` are not known")
    g.code === :no_unique_method && return isempty(call) ? "there is not exactly one method for this call" : string("there is not exactly one method for `", call, "`")
    g.code === :too_many_types && return "the arguments of this call can have too many types"
    g.code === :not_audited && return isempty(call) ? string(f, " cannot be checked") : string("`", call, "` cannot be checked")
    g.code === :not_inferred && return string("the types in ", f, " are not known")
    g.code === :unconfirmed_types && return string("the types that the compiler works out in ", f, " could not be confirmed")
    g.code === :compiler_mismatch && return string("the code that the compiler makes for ", f, " may differ from its source")
    return string(f, " contains something that cannot be checked")
end

# The last part of the text, if that is a name
_borrowck_named(text::String) = (m = match(r": `([^`]*)`$", text); m === nothing ? "" : String(something(m[1])))

const _BORROWCK_MAX_NOTES = 4

function _borrowck_refusal(g::_BorrowckGroup)
    notes = String[]
    shown = 0
    for p in g.problems
        shown += 1
        shown > _BORROWCK_MAX_NOTES && continue
        inside = !isempty(g.target)
        # the text of these is the headline
        !inside && startswith(p.text, r"a `try`|a variable |arithmetic with|a call with a type of which") && continue
        text = string(inside && p.call !== nothing ? string("`", _borrowck_call(p.call), "`: ") : "", p.text)
        inside && (text = string(text, "\n(", _borrowck_place(p.path[end]), ")"))
        push!(notes, text)
    end
    shown > _BORROWCK_MAX_NOTES && push!(notes, string("and ", shown - _BORROWCK_MAX_NOTES, " more reasons"))
    isempty(g.before) || push!(notes, string("the program gets there through ", join(map(x -> string("`", _borrowck_name(string(x.method.name)), "` in line ", x.line), g.before[max(1, end - 4):end]), ", then ")))
    x = _borrowck_explanation(g.code)
    spans, func = BorrowCheckSpan[], ""
    if g.place !== nothing
        file, func = string(g.place.method.file), _borrowck_name(string(g.place.method.name))
        p = g.problems[1]
        mark = !isempty(g.target) ? g.target : g.code === :try_block ? "try" : p.call !== nothing ? _borrowck_callee(p.call) : String(split(_borrowck_named(p.text), '.')[end])
        push!(spans, BorrowCheckSpan(file, g.place.line, mark, isempty(g.target) ? _borrowck_label(g.code) : "this call is refused"))
    end
    help = g.kind === :internal ? String["this is an error of the borrow checker, and not of the program"] : isempty(g.target) || g.code === :half_precision || g.code === :unconfirmed_types ? _borrowck_short_help(g.code) :
        String[string("`", g.target, "` may be safe here, but nobody has audited it for these types. Use another function, or write out what it does")]
    return BorrowCheckDiagnostic(:error, g.kind, g.code, _borrowck_headline(g), func, spans, notes, help)
end

_borrowck_callee(@nospecialize(sig)) = (c = _borrowck_call(sig); String(split(c, '('; limit=2)[1]))

_borrowck_short_help(code::Symbol) =
    code === :try_block ? String["test the condition that would throw before, for example `length(v) >= i ? v[i] : 0`"] :
    code === :maybe_undefined ? String["give the variable a value before the first branch or loop"] :
    code === :mixed_bool ? String["return the same type everywhere"] :
    code === :loop_store ? String["store a new object in each round, such as `copy(x)`, or store it before or after the loop"] :
    code === :unknown_kind ? String["write the type as a literal, or declare the argument as `::Type{T}`"] :
    code === :unconfirmed_types ? String["for a calculation with constant numbers, write the result, such as `x + 0.3` instead of `x + 0.1 * 3.0`"] :
    code === :half_precision ? String["use `Float32` or `Float64`"] :
    code === :unknown_type ? String["declare the types of arguments, fields and elements, or add a type assertion such as `x::Int`"] :
    code === :global_value ? String["declare the global as `const`, or pass its value as an argument"] :
    code === :inbounds ? String["leave out the `@inbounds`"] :
    code === :setup ? String["start Julia without `--check-bounds=no`"] :
    code === :not_audited ? String["use a function that can be checked, or declare one of your own with `@own trusted=reason` if you are sure that it is safe"] : String[]

#################
# check_program #
#################

"""
    ProgramReport

The result of [`check_program`](@ref).

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).

- `status`: `:no_violations` if the program was accepted, `:rejected` if it breaks a rule, or `:refused` if it could not be checked. None of them is a guarantee: nothing about the
  checker is proven.
- `diagnostics`: all errors and warnings with their details, as a vector of [`Base.BorrowCheckDiagnostic`](@ref).
- `violations`: the errors as a vector of [`BorrowCheckError`](@ref), also those that only say that something could not be checked.
- `lints`: likewise, for what has nothing to do with memory safety.
- `trusted`: the functions whose signatures were taken for granted, as tuples of name, argument types and reason.
- `hints`: where objects are cleared before the next collection, as named tuples `(; func, variable, line, finalizer)`.
"""
struct ProgramReport
    entry::String
    status::Symbol
    violations::Vector{BorrowCheckError}
    lints::Vector{BorrowCheckError}
    trusted::Vector{Tuple{String,Any,String}}
    hints::Vector{@NamedTuple{func::String, variable::String, line::Int, finalizer::Bool}}
    methods::Int
    diagnostics::Vector{BorrowCheckDiagnostic}
    function ProgramReport(entry, violations, lints, trusted, hints, methods, diagnostics)
        # The only way to get a report, so that each error counts. An error without a diagnostic would not be shown
        errors = BorrowCheckDiagnostic[d for d in diagnostics if d.level === :error]
        isempty(errors) == isempty(violations) || throw(ArgumentError("ProgramReport: errors without a diagnostic, or the other way around"))
        status = isempty(errors) ? :no_violations : any(d -> d.kind === :violation, errors) ? :rejected : :refused
        return new(entry, status, violations, lints, trusted, hints, methods, diagnostics)
    end
end

"""
    Base.ProgramCheckError(report::ProgramReport)

[`@check_program`](@ref) did not run a program, because [`check_program`](@ref) did not accept it. The `report` has the reasons.

!!! warning
    This is a part of the borrow checker, which is experimental and may change. See the warning in [`@borrowck`](@ref).
"""
struct ProgramCheckError <: Exception
    report::ProgramReport
end
function showerror(io::IO, e::ProgramCheckError)
    print(io, "ProgramCheckError: `", e.report.entry, "` was not run\n\n")
    _borrowck_show_diagnostics(io, e.report)
end

function show(io::IO, r::ProgramReport)
    print(io, "ProgramReport(", r.entry, ", ", repr(r.status), ")")
end

const _BORROWCK_MAX_SHOWN = 20

function _borrowck_show_diagnostics(io::IO, r::ProgramReport)
    ds = r.diagnostics
    for d in ds[1:min(end, _BORROWCK_MAX_SHOWN)]
        show(io, MIME("text/plain"), d)
        print(io, "\n\n")
    end
    length(ds) > _BORROWCK_MAX_SHOWN && print(io, length(ds) - _BORROWCK_MAX_SHOWN, " more are in the field `diagnostics` of the report\n\n")
    errors = count(d -> d.level === :error, ds)
    warnings = length(ds) - errors
    number(n, what) = string(n, " ", what, n == 1 ? "" : "s")
    if errors > 0
        printstyled(io, "error"; color=:light_red, bold=true)
        printstyled(io, ": `", r.entry, "` ", r.status === :rejected ? "breaks the rules of the borrow checker" : "is refused, as it is not known to be memory safe",
                    ": ", number(errors, "error"), warnings == 0 ? "" : string(", ", number(warnings, "warning")); bold=true)
        codes = unique!(Symbol[d.code for d in ds if d.level === :error])
        print(io, "\nFor more about ", length(codes) == 1 ? "this error" : "these errors", ", try ", join(map(c -> string("`Base.borrowck_explain(:", c, ")`"), codes[1:min(end, 3)]), ", "),
              length(codes) > 3 ? ", ..." : "", ".")
    elseif warnings > 0
        printstyled(io, "warning"; color=:yellow, bold=true)
        printstyled(io, ": ", number(warnings, "warning"); bold=true)
    end
    nothing
end

function show(io::IO, ::MIME"text/plain", r::ProgramReport)
    if !isempty(r.diagnostics)
        _borrowck_show_diagnostics(io, r)
        r.status === :no_violations && print(io, "\n\n")
    end
    r.status === :no_violations || return nothing
    print(io, r.entry, ": ")
    printstyled(io, "no violations found"; color=:green, bold=true)
    print(io, "\n  The borrow checker is experimental. This is not a guarantee that the program is memory safe.")
    print(io, "\n\n  ", r.methods, r.methods == 1 ? " method was" : " methods were", " checked.")
    if !isempty(r.hints)
        print(io, "\n  cleared early:")
        for h in r.hints
            print(io, "\n    ", h.variable, " in `", h.func, "`, line ", h.line, h.finalizer ? " (finalizer)" : " (buffer)")
        end
    end
    print(io, "\n  This relies on the checker, the compiler, the collector and the runtime, on the caller of the entry point,",
              "\n  and on these signatures:")
    for (name, sig, reason) in r.trusted
        print(io, "\n    ", name, _borrowck_sig(sig), ": ", reason)
    end
    nothing
end
_borrowck_sig(@nospecialize sig) = (p = (unwrap_unionall(sig)::DataType).parameters; string("(", join(p[2:end], ", "), ")"))

"""
    check_program(f, types=(); world) -> ProgramReport

Look for violations of the rules of the borrow checker in the program that starts with a call of `f` with arguments of the
given `types`. That none are found is not a guarantee that the program is memory safe.
Nothing is executed. All code that can be reached from there is checked: methods that were defined with [`@borrowck`](@ref) or
[`@own`](@ref), and closures and methods of Base that they use.

What the checker does not know is refused, and so is each program with code that Julia's compiler is known to get wrong, such as a `try`. The report shows each error with its place in the
source, the reason, and what can be done. [`Base.borrowck_explain`](@ref) says more about the code of an error.

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

# Examples
```jldoctest
julia> @borrowck function mean(v::Vector{Float64})
           s = 0.0
           for i in 1:length(v)
               s += v[i]
           end
           return s / length(v)
       end;

julia> check_program(mean, (Vector{Float64},)).status
:no_violations

julia> @borrowck function twice()
           v = [1, 2]
           t = Threads.@spawn sum(v)
           return sum(v) + fetch(t)
       end;

julia> check_program(twice).violations[1].rule
:use_after_move

julia> @borrowck function first_or_zero(v::Vector{Int})
           try
               return v[1]
           catch
               return 0
           end
       end;

julia> r = check_program(first_or_zero, (Vector{Int},)); r.status, r.diagnostics[1].code
(:refused, :try_block)
```
"""
function check_program(@nospecialize(f), @nospecialize(types = Tuple{}); world::UInt = get_world_counter())
    (; mi, name) = _check_entry(f, types, world)
    if JLOptions().check_bounds == 2
        # otherwise there would be an error for each access
        d = BorrowCheckDiagnostic(:error, :refusal, :setup, "programs cannot be checked in this session", "", BorrowCheckSpan[], String["Julia was started with `--check-bounds=no`"], _borrowck_short_help(:setup))
        return ProgramReport(name, BorrowCheckError[_borrowck_plain(d)], BorrowCheckError[], [], [], 0, BorrowCheckDiagnostic[d])
    end
    if JLOptions().compile_enabled == JL_OPTIONS_COMPILE_OFF || JLOptions().compile_enabled == JL_OPTIONS_COMPILE_MIN
        flag = JLOptions().compile_enabled == JL_OPTIONS_COMPILE_OFF ? "`--compile=no`" : "`--compile=min`"
        d = BorrowCheckDiagnostic(:error, :refusal, :setup, "programs cannot be checked in this session", "", BorrowCheckSpan[], String["Julia was started with $flag"], _borrowck_short_help(:setup))
        return ProgramReport(name, BorrowCheckError[_borrowck_plain(d)], BorrowCheckError[], [], [], 0, BorrowCheckDiagnostic[d])
    end
    r = _check_ownership(f, types; world)
    r.status === :no_violations || return r
    return _check_again(r, mi, world)
end

function _check_entry(@nospecialize(f), @nospecialize(types), world::UInt)
    tt = signature_type(f, types)
    world <= get_world_counter() || throw(ArgumentError("check_program: this world is in the future"))
    match, _ = Compiler._findsup(tt, nothing, world)
    match === nothing && throw(ArgumentError("check_program: no unique method matches $tt"))
    return (; mi = specialize_method(match), name = string(match.method.name, _borrowck_sig(tt)))
end

# An exception in the checker, as an error of the report. Nothing is known about the program then
function _borrowck_failure(part::String, @nospecialize(e))
    text = try
        first(sprint(showerror, e)::String, 400)
    catch e2
        e2 isa InterruptException && rethrow()
        ""
    end
    return BorrowCheckDiagnostic(:error, :internal, :internal_error, "the borrow checker has failed, so nothing is known about this program", "", BorrowCheckSpan[],
        String[string(part, " has failed with a `", nameof(typeof(e)), "`", isempty(text) ? "" : ": ", text)], String["this is an error of the borrow checker, and not of the program"])
end

# The plain form of an error
function _borrowck_plain(d::BorrowCheckDiagnostic)
    msg = d.kind === :internal ? string(d.message, ": ", join(d.notes, "; ")) : isempty(d.notes) ? d.message : string(d.message, ": ", d.notes[1])
    isempty(d.spans) && return BorrowCheckError(d.code, msg, "?", "?", 0)
    return BorrowCheckError(d.code, msg, d.func, d.spans[1].file, d.spans[1].line)
end

# The second checker has to accept the program too
function _check_again(r::ProgramReport, mi::Core.MethodInstance, world::UInt)
    diagnostics = copy(r.diagnostics)
    try
        v = invoke_in_world(Compiler.bck_world(), _borrowck_verdict, world, mi)
        ps = v.problems
        problems = Any[p for p in ps if p.kind !== :lint && p.kind !== :violation]
        for g in _borrowck_groups(problems)
            push!(diagnostics, _borrowck_refusal(g))
        end
        for p in ps
            p.kind === :violation || continue       # both checkers have the same lints
            push!(diagnostics, _borrowck_second_violation(p))
        end
        # Whatever happens above, a program without an error in the report was accepted by the checker
        v.accepted || any(d -> d.level === :error, diagnostics) || error("the program was refused without a reason")
    catch e
        e isa InterruptException && rethrow()
        push!(diagnostics, _borrowck_failure("the second checker", e))
    end
    violations = BorrowCheckError[_borrowck_plain(d) for d in diagnostics if d.level === :error]
    # (The hints stay in the report, as they are in the compiled code whatever the second checker says)
    return ProgramReport(r.entry, violations, r.lints, r.trusted, r.hints, r.methods, diagnostics)
end

# To be called in the world of the checker, in which nobody has changed it. The system image has it, but not that with which it is built
function _borrowck_verdict(world::UInt, mi::Core.MethodInstance)
    isdefined(Compiler, :BorrowCore) || error("this build of Julia does not have the second checker")
    core = Compiler.BorrowCore
    v = core.verdict(world, mi)
    return (; accepted = core.accepted(v)::Bool, problems = Any[p for p in v.problems])
end

function _borrowck_second_violation(p)
    k = something(findlast(x -> !x.julia, p.path), min(length(p.path), 1))
    k == 0 && return _borrowck_violation(BorrowCheckError(p.code, p.text, "?", "?", 0))
    place = p.path[k]
    notes = k == length(p.path) ? String[] : String[string("this happens in ", _borrowck_place(p.path[end]))]
    return _borrowck_violation(BorrowCheckError(p.code, p.text, string(place.method.name), string(place.method.file), place.line); other = k == length(p.path) ? p.other : 0, notes)
end

# What the first checker finds
function _check_ownership(@nospecialize(f), @nospecialize(types = Tuple{}); world::UInt = get_world_counter())
    (; mi, name) = _check_entry(f, types, world)
    violations = BorrowCheckError[]
    lints = BorrowCheckError[]
    diagnostics = BorrowCheckDiagnostic[]
    trusted = Tuple{String,Any,String}[]
    hints = @NamedTuple{func::String, variable::String, line::Int, finalizer::Bool}[]
    n = 0
    try
        prog, _ = invoke_in_world(Compiler.bck_world(), Compiler.borrowck_program, mi, world)::Tuple{Compiler.BckProgram,Compiler.BckFn}
        for fn in prog.fns
            fn.status === :trusted || (n += 1)
            for v in fn.violations
                e, d = _borrowck_locate(fn, v, :error)
                # One message is enough for a call of a function from Base that cannot be checked
                if fn.status === :library || fn.status === :model
                    any(o -> o.rule === e.rule && o.line == e.line && o.func == e.func && o.file == e.file, violations) && continue
                end
                e in violations || (push!(violations, e); push!(diagnostics, d))
            end
            for v in fn.lints
                e, d = _borrowck_locate(fn, v, :warning)
                push!(lints, e)
                push!(diagnostics, d)
            end
            for h in fn.hints
                variable = strip(Compiler.bck_varname(prog, fn, h.var), '`')
                push!(hints, (; func = string(fn.mi.def.name), variable = String(variable), line = Compiler.bck_line(fn, h.after), finalizer = h.fin))
            end
        end
        append!(trusted, unique(Tuple{String,Any,String}[(string(f), sig, reason isa String ? reason : string("does what `Base.", reason, "` does"))
                                                         for (f, sig, reason) in prog.trusted]))
        sort!(trusted; by = t -> (t[1], string(t[2])::String))
    catch e
        e isa InterruptException && rethrow()
        d = _borrowck_failure("the first checker", e)
        push!(diagnostics, d)
        push!(violations, _borrowck_plain(d))
        empty!(hints)
    end
    return ProgramReport(name, violations, lints, trusted, hints, n, diagnostics)
end

# Report a violation where the user can do something about it: the call of code from Base, not that code
function _borrowck_locate(fn, v, level::Symbol)
    msg = Compiler.bck_message(fn, v)
    idx = v.idx
    inner = fn
    while (fn.status === :library || fn.status === :model) && fn.caller !== nothing
        idx = fn.calleridx
        fn = fn.caller
    end
    if inner === fn
        e = _borrowck_error(v.rule, msg, fn.mi, Compiler.bck_line(fn, idx))
        short = BorrowCheckError(e.rule, v.msg, e.func, e.file, e.line)     # the other line is shown
        return e, _borrowck_violation(short; level, other = v.other > 0 ? Compiler.bck_line(fn, v.other) : 0)
    end
    m = inner.mi.def
    name = m.name
    if inner.status === :model
        # the name of what was called instead
        stmt = fn.ir.stmts[idx][:stmt]
        if isexpr(stmt, :call)
            f = stmt.args[1]
            f isa GlobalRef && f.name === :kwcall && length(stmt.args) >= 3 && (f = stmt.args[3])
            f isa GlobalRef && (name = f.name)
        end
    end
    head = string("`", name, "` cannot be used like this, or is not supported")
    at = inner.status === :model ? "" : string(" (at ", m.file, ":", Compiler.bck_line(inner, v.idx), ")")
    e = _borrowck_error(v.rule, string(head, ": ", msg, at), fn.mi, Compiler.bck_line(fn, idx))
    return e, _borrowck_violation(BorrowCheckError(e.rule, head, e.func, e.file, e.line); level, notes = String[string(msg, at)])
end

"""
    @check_program f(args...)

Check the program that starts with this call with [`check_program`](@ref), and run it only if it is accepted.
Otherwise throw a [`Base.ProgramCheckError`](@ref), which shows all errors.

!!! warning
    The borrow checker is experimental and may change. Code that it accepts may still release memory too early or be unsafe,
    because of bugs in the checker. Do not use it where correctness matters.

# Examples
```jldoctest
julia> @borrowck add_one(n::Int) = n + 1;

julia> @check_program add_one(3)
4
```
"""
macro check_program(ex)
    isexpr(ex, :call) || throw(ArgumentError("@check_program: expected a call"))
    any(a -> isexpr(a, (:parameters, :kw, :...)), ex.args) && throw(ArgumentError("@check_program: keyword arguments and `...` are not supported"))
    return quote
        local f = $(esc(ex.args[1]))
        local args = ($(map(esc, ex.args[2:end])...),)
        _check_call(f, args)
        f(args...)
    end
end

function _check_call(@nospecialize(f), @nospecialize(args::Tuple))
    r = check_program(f, Tuple{Any[Core.Typeof(a) for a in args]...})
    r.status === :no_violations || throw(ProgramCheckError(r))
    return r
end

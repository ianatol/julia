# Borrow checker

!!! warning "Experimental"
    The borrow checker is experimental, and its interface and rules may change. The guarantee below is a goal, and is **not
    reached yet**. Nothing about the checker is proven formally. Code that it accepts may still release memory that is in use,
    race, or be unsafe in another way, because of bugs in the checker. Reviews so far have each found such errors. Do not use it
    where correctness matters. See also [Known gaps](@ref borrowck-known-gaps).

The borrow checker is a static analysis on top of the garbage collector. In checked code it also hints to the
collector where an object is dead, so that it can be cleared before the next collection. It does not change how
unannotated code is compiled or run. Its goal is this guarantee:

> A fully borrow-annotated program with no borrow violations can be proven memory safe at compile time.

This document defines each word of that sentence, and describes how the checker is meant to work. Where it says that something is
safe, valid or cannot happen, this is the intention, and the implementation may differ. It is the contract between the compiler pass
(`Compiler/src/ssair/borrowck.jl`) and the library (`base/borrowck.jl`). The operations
and the rules in their exact form are [below](@ref borrowck-operations). If the parts
disagree, the most restrictive one applies until the text is corrected. Examples with the expected verdicts are in
`test/borrowck`.

## Memory safe

An execution is memory safe if it never does any of the following:

1. **Dangling access**: use of a raw pointer after the object it points into was collected. The collector may take any
   object that is not reachable from a *live* variable, a `GC.@preserve` region that is still open, a global, a
   suspended task, or an object whose finalizer is still to run. A raw pointer keeps nothing alive.
2. **Use after free, double free, invalid free**, of memory that is managed by hand (`Owned`), and of a finalizer's
   resource or an array buffer that was cleared because of a hint.
3. **Out-of-bounds access.** A failing bounds check that throws is safe.
4. **Data race**: two tasks access the same location without synchronization, and at least one access is a write.
5. **Type confusion**: an access to memory as a type it does not hold.

Leaks, deadlocks, exceptions, stack overflow, running out of memory, and reading unspecified *plain bits* from `undef`
memory are not memory-safety errors. But for some types these bits need not be a proper value, and then functions of Base
that rely on it can make one of the errors above. See [Values that Base relies on](@ref borrowck-values).

Because of the collector, an ordinary reference never dangles, whatever a program does within one task. The rules
below are about what remains: raw pointers, objects shared between tasks, finalizers, and hints.

## Kinds of types

| kind | types |
|:--|:--|
| plain | hold no reference: numbers, `Ptr`, immutable structs of these |
| immutable | `String`, `Symbol`, types, functions without captures, immutable structs and tuples of plain, immutable or synchronized types, mutable structs that only have `const` fields of these types |
| synchronized | `Threads.Atomic`, `Channel`, `ReentrantLock`, `Threads.Event`, `Locked`, and mutable structs in which each field is `const` or `@atomic` and of a plain, immutable or synchronized type |
| tracked | all others: `Array`, `Memory`, `Dict`, `Task`, other mutable structs, closures and immutable structs that hold a tracked value, `Core.Box`, abstract types and `Any` |

Immutable and synchronized values are called *shared*, and may be used by everyone. The rules are about tracked
values.

## Rules

Within a method, tracked values that may refer to each other form a **region**: storing `x` in `y`, putting both into
one tuple, or assigning both to one variable puts them into the same region, for the whole method. Loading from a
value stays in its region. Each region belongs to one task, and to one function call or one of its callers.

* **Ownership.** A method owns the regions that it creates, and those of its `:move` arguments. A region is given away
  as a whole: by passing it to a `:move` argument, to a task, `put!` or `Locked`, by returning it, or by `drop!`.
  After that, nothing in it may be used. That includes handlers of exceptions that may have come later.
* **Borrowing.** A `:borrow` argument is only read, a `:mut` argument may be changed. Neither may be given away.
* **Aliasing.** Arguments with different regions in the signature must be in different regions, unless both are
  `:borrow`.
* **Results.** A result is fresh, or in the region of an argument that the signature names.
* **Pointers.** `pointer(a)` is only valid inside of `GC.@preserve a`, until the region of `a` is changed by storing a
  reference, given to a `:mut` argument, or given away. So it does not survive a `push!`. It cannot be stored,
  returned, or given to a task, and no pointer is usable in a handler. A cast to another element type keeps it valid only
  between types for which every pattern of bits is a value (numbers other than `Bool`, and structs of these outside of Base).
* **Globals** are constant and shared. The same holds for objects that are literals in the code.
* **Finalizers** may access the plain fields of their object, and its shared fields, but no other tracked object. The
  collector runs them at any time, also when such an object is still in use, or was finalized already. For the same
  reason they do not communicate with other tasks: no `take!`, `put!`, `fetch`, new task, or store of a reference into a
  synchronized object. Atomic counters are fine.
* **Bounds.** Array accesses are checked at run time. `@inbounds` is a violation.
* **Containers under iteration.** `map`, `filter`, `sum`, `sort` with `by`, comprehensions and others compute a length
  once and rely on it. The functions that they call must not be able to change what is iterated over
  (`aliased_arguments`). If they may change its elements, then no object of the type of the container may be reachable from an
  element, going by the types: with `struct Node; siblings::Vector{Node}; end`, a function that changes the nodes in a `Vector{Node}` is
  refused, and so is one for elements of an abstract type. For views, `enumerate`, `zip` and generators this is about the arrays below, and all
  arrays with the same type of element count as one type. `sum(x -> (push!(x, 1); 0), v)` for a `Vector{Vector{Int}}` is accepted.
  A `for` loop checks each time, and may change its array.
* **Objects with pointers.** Only trusted functions create or change a struct that has a field of a type `Ptr` and is not
  plain, since the trusted functions that use the pointer rely on it.

A second reference to a value in the same task is not a violation as such: one may iterate over an array and write to
it. The exclusive borrows of `borrow_mut` are also checked, as a lint: they matter for the meaning of a program but
not for memory safety.

### Violations

`check_program` reports a rule and a line for each. What is not known to be safe is also an error, with a [code of its own](@ref borrowck-errors).

| rule | violated by |
|:--|:--|
| `use_after_move` | use of a value whose region was given away or dropped |
| `aliased_arguments` | arguments in one region where the signature keeps them apart |
| `dangling_pointer` | use of a pointer that is no longer valid, or has no known origin |
| `not_owned` | giving away or dropping something borrowed |
| `read_only` | changing something in a `:borrow` region |
| `signature` | a body that does not do what its `@own` says; an `@own` that names no argument, or one that its statement cannot be about |
| `shared_state` | use of a global or literal that is not shared, or not constant |
| `finalizer` | a finalizer that loads a tracked value, uses its object otherwise, or communicates |
| `bounds` | an access that is neither checked nor within a statically known size |
| `no_signature` | a method without `@borrowck` or `@own` that checked code calls. In the field `violations`, it can also be `unsupported` |
| `unsupported` | everything the checker does not understand, with a reason |

## Signatures

```julia
@borrowck function f(args...) ... end
@own [trusted=:reason] [arg=mode ...] [ret=origin] function f(args...) ... end
```

| mode | the function |
|:--|:--|
| `:borrow` | only reads the region |
| `:mut` | may change it, but returns it to the caller complete |
| `:move` | takes it |
| `into(other)` | may link the argument with the argument `other`: both are one region, with the stronger mode of the two. Also needed if a function should accept two arguments that are linked already |

| origin | the result |
|:--|:--|
| `:fresh` | is in a new region, which the caller owns |
| `:static` | is shared |
| an argument name | is in the region of that argument |

* What is omitted is `:borrow` for an argument and `:fresh` for the result. `@borrowck` is `@own` without any
  statement.
* Modes of arguments with plain or shared types have no effect, as this can depend on type parameters. If the declared type of the
  argument already says that it never has a tracked reference, as in `n=:mut` for `n::Int`, then this is a `signature` violation. So is
  `into(other)` for a tracked argument, or `ret=other` for a tracked result, if `other` has no tracked reference in this call.
* `self` names the called object of a closure or functor, also if the method has keywords. If an argument has the name `self`, then it is
  this argument.
* A checked `@borrowck` or `@own` method that has a violation throws a `BorrowCheckError` when called. Violations in its closures
  and in inferred functions that it calls count as its own. It does not matter how the closure is called: `map(f, xs)` is checked through
  the model of `map`, and a violation that only shows in the model, because it calls `f` twice, is one of the method. A violation in
  a function of a library that is not a model does not make the method throw. But the function then counts as unknown, which `check_program` reports, and which prevents hints
  for all that it gets. `unsupported` alone does not have the effect either.
* A method that was refused is never inlined, not even with `@inline` at the call: its callers were compiled as if it returned. Neither is one with
  hints, nor one that was not checked yet, as in a cycle of methods that call each other.
* The compiler does this, so methods that it does not optimize
  are not rejected, and get no hints: those run with `--compile=min` or `--compile=no`, or in a module with these options or
  `infer=false`. `check_program` works there as usual. Nor does an interpreter other than the one of Julia itself, as it can have a table with other methods.
* What the compiler checks is the same code as in `check_program`. Hints go into the code that runs, in which calls may have been evaluated or removed
  already, so that is analyzed as well, and there are only hints if nothing that was refused in the complete code is missing in it (`bck_accounts_for`).
* `check_program` infers a program again, with constants, and may see that some code cannot be reached where the compiler does not.
  So it also infers each method with a signature that the program may call in the way the compiler does (`bck_compiled_error`), for the types of the call
  and for those that code is compiled for, if they are different, as for a `Function` that is only passed on. What it finds there
  is a violation of the program.
* Anonymous functions, closures, methods of Base without a signature, and generated keyword and default-argument
  methods are *inferred*: they get the weakest modes that their bodies allow.

The markers `move(x)`, `borrow(x)`, `borrow_mut(x)` and `drop!(x)` may be used in checked code. `drop!` ends the life
of the whole region of `x`. Library types: `Owned{T}(n)` is memory from `malloc`, with checked access that throws
after it was freed. `Locked(x)` takes `x`, and `with_lock(f, l)` calls `f` with it as a `:mut` argument while the lock
is held. It throws if the task already holds the lock. (`Base.Lockable` is reentrant: nested calls give out the same
object twice. It is not supported.) `checked_pointer(a, n)` is `pointer(a)`, but throws if `a` has fewer than `n`
elements, so that `n` elements are known to be valid if `n` is a literal.

## [Values that Base relies on](@id borrowck-values)

Trusted functions, and Base itself, take for granted that a value has what its constructor makes sure of: that the last
element of a `StepRange` is one of its elements, that the fields of an `IOBuffer` belong together. The types do not say so. So
the checker accepts only what is known to keep this. Everything else is `unsupported`: `check_program` rejects the program, and the method
gets no hints, but it can be called. The messages start with a fixed phrase, so that refusals can be counted:

| phrase | refused | accepted |
|:--|:--|:--|
| `values that are not initialized` | `Vector{T}(undef, n)`, `Memory{T}(undef, n)`, `Owned{T}(n)`, `similar`, `resize!`, `Ref{T}()`, and `new` that leaves out a field, if `T` holds plain bits that need not be a proper value: `Bool`, ranges, and all types of Base that are not listed, also inside of other types | numbers, `Char`, primitive types and structs from outside of Base, `Tuple`, `NamedTuple`, `Complex`, `Pair`, `CartesianIndex`, `Some` of these. All references, as they are null at first, and reading that throws. The constant length 0. `Vector{Bool}(undef, n)`, if the next statement is `fill!(v, x)` with a `Bool` |
| `bits as a value` | `reinterpret` to such a type, and literals and constant globals that are, or have in an immutable field, a range or a `SubString` that its constructor would not make | `reinterpret` between numbers, and to `Char` |
| `an internal function of Base` | a call of a function that returns such a type and is not public, as `Base.unchecked_oneto`, also if it is only a value there: `map(Base.unchecked_oneto, v)` | the same call in Base, if the code there names the function |
| `a function of Base that is not listed` | a pure function that returns such a type and is not in the list below, although it is public. Nobody looks at its code, nor at functions that are given to it, as in `f ∘ g` | the functions in the list. A public function that is not pure is checked as a part of the program |
| `a field of an object of Base` | use of a field of a type of Base whose objects can change, by code outside of Base. Also in Base: fields of `Locked`, and changes of `Array`, `IOBuffer`, `Dict`, `ReentrantLock`, `Channel` and others | `Ref(x).x`, the value of an `Atomic`, captured variables. Fields of immutable objects |
| `the length of a range` | `collect(a:b)` if it could be the range of all integers: its length is computed as 0. `eachindex`, `axes`, `keys`, `pairs`, `LinearIndices` and `CartesianIndices` of a range that may have more than `typemax(Int)` elements: they are taken from a negative length | for `collect`, an end that is a constant, a length, an even multiple, a quotient or a remainder, and `[i for i in a:b]`, which throws then. For the others both ends have to be known like this, or be a start of 1. All of them for arrays, and `for i in a:b` |
| `a buffer from outside of the program` | `take!` and `takestring!`, unless the buffer can be followed back to a call of `IOBuffer()` in the program: through variables, arguments of checked functions and their results. One that is taken out of an object, is an argument of the entry point, or comes from a trusted function of the program, is not. If it was made from an array, somebody else has this array | a buffer that the program makes with `IOBuffer()`. All other constructors are refused, as they store an array in a field |
| `a task that may have been started` | `schedule(t)`, or a change of `t.sticky`, unless the method itself created `t` and does nothing else with it that could run before, except for `t.sticky = x`, `istaskstarted`, `istaskdone` and `istaskfailed`. Base does not check it | `Threads.@spawn`, and `t = Task(f); schedule(t)` |

The listed functions are in `base/borrowck.jl`, with the types of their arguments (`BCK_MAKERS`): the constructors of ranges and what goes
through them (`:`, `range`, `reverse`, `intersect`, `r[s]`), the axes and indices of arrays, strings, tuples and ranges, `eachsplit`,
`codeunits`, and what only wraps its arguments or returns a part of them, like `enumerate`, `zip` and `first` of a tuple. An entry says that the
function makes proper values for all proper arguments of these types. The compiler finds those of arrays in the table of trusted functions.

If an argument has a union or an abstract type, then each of these rules applies if the value could be of the type in question.

The array that `take!` returns never gets a hint, as a method may be called with any `IOBuffer` if the whole program was not
checked. Arguments of the entry point, results of code that is not checked, and what objects that can change held before are taken to be proper values.

## Fully annotated program

A program is an entry point (a function and concrete argument types) and everything reachable from it. It is fully
annotated if every reachable method is one of:

* **checked**: defined with `@borrowck` or `@own`, or a closure in such a method;
* **library**: a method of Base or Core without a signature, which is inferred and then checked in the same way;
* **pure**: a call of a Base or Core method in which all types, also those of functions among the arguments, come from
  Base or Core, no argument or result is tracked, and inference finds the effects `noub` and `inaccessiblememonly`. It
  cannot touch anything tracked, and is left out. This covers arithmetic and ranges. For an internal function of Base see
  [below](@ref borrowck-promises);
* **trusted**: marked `@own trusted=:reason`, or in the audited table in `base/borrowck.jl`. Its signature is an
  axiom, and every report lists each one that is used.

`check_program(f, types)` runs without executing `f` and returns a report with a `status`:

| status | text | meaning |
|:--|:--|:--|
| `:no_violations` | no violations found | the checker found no violations |
| `:rejected` | breaks the rules of the borrow checker | at least one rule is violated |
| `:refused` | is refused, as it is not known to be memory safe | no violation was found, but not everything could be checked |

None of these is a guarantee: that no violations are found does not prove that the program is memory safe, and the checker itself is not
proven to be right. The caller of the entry point has the obligations of its signature. The result holds for the world age
in which it was checked, and not with `--check-bounds=no`.

### [Two checkers](@id borrowck-two-checkers)

`check_program` asks two checkers. The first one (`Compiler/src/ssair/borrowck.jl`) is the one that the compiler also runs for each annotated method, and that finds the hints. It is
described in this document. It has many special rules for functions of Base, and reviews have found programs that it wrongly accepts.

If it finds no error, then the second one has to accept the program as well (`Compiler/src/ssair/borrowck/`, with a description in `interface.md`). It accepts only a small part of the
language, refuses each call that it cannot read and that nobody has audited, and refuses code of some shapes for which the compiler is known to make mistakes: each `try`, a variable that may have no value, a `Bool` that is something else in another
case, and a reference that is stored in a loop, unless a new object is stored each time. This is a list, made by hand from the mistakes that were found, and it looks at the code before the optimiser has changed it. It is no promise that the compiler gets everything else right. Before it says yes,
it looks at the whole program a second time in another way, and compares. So many safe programs are refused, and also most functions of Base, for example `sum`, `sort!` and `println`. Audited are, among others, `push!`, `pop!`, `append!`, `resize!`, `empty!`,
`popfirst!`, `copyto!` and `fill` for vectors, `copy` for vectors and matrices, `collect(1:n)`, `get`, `haskey`, `d[k]` and `d[k] = v` for a `Dict` with `Int` keys, and `s[i]`, `ncodeunits`, `collect(s)` and `for c in s` for a `String`, some of them only for certain element types. `contrib/borrowck/audit.jl list` shows all of them.

A method that the compiler has checked alone was only seen by the first checker. That such a method runs without a `BorrowCheckError` does not mean that `check_program` accepts it.

### [Errors](@id borrowck-errors)

A report shows all errors of the checker that has found some, each with a code, the line in the program, the reason, and if possible what can be done:

```
error[try_block]: `first_or_zero` has a `try`, which cannot be checked
 --> example.jl:2 in `first_or_zero`
  |
2 |     try
  |     ^^^ a `try` starts here
  |
  = help: test the condition that would throw before, for example `length(v) >= i ? v[i] : 0`
```

`Base.borrowck_explain(:try_block)` prints more about a code, and `Base.borrowck_explain()` lists all. If something is wrong in a function of Julia, then the error is shown where the program
calls it, and a note says what it is. These are the same errors as a vector of `Base.BorrowCheckDiagnostic` in the field `diagnostics`. `@check_program` throws a `Base.ProgramCheckError` with the
report instead of running the program.

A refusal is never lost. Each exception in a checker, also `StackOverflowError`, and each disagreement between its parts is an error with the code `internal_error`. It says that the checker has failed
and not the program, which counts as refused. `ProgramReport` has the status `:no_violations` only if there is no error, and cannot be created otherwise.

### [Internal functions of Base](@id borrowck-promises)

Inference takes the `:noub` of `@assume_effects` for granted. Functions of Base that are not public have such promises although they do not check
their arguments, because those that call them do. A public function is taken to be safe for all arguments. So if code outside of Base
calls an internal function, by its name or as a value (`map(Base.f, v)`), then everything that it calls is searched for a promise of
`:noub`, up to the next public function (`bck_promise`). If there is one, then the call is `unsupported`: `an internal function of Base`. In Base
the same call is fine if the code names the function. A public function that is given an internal one is not pure, and its code is checked.
Trusted functions without a model, and broadcasting, take no internal functions. The intrinsic functions that divide without a check of the divisor
(`sdiv_int`, ...) count as such a promise in Base, as only the public functions that use them do the check. A few functions that work on the
names of keywords, and `supertype`, have the promise and are fine for all arguments (`BCK_HARMLESS`).

A method that is trusted because Base marks it with `@own trusted=:reason`, such as those of `Owned`, must not call a method of others, like an entry of the
table: a `sizeof` for the type of the element could be wrong.

A program can also bind a name of Base again: `@eval Core const typemax_Int = -1` turns off a check in `Matrix{T}(undef, m, n)`. What is known about a method
of Base holds for the names that it had when Julia was built. So a method of Base is `unsupported` if a name in its code has another binding
since then (`bck_is_rebound`): `a name of Base that was bound again`. This is asked for the methods whose code is checked, and for those that a trusted function
or a pure call can reach.

### [Values that are types](@id borrowck-types)

At run time, a method is found by the type of each argument, and that of the type `Int` is `DataType`, unless a signature asks for `Int` itself. For a constant,
inference does the same (its type there is `Core.TypeEgal{Int}`). For a value of which only the type `Type{X}` is known, such as `h.t` with a field `t::Type{Vector{Int}}`,
it does not: in `f(x::T) where T` it takes `T` for `Type{X}`, but the code that runs has `DataType` there, or `UnionAll` for some types
that are equal to `X`. Then the types of the result and of everything that depends on it are wrong, and an integer can be used as an object without any unsafe
function in the program. (This is a bug of inference. The checker cannot correct it, as it uses the same types.)

So a type is only accepted as an operand of a call if it is constant, or if its type is `DataType`, `Any` or another type of which `Type{X}` is no part. The same holds for the arguments of the
entry point; `check_program(f, (Core.Typeof(Int),))` is for a call `f(Int)`. If nobody looks at the code of the function (trusted, pure, or replaced by a
model), then no argument and no result may hold such a value either, in a field or as an element. If a trusted function of the program calls a method for which `T` is
such a type, it is refused as well. All of this is `unsupported`: `a type that is not constant`. Builtin functions, such as `===`, `isa`, `getfield` and `tuple`, take any type.

### Promises of others

Nothing shows that an `@assume_effects` outside of Base is true, and with a false one inference may evaluate a call while it compiles, or remove
it. So a method that has one is `unsupported`, whether it is for the whole method or for one call in it, wherever the program gets to it, even if the method is
trusted, or if a trusted method calls the one with the promise. (Where inference does not know what a trusted method calls, it removes nothing either.) The same goes for the other ways to promise something about a computation:

* `sdiv_int`, `udiv_int`, `srem_int` and `urem_int` check nothing. They are only accepted with a constant divisor other than 0 and -1, or all bits set. (`div`, `rem` and
  the like are fine.)
* `@simd ivdep` promises that a loop has no dependencies, and is refused, like each `loopinfo` that is not known. `@simd` alone promises nothing about memory.
* An atomic access with an explicit order that is weaker than `:acquire` for a load or `:release` for a store. Another task could see an object that is not
  finished. The order must be constant. `x.f` has no order, which is weaker still, so it is refused unless the field is plain bits: use `@atomic x.f`.

### Calls without keywords

A function with keywords is split by lowering. The body, which has the signature, is a method of its own, and `f(x)` calls another method, which
only calls the body with the default values. That one is inferred and checked like a closure. It is recognized by its code: what it returns is a call of a
function with one method, which has a signature, comes from the same line, takes the keywords first and then the arguments of this method, in their order
(`bck_is_keywordless`). It does not work for a local function with keywords: that one is in a `Box`, so its calls are not resolved.

### Functions that the checker knows

The checker treats some functions of Base in its own way: those in the table of trusted functions, those with an operation of their own (`Task`,
`pointer`, `drop!`, ...), and those that it looks through to find out where a value comes from (`iterate`, `:`, `length`, `t[i]`, ...). A
program can define methods of all of them for its own types. So each of these cases applies only if all methods that the call can reach belong to
Julia itself (`bck_is_own_call`). Otherwise it is a call like any other, and the method of the program needs a signature. A method
that is defined later invalidates the code that was checked.

### Which methods a call can get to

If the types of the arguments are not known exactly, then inference finds the methods with intersections of types. `typeintersect` is wrong for some signatures, mostly
those with a `Union` that has type variables: it finds no value where there are some. Then inference does not know that a method exists which
the call gets to when it runs. The checker does not repair this. It refuses each such call, unless a second test shows that nothing is missing
(`bck_all_found`): for all methods of the function, one after the other, either the lookup found it, or a method that is more specific for all of these values,
or both signatures have no value in common for a simple reason, such as two arguments of different concrete types. This test is in `borrowck_disjoint.jl`. It does not call `typeintersect`,
and says "maybe" if in doubt. The signature that the lookup gives for each method is tested as well.
A method that is defined later may not invalidate the code for the same reason, so the checked method gets an edge to all methods of the function.

In code of Base, only the methods of others are looked at that way, because what Base does with its own methods was audited or tested as a whole.

### Trusted functions

A trusted function must be memory safe for **every** argument that satisfies its signature and types, like a safe
function with an `unsafe` block in Rust. It does its own checks and its own `GC.@preserve`. For a `Ptr{T}` argument,
it may assume one valid `T`, and no more. `memcpy` with a length can therefore not be trusted, only a wrapper that
takes arrays and checks them. "Every argument" includes values that no constructor of the program would make: a struct of
the program that holds only numbers can also come from memory that is not initialized (`Vector{T}(undef, n)`) or from
`reinterpret`, with any bits. If a trusted function relies on what the constructor of such a struct makes sure of, as that an index is in
bounds, it has to check this again, or the struct needs a field that is a reference. It must not block, give a reference to another task, or store one in a synchronized object:
those need the operations `recv`, `send`, `spawn`, `join` and `store`. An object that it lets a finalizer or an exception handler get may be kept
by others, and this is not a violation, but it costs hints: see "Caught exceptions" below.

An entry of the table applies to argument types that it lists, and only if the function calls no code outside of Base
for them. `sort!(::Vector{Float64})` can be an entry, and `sort!` for elements with a user-defined `isless` cannot. An
entry for a function that takes functions names a **model**: a checked method that does the same with plain loops, and
is put into the abstract program in its place, so that the calls are checked. The model must call the function whenever the real
one does, and more often if in doubt: `any` and `all` go on after `missing`, while `count` throws. `map`, `ntuple`, `foreach`, `sum(f, v)`, `filter`,
comprehensions and `with_lock` need one.

Somebody can define a method of a function that Base calls internally, like `fill!` or `similar` for a type of element, or
`copyto!` for a function that is broadcast. Such a method could keep the array, or return one that others have. So an entry
is only used if this cannot be the case for the types at hand (`bck_not_closed`). The rule is that everything that the
function can call has to be known. What is not known is refused:

* **Each call is resolved.** The code of the function is searched, from one method to the next. A call that inference
  resolved has an edge to every method that it may reach, and a method that is defined later invalidates the code that relied
  on the entry. A call that it did not resolve has no edge, now or later. Examples are the `copyto!` in `map` when the type of the
  elements is abstract, and any function for which more than three methods match. That there is no edge can not be seen from the
  edges. The effects of a method show whether there is such a call in it or in what it calls (`bck_all_resolved`); if so, then it is
  inferred again, to look at each call. The types are those at this very call, whatever the caller got, since the value may come from
  a global variable.
* **Or it is looked up.** If only a few methods match the types at a call that was not resolved, then these are followed, too, and the lookup is
  recorded as an edge of the checked method, so that a later definition invalidates it. Otherwise the call is refused: `unresolved
  call in Base`. So is every builtin function that may call another one, like `modifyfield!`, unless inference knows which. Those that
  call nothing are listed one by one (`BCK_CALLS_NOTHING`).
* **Each method that is reached is one of Julia itself**, or it is refused: `method of others in Base`. A method is Julia's own if
  its module is in Base or Core, and it was defined before the end of Base. That world age is stored when Julia's own system image is
  built (`BCK_OWN_WORLD`). So methods from a system image with packages do not count, nor do those from `@eval Base`. There is no list
  of functions like `==` or `hash` for which a method of others is taken to be harmless.
* **Or it is a function in the arguments**, or a type or another object that is called there, when the entry has a model. These calls are
  checked.
* **Or it is a `convert` that is checked as a call.** `put!(c, x)`, and `push!` and `pushfirst!` with more than one value, begin with
  `convert(T, x)` for each value, even if it has the type `T`. If that is a method of others, then the abstract program has a call of it before the
  operation, so the method needs a signature, like all others (`bck_converts`). Its result must have the type of its argument.

`stdout` and `stderr` are global variables of the type `IO`. That they are streams of Julia itself which have a lock (a terminal, a file, a
pipe) is an assumption of the intended guarantee, like the arguments of the entry point: checked code cannot change them. What `print` and `println`
call is followed for each of these kinds of streams (`bck_streams`). If other code sets `stdout` to an `IOBuffer`, or to a stream
of its own, then the verdict does not hold for a program that prints. No array is released early because of it.

If the code is too large or cannot be found, then the reason is `code of Base that is not known`. The reasons start with these words, so
that they can be counted. Where they only cost a hint, `BCK_REASONS` collects them.

It is taken for granted that nobody replaces methods of Base itself.

The table needs at least: for `Array` of any element type `length`, `size`, `isempty`, `eachindex`, `iterate`,
`getindex`, `setindex!` (value `into` the array), `push!` (likewise), `pop!` and `view` and `reshape` (result in the
region of the array), `append!`, `copyto!` (arguments in one region if elements are tracked), `resize!`, `empty!`,
`copy`, `fill`, `zeros`, literals, `similar` and `Vector{T}(undef, n)` if any bits are a proper element, `collect` of ranges that
are known not to be too long; `sum`, `maximum`, `sort!`
for plain numbers; `Dict` with plain or `String` keys; string functions; `print` for numbers and strings; `Channel`,
`Atomic`, and the task functions.

## From Julia to the abstract program

The checker describes a program with a few abstract operations, and applies the rules to these.

The checker reads the inferred code **before inlining**: the `IRCode` after the pass `CC: COMPACT_1`. There, calls
still have the names that signatures are attached to, variables are in SSA form, and unreachable code that inference
has not removed is still present. So the verdict does not depend on the optimizer.

Usually, some calls are gone by then: a call with constant arguments may have been evaluated, and one that has no effect, as far as inference
knows, is dropped if its result is not used. But there may be an error in such a call. So the checker infers the program itself, with
an interpreter that evaluates nothing (`BorrowInterpreter`; the exceptions are the functions in `BCK_HARMLESS`), and it looks at the code before calls are
dropped (`bck_infer`).

When a method is compiled, this is mostly what inference has found just before. So the compiler hands over that code, with the calls that it is about to drop
(`bck_keep_calls`), and then nothing is inferred again. The hints come from the same analysis, as each statement has the same place in the code that runs.
A call that is dropped still counts as a use there, so a hint may come later than it could, but not earlier.
This is not done if inference has left out a branch or what comes after a call, and an evaluated call may be the reason (`bck_is_whole`). If
there is an error, or a call is dropped and something was refused, then the method is checked once more with what `bck_infer` finds, and that decides.

| Julia | operation |
|:--|:--|
| `%new` of a mutable type; `memorynew` | `alloc` |
| `%new` and `tuple` of an immutable type; `PiNode`, `typeassert`, `ifelse`, `memoryref`; `PhiNode`, `UpsilonNode` | `copy` |
| `getglobal`, `getfield` of a module | the same as the name of the global |
| `getfield`, `memoryrefget` with check | `load` for a tracked or shared result, otherwise `read` |
| `setfield!`, `memoryrefset!` with check | `store` for a tracked or shared value, otherwise `write` |
| atomic access of a field of a synchronized object | `load` or `store` in region 0 if the value is shared, otherwise `read`. For `store`, `copy` operands from other regions into region 0 first |
| call with one matching method | `call`, or nothing if pure |
| call with several matching methods that cover all cases | a branch with one `call` in each |
| constant global or literal, if shared | `global D NAME`, with the same name everywhere |
| `Task(f)` | `spawn`, as if it could start at once. `schedule` and settings of the task are `write`, and only accepted for a task that was not started |
| `fetch(t)`, `wait(t)` | `join`, for `wait` with an unused result |
| `put!(c, x)`, `Locked(x)` | `send` |
| `take!(c)`, iteration over a `Channel` | `recv` |
| `with_lock(f, l)` | its model: `recv`, `call`, `send`, with a handler that does `send` and `throw` |
| `Core.finalizer(f, x)` with a Julia function | `fin`; the function is checked a second time, with a `fin` region |
| `move(x)` | `call` of a function `move ret=x` |
| `drop!(x)`, hints | `release` |
| `gc_preserve_begin a b`, `gc_preserve_end` | one `pres`, `unpres` for each argument |
| `pointer(a)`, `unsafe_convert(Ptr{T}, a)`, `pointer_from_objref(a)`, `checked_pointer(a, n)` | `ptr`, if `a` is one of the values in an open preserve region, seen through `copy`. `N` is the size of the object for `Ref` and mutable structs of plain types, `n` elements for `checked_pointer`, and otherwise 0. If the object is shared by its type, all three variables are in region 0 |
| `unsafe_load(p, i)`, `unsafe_store!(p, x, i)`, literal `i`, plain element type | `pacc` |
| `ccall` of a function in the table | `pres` of its rooted arguments, `call`, `unpres` |
| `try` | `handler`; the exception itself has no operation, see below |
| `===`, `isa`, `typeof`, `isdefined`, branches, plain values | `read` of tracked operands |
| `f.(x, y)` for arrays, ranges and scalars of numbers | `materialize` is a trusted `call` that borrows all operands and returns something new. If `f` is not from Base, then there is also a `call` of the method for the elements, which gets plain values |

A closure is an object that holds what it captures, and its call has the closure as first argument. But if a closure,
tuple, `Generator` or `Filter` has several parts that hold references, then it has no variable of its own. Its parts have
one each, and a callee gets them as separate arguments (lambda lifting). Otherwise a comprehension that reads two arrays
would link them for the whole method. Where it is used as a whole (stored, sent, merged by a `PhiNode`), a `copy` of all
parts makes one value, and links them.

The state for `iterate` of `Dict`, `Set`, their `keys` and `values`, and `eachsplit` is not checked by these methods. It must come from
`iterate` of the same object, by a method of Base, as it does in a `for` loop. This rule, the one for containers under iteration, that for objects with pointers, those for [values that Base
relies on](@ref borrowck-values), and the one for views of vectors that shrink (`bounds`) are applied while the operations are extracted.

**Cannot be checked**, because there is no operation: dynamic dispatch, `invokelatest`, `eval`, generated functions,
`@cfunction`, `llvmcall`, `cglobal`, any `ccall` that is not in the table, `@inbounds` or `boundscheck` off at a call
or access, `@assume_effects` outside of Base, an unchecked division, `@simd ivdep`, weak atomic orders, pointer arithmetic, pointers that come from integers, memory or foreign
code when they are dereferenced or given to a function, `unsafe_wrap`, `unsafe_pointer_to_objref`, `WeakRef`,
`finalizer` with a C function, `setglobal!`, globals that are not constant, `current_task`, task-local storage, and
`Task` used through `@sync`, `@async` or `@threads`. Nor may the caught exception be used, except in `isa`, `typeof`
and `rethrow()`. It may refer to anything, so its region is unknown.

**Finding regions.** Every rule that involves regions says that two of them are equal, so union-find over the
statements gives the finest solution. The groups of the `@own` signature are fixed first. If the body forces two of
them together, that is a `signature` violation at the statement that does it. Then `U` is computed forward. An
inferred function starts with one region for each argument, and merges and strengthens them until its body is
accepted; recursion is a fixpoint.

## [Operations and rules](@id borrowck-operations)

Every variable that can hold a reference belongs to a **region** of its function. A region is a set of objects.
References only lead from an object to objects of the same region, or to *shared* objects, which are region `0`: those that
are deeply immutable or synchronized. So whoever has a region to itself has everything that can be reached from it.

At each point of a function there is a set `U` of variables that are *usable*. Giving a region away, releasing it, or
changing what a pointer relies on removes variables from `U`. Using a variable that is not in `U` is a violation.
Regions do not depend on the program point, and `U` is computed forward.

Each block of a function has a set `in` of variables that are usable at its start, and may have a `handler`, a block that continues after an exception
in it. A function is `checked`, `library` (of Base), `model` or `trusted`, and has a mode for each region of its parameters: `borrow`, `mut`, `move`, or `fin` for the object of a finalizer.
A region that has no parameter is **local**. The region of a plain or shared parameter is `0`. A region is **owned** if it is local or `move`, and **writable** if it is
owned or `mut`. The result is in a region of its own (`ret new`), shared (`ret 0`), in the region of a parameter (`ret R`), or holds no reference (`ret none`).
A raw pointer is a variable with the *token* `K` of the preserve region that protects it, or 0 if the caller does, and the number `N` of valid bytes.
There is no phi: critical edges are split, and a `copy` is at the end of the predecessors, through temporaries where assignments are parallel.

### What the operations mean

An object has fields, a list of finalizers, and the flags *shared*, *released* and *collected*. A shared object may also
hold a queue of values. A task handle holds a result. A task is a stack of frames, and any task may make the next step.
"The objects in `V`" are those that `V` refers to directly. If the region of `D` is `0`, then `D` gets
only the shared ones among the possible values; the static type of `D` guarantees that there are no others.

| operation | meaning |
|:--|:--|
| `alloc D V...` | a new object that refers to anything in `V...`. Shared, if `D` is in region 0 |
| `copy D V...` | the value of one of `V...`, or an immutable value that consists of them |
| `load D V` | anything in `V`, or in fields of the objects in `V`. Reads these objects |
| `store V X` | overwrite any field of an object in `V` with anything in `X`. Writes the object. If `V` is in region 0, it is an atomic store into a synchronized object |
| `read V`, `write V` | read or write plain data in the objects in `V` |
| `global D` | `D` is a certain shared object: a constant global, or a literal |
| `call D F V...` | call, `D` is the result or `_` |
| `spawn D F V...` | start a task that calls `F`; `D` is its handle |
| `join D V` | wait for the task in `V`; `D` is its result. Throws if the task failed |
| `send V X` | put `X` into the queue of the shared object in `V` |
| `recv D V` | wait for a value in the queue of the shared object in `V`, and take it out |
| `pres K V` | begin to preserve the objects in `V` |
| `ptr D K` | a pointer into an object that `K` preserves, or one that it refers to directly. Throws if it has fewer than `N` bytes |
| `pacc P OFF LEN r\|w` | access `LEN` bytes at `OFF` from `P` |
| `unpres K` | end the preserve region |
| `fin V F` | register `F` as finalizer of the object in `V` |
| `release V...` | release any of the objects reachable from `V...` along objects that are not shared, and start their finalizers. This is `drop!`, or a hint |

`read`, `load` and `pacc … r` of shared objects are atomic or concern constant data. Plain writes never reach shared
objects: a `store` in a region other than 0, a `write` or a `release` skips them. A pointer cannot skip anything, so its
region tells: a pointer variable is in region 0 if and only if the static type of the object that it points into is shared.
Then its token and the preserved variable are in region 0 too.

`ptr D K` does not point into an object that only a field of a *shared* object refers to, as that field may be
overwritten. That object has to be preserved itself.

**Collector.** Reachability starts from: variables that are live, i.e. that may be read before they are assigned, in every
frame of every task; the objects of open preserve regions; the arguments of the entry point; and handles of running
tasks. It follows fields, queues and results. Pointers do not count. Between any two steps, the collector may start the
finalizers of an object that is not reachable, and may mark an object as *collected* if it is not reachable, not even from an
object that still has finalizers.

**Finalizers** of one object are removed from it and then run one after the other in a new task, with the object as
argument. That covers those run by the collector and those run by `release`, which are possible schedules of it.
Finalizers have to be **quiet**: neither such a function nor anything that it calls has a `recv`, `send`, `spawn`, `join`, or
a `store` in region 0. Otherwise a finalizer could take an object out of a queue while the finalizer of this object runs,
since the collector may find both to be garbage. This is computed from the calls.

**Exceptions.** Any operation may throw instead of having its effect; a `call` may also throw after any part of it. Frames
are popped up to the first one that is in a block with a `handler`, which continues there with no preserve region open.
If there is none, then the task has failed. An exception carries nothing, as no operation can read it.

**Trusted functions** behave like some execution of the most general body for their signature: a loop of any `load`, `copy`,
`alloc`, `read` in the regions of the parameters, in region 0 and in a local one, `global` for any global, `store` and `write` in
the writable ones, `release` of the owned ones,
`pacc` in the declared `N` bytes, ending with a `ret` that fits, or `throw`. Pointers are not used after a `store` or
`release` in their region. It is quiet: a function that blocks, sends something to another task, or stores a reference
in a synchronized object cannot be trusted. The operations exist for that.

**Errors.** Execution goes wrong if

* an operation accesses an object that is collected, or one that is released, unless it is a finalizer's own argument;
* two tasks are about to access the same object that is not shared, and at least one of them to write it;
* `pacc` leaves the valid bytes;
* `pacc … w` writes a shared object.

`release` of an object that is released already counts as an access, so it does not happen either, although the runtime would
ignore it.

### The rules

`ρ(V)` is the region of `V`. All operands must be in `U`. Tokens are only operands of `ptr` and `unpres`, and pointers only of
`copy`, `pacc` and `call`. *Kill r* removes every variable in region `r` from `U`, *kill pointers of r* only the pointers in
it. The result `D` is added to `U` at the end. *Fits(V, D)* means `ρ(V) = ρ(D)` or `ρ(V) = 0`.
Tokens and pointers are never in a `fin` region.

| operation | condition | effect on `U` |
|:--|:--|:--|
| `alloc D V...` | Fits(V, D); `ρ(D)` is not `fin` | |
| `copy D V...` | Fits(V, D) or `ρ(D) = 0`. For pointers: at least one `V`, same region, same `K`, and `N` of `D` not larger | |
| `load D V` | Fits(V, D) or `ρ(D) = 0`. If `ρ(V)` is `fin`, only `ρ(D) = 0` | |
| `store V X` | `ρ(V)` writable, Fits(X, V); or `ρ(V) = ρ(X) = 0` | kill pointers of `ρ(V)`, unless it is `0` |
| `read V` | | |
| `write V` | `ρ(V)` writable or `fin` | |
| `global D` | `ρ(D) = 0` | |
| `call D F V...` | see below | see below |
| `spawn D F V...` | like `call`; all regions of parameters of `F` are `move`, or `0`; no parameter is a pointer; `ρ(D)` is not `0` or `fin` | like `call` |
| `join D V` | `ρ(V)` is not `0` or `fin`, and `ρ(D)` is `ρ(V)` or `0` | |
| `send V X` | `ρ(V) = 0`; `ρ(X)` is owned or `0` | kill `ρ(X)`, unless it is `0` |
| `recv D V` | `ρ(V) = 0`; `ρ(D)` is not `fin` | |
| `pres K V` | `ρ(K) = ρ(V)`, not `fin` | remove the pointers of `K` |
| `ptr D K` | `D` has the token `K`, `ρ(D) = ρ(K)` | |
| `pacc P OFF LEN m` | `OFF + LEN ≤ N`; for `w`, `ρ(P)` is writable | |
| `unpres K` | `K` need not be in `U` | remove `K` and its pointers |
| `fin V F` | `ρ(V)` writable; `F` is quiet and has one parameter, in a `fin` region, and `ret none` | |
| `release V...` | each `ρ(V)` is owned | kill each `ρ(V)` |
| `goto B...` | `in` of each `B` is a subset of `U` | |
| `ret V` | `ret new`: `ρ(V)` owned. `ret R`: `ρ(V) = R`. In all three cases, `ρ(V) = 0` is possible. `ret none`: no `V`. `ρ(V)` is not `fin` | |

**Calls.** Let `g` be the region of a parameter in `F`, and `r` that of the argument in the caller.

0. There is one argument for each parameter. `_` goes with any parameter except a pointer, and only `_` with a parameter `_`.
1. `g = 0` requires `r = 0`. If `r = 0`, then nothing else is required, except that a pointer in region 0 goes only to a
   parameter in region 0 or in a `borrow` region.
2. Otherwise all parameters in `g` get arguments from one region, called `σ(g)`. If `F` returns in `g`, then `ρ(D) = σ(g)` or
   `ρ(D) = 0`. If all arguments for `g` were shared, then `ρ(D)` is any region but `fin`.
3. `σ(g)` is owned if `g` is `move`, writable if `g` is `mut`, and never `fin`. A function with a `fin` region is not called.
4. If `σ(g) = σ(g')` for `g ≠ g'`, then both are `borrow`.
5. A pointer parameter gets a pointer that has at least as many valid bytes; any other parameter gets no pointer.
6. Effect: kill `σ(g)` for each `move`, and pointers of `σ(g)` for each `mut`. With `ret new` or `ret 0`, `ρ(D)` is any region but `fin`. With `ret none`,
   `D` is `_`.

**Handlers.** In a block with `handler H`, each operation and `throw` needs `in(H) ⊆ U ∖ killed`, with `U` before it and what
it removes. `in(H)` contains no token, and no pointer with `K ≠ 0`.

**Functions.** `in` of the first block is the set of parameters. A `trusted` function has no `fin` region. Parameters of the entry point are not pointers.

## Hints to the collector

Where a region dies, the compiler inserts a call that says so. The collector stays in charge of all memory, and may
ignore it.

* **Array buffers.** `jl_gc_release_memory(m)` lets the collector free the block of a large `Memory` at once. See
  below.
* **Objects with a finalizer.** `jl_gc_finalize_recent(x)` runs the finalizers and removes them, if they were registered
  recently. If the registration is visible as well, both are replaced by a call of the finalizer.

Nothing is inserted for other objects. The public `finalize(array)` keeps its meaning.

### Where hints are allowed

The hint is a `release` in the abstract program, placed where no variable of the region is used afterwards. So the
ordinary rules decide whether it is valid. Two further conditions concern code that is *not* checked, since checked
methods can be called from there:

* **The region was created here.** Its objects come only from `alloc`, or from the results of callees that, in the
  same sense, created what they return (*new* results). It contains no parameter, not even a `:move` one: an
  unannotated caller may still use what it passed. For the same reason it contains nothing from `recv` or `join`.
  `drop!` of such a region is checked, but does nothing at run time.
* **Nothing unknown has seen it.** No statement that cannot be checked has a variable of the region as operand.

Then a hint is meant to be valid in any checked method, whether or not the whole program is accepted. It is inserted only on paths
that return, at the last use, at the start of a block, or at the end of a predecessor if the object is dead already on
another way into the block. On exceptional paths it is left to the collector, and so is everything that a caught exception may refer to. See
"Caught exceptions" below.

### Caught exceptions

While a handler runs, `current_exceptions()` finds the exception, and with it everything that it refers to. Not only the code of the
handler can ask for it: each function that it calls can, and at each allocation a collection may run a finalizer of
anybody, on the same task. If one of them stores the exception somewhere, then the objects are reachable for good. So nothing that a caught exception
may refer to is released or finalized, from the start of the handler on. **What the handler does is not looked at.** Earlier versions did,
and it was wrong each time: a store that allocates a box, or a variable that is assigned in an inner `try` block, is enough for a collection.

* **What it may refer to.** All regions that are used in the `try` block, and in the handlers in it that can throw on.
* **Paths.** If the method always throws after the handler, as with `finally`, then only the handlers around it matter, here or in a caller.
* **Callees.** `BckCaught` is a part of the summary of each method. It says which groups of parameters may be saved that way, and whether the result
  may be. In callers, these arguments count as reachable from outside. The other direction needs no summary: a callee only frees what it made itself,
  and the exceptions of its callers cannot refer to that.
* **Trusted functions** of users have no summary. Their lowered code is searched, and that of all functions that they call (`bck_catches`).
  They count as functions that keep all their arguments and their result if there is any handler, a call that is not
  resolved, code that is not available, or a C function that is not in `BCK_FOREIGN_NO_HANDLER`. This is a short list of functions like `memcpy`,
  which only counts for a call without a library name. The types of the arguments are not considered, since a scoped value, a global or a pointer can
  lead the object to the handler. A trusted function that does not call much keeps its hints.
* **Functions of Base** are searched the same way, but only a handler after which the function can return matters, and not in a function
  none of whose arguments and results can hold an object of a type that the caller gave. Many functions print into a buffer for the message of an error, for
  example, and `print` has a handler. A `Ptr` and an abstract type can hold anything. This only holds if no other way leads to the
  object. So if one of the functions with such an argument uses the current task, a scoped value, or a global that may refer to such an
  object (`bck_uses_context`), then all functions are searched without regard to types.
  A call that is not resolved does not matter if the function always throws an error after it, as when it makes the message, and if there is no handler at all in
  the search. Then this error leaves the function that was called, and counts as any other error of that call.
* If the search leads to more than 2000 methods, the function counts as one with a handler.

### Objects that die before their region

A region is alive as long as any of its variables is. In `x = f(x)` in a loop, all values of `x` are in one region, since
the phi node links them, although each old value dies at the assignment. So hints for buffers are placed for single
objects. They use the same operations and signatures, with a second analysis, `BckReach` in `borrowck_hints.jl`: at
each position, which pairs of variables may *reach a common tracked object*? One more variable, `EXT`, stands for everything
that other code can reach.

* At the start, all parameters are related to each other and to `EXT`.
* A variable that gets a value forgets what it was related to. It is then related to whatever its operands are related
  to: for `copy`, `load` and `ptr` these are the operands, for a call the arguments in the region of the result. It is
  related to nothing if a call returns something *new*, and to `EXT` after `recv` or `join`, and for the result of a callee
  that did not create it.
* `store` relates all that reaches the object to all that reaches the value. A call does the same with the arguments
  of each `:mut` region. For functions of the table in `base/borrowck.jl` it does so only if one of them has a type that can hold a new
  reference. Trusted functions of others can also give an array the buffer of another one, so their arguments are always related. `send`, `spawn` and `:move`
  relate them to `EXT`, and something unknown relates all of its operands to `EXT`.
* Where paths meet, the pairs are united. A handler gets the pairs from before and after each operation that can go to it.

This is meant to over-approximate sharing: each rule should add all pairs that the operation can create, given a correct relation before it.
That is an argument about each rule, and not a proof. It rests on the signatures of the callees, which say which regions they can link, on the list of functions of
the table that give no array the buffer of another one, and on every method that a call can get to being known (`bck_all_found`). The only pairs that are removed are those of a variable that is
overwritten. An array `v` is released at a point where no live variable is related to it, nor `EXT`. Then no
execution can reach its buffer from there on: it would need a variable, or outside code, that reaches it.

What is released there:

* The buffer of `v`, if every value that `v` can have was allocated here or is new from a callee. Values loaded from a
  container do not count, because the container may have other references that this relation does not separate. If
  several variables can be the same array, then one of them gets the hint: the one that was needed last.
* **Fields.** The buffers of arrays in the fields of `v` at that time, if `v` is new and of a user type or a tuple, `Dict`,
  `Set` or `BitArray`, up to three levels deep. All objects in these fields are reached from `v`, so they are dead by the
  same argument. Two fields may hold the same array. The second release finds an `m` that owns nothing. Fields of other
  types of Base are left alone, as are objects with pointers, and atomic fields.
* **Growth.** After a call that may grow the vector `v`, the `Memory` that `v` had before the call, if `v` has another one
  now. `m === v.ref.mem` is tested at run time, so nothing is needed about when a vector grows. The question is whether
  another *array* shares the `Memory`; other references to `v` do not matter, since they see its new buffer. The region of `v`
  is searched for what can make one: `reshape`, `vec`, any other function that is not on a list, any trusted function of others that may change
  one of the arrays, a `load` of a `MemoryRef`, or a container or callee from which an unknown array comes. If there is any, there is no hint. It
  must be in a region that was created here, so a method that grows its argument cannot free the old buffer, but its caller
  can, after the call.

If the region dies as well, then the hint is also a `release` in the abstract program, and the rules apply to it. All others are not in it,
as it has no operation for replacing the buffer of an array. They are justified only by the argument above and by the check of the optimized code.

If the `release` operations break a rule, as when a loop has released one value of the region already, then
those for buffers are left out.

These buffers get no hint, although they may be dead:

* what belongs to a parameter, even a `:move` one;
* arrays that were taken out of a container (`pop!`, an entry of a cache that is replaced), and elements of a container that
  dies. Nothing says that a container is the only one that refers to its elements. [`Owned`](@ref) is for that;
* buffers of references (step 2 below), and those allocated by another thread, such as results of tasks (step 4);
* what is allocated and dropped inside of functions of Base: scratch space of `sort`, growth in `collect` of an iterator without
  length;
* one of several new values from the same callee, if another one is still in use. They may be the same array;
* the last value of a variable that a loop replaces, if it is not used after the loop and the loop may also run zero times.

### Array buffers

A `Memory` with more than about 2 kB of data has it in a separate block. `m` has one entry in the list `mallocarrays`
of the thread that allocated it, with flags in the low bits that say how to free the block (`GC_MALLOCD_ALIGNED`,
`GC_MALLOCD_OFFSET`). At each collection `sweep_malloced_memory_ptls` frees the blocks of the unmarked entries, and
removes them by moving the last entry into the gap.

```c
// Returns 1 if the block was freed, 0 if the hint was ignored. Not a safepoint.
JL_DLLEXPORT int jl_gc_release_memory(jl_genericmemory_t *m) JL_NOTSAFEPOINT;
```

1. Return 0 if `jl_genericmemory_how(m) != JL_GENERICMEMORY_GCMANAGED`. That covers small buffers, the shared empty
   `Memory`, buffers of strings, borrowed foreign memory, and an `m` that was released before.
2. Return 0 if the element type holds references (`arrayelem_isboxed` or `first_ptr >= 0`).
3. Return 0 if the current task has a published `reset_ctx`. A cancellation could otherwise leave the function by
   `longjmp`, in the middle of `free`.
4. If `m` is the last entry in `mallocarrays` of the current thread, remove it. Otherwise leave the entry where it is; it may
   also be in the list of another thread. The next sweep skips and removes entries whose `m->ptr` is null.
5. Without an entry, the flags are not known. They follow from the size, except for `unsafe_wrap` with `own=true`. So return 0
   if the block is not one that Julia's own `malloc` gave out (`mi_is_in_heap_region`), or if this cannot be found out.
6. Free the block, and preserve `errno`. The number of blocks and bytes is counted in the thread (`ptls->gc_early`). It
   reaches the global counters after each `GC_RELEASE_BATCH` bytes and at each collection. Allocation and release use
   the same counters, so buffers that are released at once do not bring the next collection closer.
7. Set `m->ptr` and the owner field to `NULL`. Leave `m->length` alone.

Sweeps happen while all threads are stopped, and only the owning thread changes its list between collections. So the
function must be called from a thread in the GC-unsafe state, as compiled code is, and needs no lock. With MMTk it
returns 0.

After step 7, `m` is a `Memory` that owns nothing (`JL_GENERICMEMORY_MALLOCD`), and an ordinary dead object. It may
still be marked, through a stale root. Marking and sweeping do not look at its data, because the elements hold no
references. In a debugger it has its length and a null pointer; an access that should not happen faults, if the index
is not huge. An `Array` that used `m` still contains the old address.

**Why the length stays, and why there is step 2.** Codegen loads `m.length` where the value is used, which can be
after the call even if `getfield` comes before it. If the function cleared the length, then such code would compute
with 0. If it does not, then the collector would scan `length` elements of a buffer of references that is gone. Other
loads are ordered by the call itself: it is an opaque foreign call, elements are copied out of the buffer where they
are read, and neither the data, `m.ptr` nor `m.length` are marked `invariant.load`. No LLVM intrinsic is needed. Data
read with `const_memoryrefget` is the exception, and gets no hint.

Nothing that the compiler inserts may be a call of a generic function, nor may it call one: a program can define a method for its own type of element, for example of `elsize`, and
the hint would run it. So `_release_hint`, `_release_large_hint`, `_growth_hint` and `_finalize_hint` only call builtin and C functions. What they need to know about a type, the
size of an element, is a constant that the compiler gives to them. (A finalizer that a hint starts is code of the program, and was checked.)

The inserted Julia code compares the size with 2000, and calls `jl_gc_release_memory` for more, so that it folds away
for small constant sizes, and does not keep LLVM from removing the allocation.

A hint costs something where it frees nothing. For arrays of unknown size there is a test of the size, which can also keep
LLVM from removing the header of a small array. In a short loop with `push!` the test for growth took about 0.5 ns for each
element. It compares the buffers first, so that LLVM can fold it on the path without growth.

**Arrays of 500 to 2000 bytes.** The data of these is in the same cell of a pool as the header of the `Memory`.
`jl_gc_free_inline_memory(m)` puts the cell on the free list of the current thread, unless `m` survived a collection. The next
allocation of that size gets it. So this hint is stricter, and it is checked on its own (`cells` in `bck_validate_hints`):

* after it nothing may read the header, not even the length, or compare the address. Numbers computed from the header before count as
  well, because LLVM may load them later;
* no path has two of them for one object, or one after a `release`. The second one would free another object, if the cell is in use again. If it is not, the
  runtime notices it, because the first one clears the pointer to the data;
* it is not used for fields and growth.

A stale root, or a dead object, may still refer to the cell. When a collection starts, `gc_retire_freed_cells` makes
an object without references of each cell on a free list, so marking finds something valid there, and either way the cell stays or is
swept as usual. A cell that was used again is an ordinary object, which may live longer because of the stale root. It may also be a
buffer of the runtime by then, like the exception stack of a task. Such a buffer has no type and is normally marked by its owner,
which does nothing if it is marked already, so marking it through a stale root has to keep its page as well. The rules
are about regions, and know no objects that share an address with an older one, so they do not cover this.

Below 500 bytes a free costs about as much as it saves.

For debugging, `JULIA_GC_POISON_RELEASED=1` fills the block or cell with `0xdb` and leaks it instead of freeing it, and reports a
second release of the same cell. (The second release of a block does nothing: two arrays that share it may both have a hint.)

### When early frees pay off

These are medians for the programs in `test/borrowck/perf`, precompiled as packages, relative to an unmodified Julia with default
settings, on one virtual machine with 4 cores. Differences below about 7 % are noise there. "By hand" is the same program without
annotations, but with calls that release buffers above 2 kB. "In place" allocates nothing in the loop.

| what the program does | with hints | by hand | in place |
|:--|:--|:--|:--|
| temporary arrays above 2 kB, while a large live heap has to be marked (`bigheap`) | 0.25 | 0.27 | 0.24 |
| objects with finalizers that own memory outside of Julia (`handles`) | 0.43 | 0.44 | 0.43 |
| temporary arrays in 4 threads (`threads`), 40 kB / 800 B | 0.44 / 0.34 | 0.50 / 0.98 | 0.38 / 0.26 |
| temporary arrays above 2 kB in 1 thread (`cg`, `ode`, `matrices`, `batches`) | 0.67 to 0.74 | 0.68 to 0.76 | 0.57 to 0.79 |
| temporary arrays of 800 bytes in 1 thread (`ode:short`) | 0.64 to 0.79 | 0.98 | 0.66 |
| growing vectors (`growth`) | 0.88 | 0.95 | 0.96 |
| cache that replaces its entries (`lru`) | no gain | 0.78 | 0.54 |
| small objects, small arrays, containers, buffers of references | no gain | no gain | 0.05 to 0.67 |

`bigheap` stores into its large live index all the time, so that each collection has to scan it again. Without these stores it is 0.66.

Little of the time saved is that of the collector, which takes 3 % of the time in some of the programs that get 25 % faster. The likely
reason is that the next array gets the same block, which is still in the cache. This was not measured with hardware counters, and the
gain may differ on machines with other caches.

**In Base.** `sort!` for a `Vector` of plain numbers or `Char`, with the default algorithm and order, is annotated: `Base.Sort.sort_vector!` releases the scratch
space, which is often as large as the vector. Nobody has to use annotations for that. If somebody else has added methods that `sort!` then calls, nothing is released, and a
method of Base never throws a `BorrowCheckError`. Measured in one process that alternates between this and the method without annotation, with 1 and with 4 threads:

| elements | `sort!` | `sort` |
|:--|:--|:--|
| 10 | 1.0 to 1.1 | 1.0 to 1.1 |
| 100 | 0.83 to 1.0 | 0.82 to 1.0 |
| 1000 to 1000000 | 0.6 to 0.9 | 0.85 to 1.0 |
| `UInt8`, which needs no scratch space | 1.0 | 1.0 |

`sort` gains less, as its result is a new array that is not released. A few cases with 1000000 elements were up to 1.16. Releases that were put into other functions by hand for a
trial, such as `unique`, `union`, `sortperm` and a growing `Dict` or `Set`, gave nothing. The compiler itself gains nothing even if the collector is off, so it is not annotated.

**Compared to collecting more often.** With one thread, a small `--heap-target-increment` (such as 12M) also keeps memory in the cache.
Relative to the best of the increments that were tried, the hints give 0.6 to 0.85 for `ode` and `cg`, and about 0.95 for `matrices`
and `batches`, so nearly all of the gain of the latter is available without annotations. With 4 threads, small increments are 1.2 to 3.5
times slower than the default, and hints have no substitute.

**What they cost.** The checker is in the system image as native code, whatever `JULIA_PRECOMPILE` is. `set_typeinf_world!` compiles its
entry points, and the methods in `base/borrowck_precompile.jl` are checked while the image is built, which compiles what is reached
by dynamic dispatch. It runs in the world of the rest of the compiler, so definitions in packages do not invalidate it. The first annotated
method in a process therefore costs no more than the others: a few milliseconds at most for a small method.

The first call of a workload in `test/borrowck/perf` takes 1.28 times as long with annotations as without (geometric mean), or 1.63 times if
the object cache (`JULIA_OBJCACHE`) has its native code from an earlier session, as the checker runs again then. In a package, the methods are
checked while it is precompiled, and not again when it is loaded. The time grows with
the size of the program: 160 annotated methods that call each other took 0.4 s, and 0.08 s without annotations. For that, what was found
out about one method is kept for the next one (`BckShared`): the signatures of accepted callees, the results of inference, and why calls
in Base were refused or may catch an exception. It is good for one world only, so any new definition starts from nothing. (What was
read from the source of a method stays, as that never changes.) Each result has a record of the method
table lookups that it rests on, and whoever uses it takes over its edges, so a later method invalidates the same code as if everything had
been found out again. Both checkers of `check_program` take about 5 ms for each method.

A good part of the time goes to functions of Base, which are inferred once more to find the calls that are not resolved. For the compiler, constants are only
propagated into calls that the native interpreter would do this for, because the callee could be inlined. What comes out of this is the
same for each program, so it is stored in the system image for the signatures in `base/borrowck_answers.jl` and all that they lead to
(`BCK_ANSWERS`, see `bck_keep_answers!`). Only good answers are stored: that nothing a function gets to can be a method of others, and that no
handler in there keeps an exception. Each one is a `CodeInstance` of a method that is never called, with edges to all that it relies on. So the
runtime ends its range of worlds when a method is defined, or a constant replaced, that could make it wrong, and then the checker looks again.
Functions that are not in the list only take longer. The answers add 10 MB to the system image, and nothing to the time that Julia needs to
start. `Compiler.BCK_USE_ANSWERS[] = false` turns this off, to compare.

Functions of LinearAlgebra, such as `*` and `mul!` for matrices, have no signatures, so code that uses them gets no hints for these arrays.

### Finalizers

* **Which.** Julia functions, registered in the method or in a callee. A callee whose result has finalizers says so in
  its summary, with the fields that lead to the object, so that the hint can name the object itself. If the path is not known,
  there is no hint.
* **Constant time.** `finalize` searches the finalizer lists of all threads: it took 0.07 µs with no other finalizers
  registered, and 0.85 ms with a million. `jl_gc_finalize_recent` looks only at the last 64 entries of the current thread's
  list. What was registered longer ago, or by another thread, is left to the collector.
* **Conditions.** The program did not ask for the finalizer at this point, so it runs like one that is due after a collection: not
  while a lock is held, finalizers are disabled or another one runs, and it does not change the state of the random number generator.
  Otherwise it is left to the collector.
* **Nothing else is freed.** The finalizer may run long after the hint, and in the newest world, where the function may have
  another method than the one that was checked. A trusted finalizer may read arrays from the start. So the list of finalizers counts as
  a reference from outside: an object with a finalizer, and what it may refer to, get no hint to free a buffer. The same holds for the
  arguments and results of a function that registers such a finalizer. This does not apply if the type of the object has no field
  that can lead to an array, like a handle with a number or a pointer. A trusted function must not register a finalizer that uses
  its arguments.
* **Effects.** The finalizer never contains `recv`, `send`, `join` or `spawn`, so it does not wait for a
  lock that its caller holds. The effect `notaskstate` is not required.
* **Exceptions.** The runtime catches and prints them. The direct call is used only if the finalizer is `nothrow`.
* **Replacing the registration** needs, after inlining: exactly one registration of the object in this method, which
  dominates the hint; nothing that can throw between them; no cycle through either that avoids the allocation. If
  anything is missing, the runtime is called.
* **Order.** Finalizers of one object run in the order that `finalize` uses. If several objects
  die at once, the hints are ordered so that the object that was created last goes first, and buffers come after all
  finalizers. Memory safety does not depend on this, since nothing that a finalizer may reach is freed.
* **Once.** The runtime removes a finalizer before it runs it. A second hint for the same object finds nothing.
* **No resurrection.** The object is in a `fin` region of the finalizer, and cannot be stored, sent or returned from
  there.

`try_resolve_finalizer!` must not handle objects in checked methods in its present form. It does not require that the
registration dominates the place where it puts the finalizer, nor does it look at loops. So it can run a finalizer
that was never registered, or run it in each iteration while the object is still in use. In checked methods it applies
the conditions for replacing the registration above. Its behaviour for unannotated code is unchanged.

## Checking the optimized code

The rules decide about the program before inlining, including `drop!` and all hints. What the passes do with the hints is checked again,
for each compiled method that has some. This decides only whether they stay:

1. Hints are inserted into the `IRCode` at `CC: COMPACT_1`, as calls that no pass may move, merge or see through. Each has a number.
2. After all Julia-level passes, the compiler checks each hint in the optimized code by itself, and **removes those that it cannot
   justify**. What is not understood there (raw pointers, `memmove`, unchecked accesses of inlined library code) links all its operands
   and the result. A value of plain type also counts as a variable if it was computed from an address: from `Ptr`,
   `MemoryRef`, `bitcast` or `pointer_from_objref`, except for the data that is loaded through it. So an object is only dead
   when the last address into it is.
3. The program is still accepted without a hint. Hints may be missing or duplicated.

### The validator

`bck_validate_hints` does not look at how a hint got there. It computes the relation of `BckReach` again, on the
optimized code, where values computed from an address are variables too. A hint for `m` is wrong if `m` is related to `EXT`,
and otherwise everything that is related to `m` is *cleared*. What is computed from a cleared value is cleared as well. The
hint is removed if a cleared value is used on some path after it. What makes this precise enough:

* **Positions.** A variable forgets its value where it gets another one, and phi nodes are evaluated for each edge. So
  in a loop, the object of one iteration is not that of the next. A `PhiCNode` has two variables:
  the slot that its upsilon nodes write to, and its value, which is what the slot has when the handler is entered. If the handler is also
  a loop, one upsilon node may read the value after another has written to the slot.
* **Throwing calls** do not return, so they link nothing in the code after them. They still count as a use.
* **Exceptions.** From a statement in a `try` block, the handler gets the relation and the cleared values from before and
  after it. The exception may refer to all operands of the statement, and stays on the exception stack until the handler ends,
  where `rethrow` and `current_exceptions` find it. If the method can return after the handler, then all these operands are related to `EXT` where
  the handler starts. Every statement may throw unless its kind never does or it is known to be `nothrow`. For
  example, `if x` throws an error that refers to `x`, unless `x` is known to be a `Bool`.
* **Globals and literals** can be reached by everyone, and so can the scope of a `try` block (`Core.current_scope`). They count as `EXT`.
* **Callees** that were checked, or that are in the table, have their signatures. What the first analysis found out about them is used here and not computed again, so
  a wrong summary makes both wrong. For others, all operands and the result are
  linked, and with `EXT` too if they are not functions of Base, can call a method of others (`bck_not_closed`) or have a handler. There are
  three exceptions that are facts about Base:
  - Functions of Base do not make two arrays of plain data share a buffer if both exist already. Only `_take!` does
    it, for a private buffer of a stream.
  - The functions in `BCK_FRESH`, such as `collect` and `vcat`, return an array that nobody else has, if its elements are plain.
    This includes that `similar` returns a new array.
  - Those in `BCK_FIRST`, such as `copyto!`, return their first array.

  Both lists are for the functions that these names have in Base, not for others with the same name.
* **Headers.** After the buffer is gone, objects that refer to it are still there. Loading fields, the length of a `Memory`,
  comparison with `===` and arithmetic with the address are allowed, and what they return is followed. A load or store of
  an element, a call, or storing it somewhere is not.
* **Growth hints** have the array as an additional root, and clear only values that can hold the old `Memory` itself:
  a `Memory`, `MemoryRef` or address that was loaded before. That no other array has it was decided before inlining, and is
  not repeated here.

* **Everything else** is refused: builtins and C functions that are not on a list may link their operands with each other and with `EXT`,
  and in a method with a kind of statement that is not listed (`bck_is_known_statement`), no hint is accepted.

If a method is too large for this, then it loses its hints.

### Reasons for refusals

With `Base.Compiler.BCK_REASONS[] = Any[]`, the reason for each refusal is added to this vector, as `signature => reason`. The reasons start
with fixed phrases, the constants `BCK_WHY_...`, so that they can be counted. They show where it would pay off to extend the checker.

That the optimizer preserves the meaning of the program is assumed, not proven. The second check catches errors in how
passes treat the hints. It cannot catch errors in codegen or LLVM.

## Escape analysis

`EscapeAnalysis` works on optimized code, and looks at one method with the cached summaries of its callees. What this
can and cannot do for the borrow checker:

* **Buffers: nothing.** It treats `memorynew` and all `memoryref` operations as an escape to everywhere, so every
  `Memory` has the worst result.
* **Death points: nothing.** The hints are placed before inlining, where it cannot run, and need ownership across
  calls.
* **Finalizers: yes.** `sroa_mutables!` already asks it whether an object with a finalizer stays in the method. It
  usually fails when the object is passed to a method that is not inlined, for lack of a summary: of 55436 methods
  compiled into Base, 385 have one. The analysis itself is cheap, about 7 % of the time of the Julia-level passes.

So the borrow checker gives it summaries, and it decides whether a registration can be replaced:

* A signature becomes an `ArgEscapeCache`. An argument in a region that is neither returned nor `:move` does not
  escape. One in the region of the result has `ReturnEscape`. All in one region with others are aliases. `:move` and
  `into` are `AllEscape`. Without the effect `nothrow`, `ThrownEscape` is added.
* These summaries are used only when the caller is checked, through a wrapper around `get_escape_cache`. Otherwise
  they would change unannotated code.
* If it finds that the object does not escape, and the conditions above hold, then the registration is replaced.
  Otherwise the hint stays a call of the runtime. Both are correct, so a wrong answer does not affect safety.

Escape analysis never turns a violation into an accepted program. In debug mode, each region that
dies in a method is compared with its result, and a case in which it claims *less* escape than the checker derives is
reported.

## What is taken for granted

**Nothing about the checker is proven formally**, neither that its rules are enough nor that the code applies them correctly. Each review
so far has found errors. So that no violations are found does not prove that a Julia program is memory safe.

The intended guarantee assumes that

* the rules are right, and the checker applies them as they are described here;
* the operations describe the Julia code faithfully, including the kinds of types;
* inference with its effects, the optimizer, codegen, LLVM, the collector and the C runtime are correct;
* trusted functions keep their signatures, and do the same as their models. That their code gives no type that is not constant to a method that depends on it (see
  [Values that are types](@ref borrowck-types)) is looked at for those of the program, but not for those of Base;
* hints for buffers that are not in the abstract program are right, by the arguments above;
* the caller of the entry point keeps its signature;
* `stdout` and `stderr` are streams of Julia itself that have a lock;
* no C function calls back into Julia code that was not checked, for example a timer that other code gave to libuv, which runs when a task waits;
* nobody changes methods, their code, types or bindings in place, for example with `setfield!` on an object of `Core`. New methods and
  new values of constants are noticed, as they belong to a new world;
* the operating system and the hardware behave.

Each report of a program without violations repeats this in short, with the trusted functions it used.

## [Known gaps](@id borrowck-known-gaps)

This list is not complete. There may be more programs that are accepted and unsafe.

These were not confirmed with a program, but are not excluded either:

* **The scheduler.** A task that waits may switch to the task of the scheduler (`wait_forever`). If that one fails, it prints its own error
  to `stderr`. This is the only method whose calls are not looked at. It gets nothing of the program.
* **C functions that Base calls.** For functions of Base, the search for handlers does not refuse a C function that is not known. One that calls Julia code in
  a handler would not be found.
* **The compiler and `check_program` can still differ.** Both checkers infer the program, and where a recursion is cut off, or how a constant is used in code that is
  inlined, depends on the order. Then a method could throw a `BorrowCheckError` although `check_program` found nothing. That is an error, not
  an unsafe access.

## Limits and extensions

Regions are coarse. These programs are safe but not accepted, or not without a change:

* `f!(s.a, s.b)` for two fields of one object, where `f!` keeps its arguments apart. Give `f!` the mode `into`, or
  pass `s`.
* A mutable helper object that holds a `:borrow` argument. The argument has to be `:mut`.
* One variable for values of two regions, one of which is given away later.
* Parallel loops that share an array.

In this order, these may be added later. Each needs a rule and an entry here, and none is needed for the
intended guarantee: parallel calls that borrow (`par`); accesses that a dominating comparison shows to be in bounds;
containers that own their elements; hints for buffers of references.

## Examples

`test/borrowck/*.jl` are programs with a header:

| line | meaning |
|:--|:--|
| `# entry: main()` | the entry point |
| `# verdict: no_violations` or `rejected` | expected result of the first checker; `rejected` is with at least the violation given by the next two lines |
| `# rule: NAME`, `# at: TEXT` | the rule, and a part of the line that is reported |
| `# hint: FUNCTION VARIABLE` | there is a hint for the region of this variable in this function. The region of `# no-hint:` has none |
| `# why:` | the reason |

`test/borrowck/programs/*.jl` are larger programs in which the first checker finds no violations, each with mutants that must be rejected. `demo.jl` there runs
the mutants without checks to show what goes wrong, and `bench.jl` measures the hints. See `common.jl` for the format.

# Borrow checker

The borrow checker is a static analysis on top of the garbage collector. In checked code it also hints to the
collector where an object is dead, so that it can be cleared before the next collection. It does not change how
unannotated code is compiled or run. Its purpose is this guarantee:

> A fully borrow-annotated program with no borrow violations can be proven memory safe at compile time.

This document defines each word of that sentence. It is the contract between the compiler pass
(`Compiler/src/ssair/borrowck.jl`), the library (`base/borrowck.jl`) and the proof (`proof/borrowck`). The operations,
the rules in their exact form and the file format are in `Compiler/src/ssair/borrowck_format.md`. If the parts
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
memory are not memory-safety errors.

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
  (`aliased_arguments`). A `for` loop checks each time, and may change its array.
* **Objects with pointers.** Only trusted functions create or change a struct that has a field of a type `Ptr` and is not
  plain, since the trusted functions that use the pointer rely on it.

A second reference to a value in the same task is not a violation as such: one may iterate over an array and write to
it. The exclusive borrows of `borrow_mut` are also checked, as a lint: they matter for the meaning of a program but
not for memory safety, and are not part of the certificate.

### Violations

`check_program` reports a rule and a line for each.

| rule | violated by |
|:--|:--|
| `use_after_move` | use of a value whose region was given away or dropped |
| `aliased_arguments` | arguments in one region where the signature keeps them apart |
| `dangling_pointer` | use of a pointer that is no longer valid, or has no known origin |
| `not_owned` | giving away or dropping something borrowed |
| `read_only` | changing something in a `:borrow` region |
| `signature` | a body that does not do what its `@own` says; an `@own` that names no argument |
| `shared_state` | use of a global or literal that is not shared, or not constant |
| `finalizer` | a finalizer that loads a tracked value, uses its object otherwise, or communicates |
| `bounds` | an access that is neither checked nor within a statically known size |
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
* Modes of arguments with plain or shared types have no effect, as this can depend on type parameters.
* `self` names the called object of a closure or functor.
* A checked `@borrowck` or `@own` method that has a violation throws a `BorrowCheckError` when called. `unsupported`
  alone does not have this effect; it only prevents a proof.
* Anonymous functions, closures, methods of Base without a signature, and generated keyword and default-argument
  methods are *inferred*: they get the weakest modes that their bodies allow.

The markers `move(x)`, `borrow(x)`, `borrow_mut(x)` and `drop!(x)` may be used in checked code. `drop!` ends the life
of the whole region of `x`. Library types: `Owned{T}(n)` is memory from `malloc`, with checked access that throws
after it was freed. `Locked(x)` takes `x`, and `with_lock(f, l)` calls `f` with it as a `:mut` argument while the lock
is held. It throws if the task already holds the lock. (`Base.Lockable` is reentrant: nested calls give out the same
object twice. It is not supported.) `checked_pointer(a, n)` is `pointer(a)`, but throws if `a` has fewer than `n`
elements, so that `n` elements are known to be valid if `n` is a literal.

## Fully annotated program

A program is an entry point (a function and concrete argument types) and everything reachable from it. It is fully
annotated if every reachable method is one of:

* **checked**: defined with `@borrowck` or `@own`, or a closure in such a method;
* **library**: a method of Base or Core without a signature, which is inferred and then checked in the same way;
* **pure**: a call of a Base or Core method in which all types, also those of functions among the arguments, come from
  Base or Core, no argument or result is tracked, and inference finds the effects `noub` and `inaccessiblememonly`. It
  cannot touch anything tracked, and is left out. This covers arithmetic and ranges;
* **trusted**: marked `@own trusted=:reason`, or in the audited table in `base/borrowck.jl`. Its signature is an
  axiom, and every report lists each one that is used.

`check_program(f, types)` runs without executing `f` and returns a report: `proven`, or `not proven` with the
violations. It is only `proven` if the verified checker accepted the certificate. Without that checker the report says
`not verified`. The caller of the entry point has the obligations of its signature. The result holds for the world age
in which it was checked, and not with `--check-bounds=no`.

### Trusted functions

A trusted function must be memory safe for **every** argument that satisfies its signature and types, like a safe
function with an `unsafe` block in Rust. It does its own checks and its own `GC.@preserve`. For a `Ptr{T}` argument,
it may assume one valid `T`, and no more. `memcpy` with a length can therefore not be trusted, only a wrapper that
takes arrays and checks them. It must not block, give a reference to another task, or store one in a synchronized object:
those need the operations `recv`, `send`, `spawn`, `join` and `store`.

An entry of the table applies to argument types that it lists, and only if the function calls no code outside of Base
for them. `sort!(::Vector{Float64})` can be an entry, and `sort!` for elements with a user-defined `isless` cannot. An
entry for a function that takes functions names a **model**: a checked method that does the same with plain loops, and
is put into the certificate in its place, so that the calls are checked. `map`, `foreach`, `sum(f, v)`, `filter`,
comprehensions and `with_lock` need one.

The table needs at least: for `Array` of any element type `length`, `size`, `isempty`, `eachindex`, `iterate`,
`getindex`, `setindex!` (value `into` the array), `push!` (likewise), `pop!` and `view` and `reshape` (result in the
region of the array), `append!`, `copyto!` (arguments in one region if elements are tracked), `resize!`, `empty!`,
`copy`, `similar`, `fill`, `zeros`, `Vector{T}(undef, n)`, literals, `collect` of ranges; `sum`, `maximum`, `sort!`
for plain numbers; `Dict` with plain or `String` keys; string functions; `print` for numbers and strings; `Channel`,
`Atomic`, and the task functions.

## From Julia to the certificate

The checker reads the inferred code **before inlining**: the `IRCode` after the pass `CC: COMPACT_1`. There, calls
still have the names that signatures are attached to, variables are in SSA form, and unreachable code that inference
has not removed is still present. So the verdict does not depend on the optimizer.

| Julia | operation |
|:--|:--|
| `%new` of a mutable type; `memorynew` | `alloc` |
| `%new` and `tuple` of an immutable type; `PiNode`, `typeassert`, `ifelse`, `memoryref`; `PhiNode`, `UpsilonNode` | `copy` |
| `getfield`, `memoryrefget` with check | `load` for a tracked or shared result, otherwise `read` |
| `setfield!`, `memoryrefset!` with check | `store` for a tracked or shared value, otherwise `write` |
| atomic access of a field of a synchronized object | `load` or `store` in region 0 if the value is shared, otherwise `read`. For `store`, `copy` operands from other regions into region 0 first |
| call with one matching method | `call`, or nothing if pure |
| call with several matching methods that cover all cases | a branch with one `call` in each |
| constant global or literal, if shared | `global D NAME`, with the same name everywhere |
| `Task(f)` | `spawn`, as if it could start at once. `schedule` and settings of the task are `write` |
| `fetch(t)`, `wait(t)` | `join`, for `wait` with an unused result |
| `put!(c, x)`, `Locked(x)` | `send` |
| `take!(c)`, iteration over a `Channel` | `recv` |
| `with_lock(f, l)` | its model: `recv`, `call`, `send`, with a handler that does `send` and `throw` |
| `Core.finalizer(f, x)` with a Julia function | `fin`; the function is put into the file a second time, with a `fin` region |
| `move(x)` | `call` of a function `move ret=x` |
| `drop!(x)`, hints | `release` |
| `gc_preserve_begin a b`, `gc_preserve_end` | one `pres`, `unpres` for each argument |
| `pointer(a)`, `unsafe_convert(Ptr{T}, a)`, `pointer_from_objref(a)`, `checked_pointer(a, n)` | `ptr`, if `a` is one of the values in an open preserve region, seen through `copy`. `N` is the size of the object for `Ref` and mutable structs of plain types, `n` elements for `checked_pointer`, and otherwise 0. If the object is shared by its type, all three variables are in region 0 |
| `unsafe_load(p, i)`, `unsafe_store!(p, x, i)`, literal `i`, plain element type | `pacc` |
| `ccall` of a function in the table | `pres` of its rooted arguments, `call`, `unpres` |
| `try` | `handler`; the exception itself has no operation, see below |
| `===`, `isa`, `typeof`, `isdefined`, branches, plain values | `read` of tracked operands |

A closure is an object that holds what it captures, and its call has the closure as first argument. But if a closure,
tuple, `Generator` or `Filter` has several parts that hold references, then it has no variable of its own. Its parts have
one each, and a callee gets them as separate arguments (lambda lifting). Otherwise a comprehension that reads two arrays
would link them for the whole method. Where it is used as a whole (stored, sent, merged by a `PhiNode`), a `copy` of all
parts makes one value, and links them.

The state for `iterate` of `Dict`, `Set` and `eachsplit` is not checked by these methods. It must come from `iterate` of the
same object. This rule, the one for containers under iteration, that for objects with pointers, and the one for views of
vectors that shrink (`bounds`) are applied by the exporter, which writes `unsupported` for a violation. The theorem about the
checker does not cover them.

**Not proven**, because there is no operation: dynamic dispatch, `invokelatest`, `eval`, generated functions,
`@cfunction`, `llvmcall`, `cglobal`, any `ccall` that is not in the table, `@inbounds` or `boundscheck` off at a call
or access, `@assume_effects` outside of Base, pointer arithmetic, pointers that come from integers, memory or foreign
code when they are dereferenced or given to a function, `unsafe_wrap`, `unsafe_pointer_to_objref`, `WeakRef`,
`finalizer` with a C function, `setglobal!`, globals that are not constant, `current_task`, task-local storage, and
`Task` used through `@sync`, `@async` or `@threads`. Nor may the caught exception be used, except in `isa`, `typeof`
and `rethrow()`. It may refer to anything, so its region is unknown.

**Finding regions.** Every rule that involves regions says that two of them are equal, so union-find over the
statements gives the finest solution. The groups of the `@own` signature are fixed first. If the body forces two of
them together, that is a `signature` violation at the statement that does it. Then `U` is computed forward. An
inferred function starts with one region for each argument, and merges and strengthens them until its body is
accepted; recursion is a fixpoint.

## Hints to the collector

Where a region dies, the compiler inserts a call that says so. The collector stays in charge of all memory, and may
ignore it.

* **Array buffers.** `jl_gc_release_memory(m)` lets the collector free the block of a large `Memory` at once. See
  below.
* **Objects with a finalizer.** `finalize(x)` runs the finalizers and removes them. If the registration is visible as
  well, both are replaced by a call of the finalizer.

Nothing is inserted for other objects. The public `finalize(array)` keeps its meaning.

### Where hints are allowed

The hint is a `release` in the typed certificate, placed where no variable of the region is used afterwards. So the
ordinary rules decide whether it is valid. Two further conditions concern code that is *not* checked, since checked
methods can be called from there:

* **The region was created here.** Its objects come only from `alloc`, or from the results of callees that, in the
  same sense, created what they return (*new* results). It contains no parameter, not even a `:move` one: an
  unannotated caller may still use what it passed. For the same reason it contains nothing from `recv` or `join`.
  `drop!` of such a region is checked, but does nothing at run time.
* **Nothing unknown has seen it.** No statement of the kind "not proven" has a variable of the region as operand.

Then a hint is valid in any checked method, whether or not the whole program is proven. It is inserted only on paths
that return, at the last use or at the start of a block. On exceptional paths, and where the region is given away on
some path only, it is left to the collector.

There is no hint for the old buffer when an array grows. The method that grows it cannot know that no other array
shares the buffer. This may become an extension.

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
4. Search `m` in `mallocarrays` of the current thread, from the end, for at most `64 + nbytes/16` entries. (A collection
   moves the last entries into the gaps, so a buffer that survived one can be anywhere.) Return 0 if it is not there,
   which is always the case if another thread allocated it. Return 0 if the entry lacks `GC_MALLOCD_ALIGNED`:
   `unsafe_wrap` with `own=true` made it.
5. Move the last entry into its place and shorten the list. This is what the sweep does, so the list stays valid.
6. Free the block with `jl_gc_free_memory(m, flags)`, and preserve `errno`. Count it in `gc_num.freecall`, add its size
   to `gc_num.freed` and subtract it from the heap size, which delays the next collection. The heap size must not get
   lower than it was after the last collection, because the heuristics compute the difference. In that case, use
   `jl_batch_accum_free_size` as `jl_free` does, so that the next collection does the accounting.
7. Set `m->ptr` and the owner field to `NULL`. Leave `m->length` alone.

Only the owning thread changes the list between collections, and sweeps happen while all threads are stopped. So the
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

The inserted Julia code is `sizeof(m) > 2000 && ccall(:jl_gc_release_memory, Cint, (Any,), m)`, so that it folds away
for small constant sizes, and does not keep LLVM from removing the allocation.

For debugging, `JULIA_GC_POISON_RELEASED=1` fills the block with `0xdb` and leaks it instead of freeing it, and reports a
second release of the same `Memory`.

### Finalizers

* **Which.** Julia functions, registered in the method or in a callee. A callee whose result has finalizers says so in
  its summary, since `finalize` searches the finalizer lists of all threads: it took 0.07 µs with no other finalizers
  registered, and 0.85 ms with a million. C functions are only used by trusted code. `finalize` runs these too.
* **Effects.** The certificate of the finalizer never contains `recv`, `send`, `join` or `spawn`, so it does not wait for a
  lock that its caller holds. The effect `notaskstate` is not required.
* **Exceptions.** `finalize` catches and prints them. The direct call is used only if the finalizer is `nothrow`.
* **Replacing the registration** needs, after inlining: exactly one registration of the object in this method, which
  dominates the hint; nothing that can throw between them; no cycle through either that avoids the allocation. If
  anything is missing, `finalize(x)` is used.
* **Order.** Finalizers of one object run in reverse order of registration, as `finalize` does it. If several objects
  die at once, the hints are ordered so that the object that was created last goes first, and buffers come after all
  finalizers. Memory safety does not depend on this, since a finalizer cannot reach any other tracked object.
* **Once.** `finalize` removes a finalizer before it runs it. A second hint for the same object finds nothing.
* **No resurrection.** The object is in a `fin` region of the finalizer, and cannot be stored, sent or returned from
  there.

`try_resolve_finalizer!` must not handle objects in checked methods in its present form. It does not require that the
registration dominates the place where it puts the finalizer, nor does it look at loops. So it can run a finalizer
that was never registered, or run it in each iteration while the object is still in use. In checked methods it applies
the conditions for replacing the registration above. Its behaviour for unannotated code is unchanged.

## The two certificates

Both use the same operations, rules and format.

* The **typed** certificate describes the whole program before inlining, including `drop!` and all hints. It decides
  whether the program is proven.
* The **optimized** certificate describes one compiled method that has hints, after all Julia-level passes. It decides
  only whether its hints stay.

They are connected as follows:

1. Hints are inserted into the `IRCode` at `CC: COMPACT_1`, as calls that no pass may move, merge or see through. Each
   has a number, which is the `ID` of the `release` in both certificates.
2. The optimized code is extracted again. Whatever is not understood there (raw pointers, `memmove`, unchecked
   accesses of inlined library code) becomes a call of a trusted function that has all operands and the result in one
   `mut` region. A value of plain type also counts as a variable if it was computed from an address: from `Ptr`,
   `MemoryRef`, `bitcast` or `pointer_from_objref`, except for the data that is loaded through it. So a region dies
   only when the last address into it does.
3. Each `release` must have an `ID` that the typed certificate has for the same method, or for one that was inlined
   into it. Hints may be missing or duplicated.
4. The compiler's own validator checks each hint in the optimized code by itself, and **removes those that it cannot
   justify**. The others stay. The program is still proven: the typed certificate without some of its `release` operations is
   accepted as well.

The optimized certificate is not written to a file at present, so this second check is not repeated by the verified checker.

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
  Otherwise the hint stays `finalize(x)`. Both are correct, so a wrong answer does not affect safety.

Escape analysis is not verified, and never turns a violation into an accepted program. In debug mode, each region that
dies in a method is compared with its result, and a case in which it claims *less* escape than the checker derives is
reported.

## Proof and trusted base

The checker in `proof/borrowck` is proven sound in Lean: *if it accepts a certificate, then no execution of the
abstract program, for any schedule of the tasks and any behaviour of the collector that is allowed, reaches a
memory-safety error.* The errors are those of the format document. Type confusion is ruled out by the translation
instead: there is no operation for an access with another type.

The guarantee assumes, and does not prove, that

* the translation from Julia code to the certificate is faithful, including the kinds of types;
* inference with its effects, the optimizer, codegen, LLVM, the collector and the C runtime are correct;
* trusted functions keep their signatures, and do the same as their models;
* the caller of the entry point keeps its signature;
* the operating system and the hardware behave.

Each report repeats this, with the trusted functions it used.

## Limits and extensions

Regions are coarse. These programs are safe but not accepted, or not without a change:

* `f!(s.a, s.b)` for two fields of one object, where `f!` keeps its arguments apart. Give `f!` the mode `into`, or
  pass `s`.
* A mutable helper object that holds a `:borrow` argument. The argument has to be `:mut`.
* One variable for values of two regions, one of which is given away later.
* Parallel loops that share an array.

In this order, these may be added later. Each needs a rule, a proof and an entry here, and none is needed for the
guarantee: parallel calls that borrow (`par`); accesses that a dominating comparison shows to be in bounds; hints for
the old buffer after growth; hints for buffers of references, which needs the optimized certificate to treat
`m.length` as an address.

## Examples

`test/borrowck/*.jl` are programs with a header:

| line | meaning |
|:--|:--|
| `# entry: main()` | the entry point |
| `# verdict: proven` or `rejected` | expected result; `rejected` means not proven, with at least the violation given by the next two lines |
| `# rule: NAME`, `# at: TEXT` | the rule, and a part of the line that is reported |
| `# hint: FUNCTION VARIABLE` | there is a hint for the region of this variable in this function. The region of `# no-hint:` has none |
| `# why:` | the reason |

`test/borrowck/programs/*.jl` are larger programs that are proven, each with mutants that must be rejected. `demo.jl` there runs
the mutants without checks to show what goes wrong, and `bench.jl` measures the hints. See `common.jl` for the format.

`test/borrowck/certificates/*.bck` are certificates with `# verdict: accept` or `reject`. Each rejected one reaches an
error if the one rule that rejects it is left out.

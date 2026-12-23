# Borrow checker

The borrow checker is a static analysis on top of the garbage collector. In checked code it also tells the collector
which objects are dead, so that they are freed before the next collection. It does not change how unannotated code
is compiled or run. Its purpose is this guarantee:

> A fully borrow-annotated program with no borrow violations can be proven memory safe at compile time.

This document defines each word of that sentence. It is the contract between the compiler pass
(`Compiler/src/ssair/borrowck.jl`), the library (`base/borrowck.jl`) and the proof (`proof/borrowck`). If they
disagree, the more restrictive one applies until this text is corrected.

## Memory safe

An execution is memory safe if it never does any of the following:

1. **Dangling access**: use of a raw pointer after the object it points into was collected, or after the buffer was
   replaced. The collector may reclaim any object that is not reachable from a *live* variable, a `GC.@preserve`
   region that is still open, a global, or a suspended task. A raw pointer keeps nothing alive.
2. **Use after free, double free, invalid free**, both of memory that is managed by hand (`Libc.malloc`, `Owned`) and
   of objects that the compiler frees early.
3. **Out-of-bounds access.** A failing bounds check that throws is safe.
4. **Data race**: two tasks access the same location without synchronization, and at least one access is a write.
5. **Type confusion**: an access to memory as a type it does not hold, when either type contains references.

Leaks, deadlocks, exceptions, stack overflow, running out of memory, and reading unspecified *plain bits* from
`undef` memory are not memory-safety errors. A pointer read from unspecified bits has no provenance, and so may
not be used.

## Fully annotated program

A program is an entry point (a function and concrete argument types) and everything reachable from it. It is
fully annotated if every reachable method is one of:

* **checked**: defined with `@borrowck`, with an ownership signature (`@own`) for each argument or result that can
  hold references, and its body satisfies the rules against that signature;
* **verified library code**: a Base method without annotations whose inferred signature is checked in the same way;
* **trusted**: marked `@own trusted=:reason`, or in the audited table of builtins and foreign functions. This
  corresponds to `unsafe` in Rust. Its signature is an axiom, and every report lists each one that is used.

A dynamic dispatch, a call of anything else, code that is generated or evaluated at run time, or a construct that
the checker does not support makes the program *not proven*. It is never silently accepted.

## Violations

In checked code:

* **Ownership.** Each object has one owner, or is shared and then immutable or synchronized. `move` transfers it.
  Neither the object nor a borrow of it may be used after a move or `drop!`.
* **Aliasing.** While an exclusive borrow (`:mut`) is live, nothing else accesses the object; while a shared borrow
  is live, nothing writes to it. Operations that may replace a buffer (such as `push!`) need an exclusive borrow, so
  no element reference or pointer into it can be live.
* **Lifetimes.** A borrow does not outlive its owner. This includes raw pointers: `pointer(a)` is a borrow of `a`
  that is only valid inside a `GC.@preserve a` region. A pointer without known provenance may be neither
  dereferenced nor passed to a function that does so.
* **Signatures.** The body keeps the promises of the `@own` signature, and each caller its obligations.
* **Bounds.** `@inbounds`, `unsafe_load`, `unsafe_store!` and similar are allowed only in trusted code, or where the
  checker proves the access to be in bounds.
* **Tasks.** What a spawned task captures is moved to it, or is deeply immutable, or is synchronized (`Atomic`,
  a value guarded by a lock). A scoped task may borrow. Globals are constant and deeply immutable, or synchronized.

## Proven at compile time

`check_program(f, types)` runs without executing `f`. It exports one certificate for the whole call graph, which an
independent checker verifies. That checker is proven sound in Lean: *if it accepts a program, no execution of the
modelled program, for any schedule of the tasks and any behaviour of the collector that is allowed above, reaches a
memory-safety error.* Only a program that the verified checker accepts is reported as `proven`.

The check uses inferred code *before* inlining, so whether a program is accepted does not depend on what the
optimizer does, and unreachable and throwing paths are checked too.

## Early frees

In checked code, the compiler frees an object that it owns after the last use, instead of leaving it to the next
collection. An early free is an optimization with these rules:

* It must be proven. The object is uniquely owned at that point: no variable that is used later, no suspended caller,
  task, global, or live object can reach it, and no raw pointer into it is used later. Whatever is not proven is left
  to the collector, so a missing proof costs memory for a while, never safety.
* Frees are inserted into optimized code, after inlining and `GC.@preserve` lowering decisions are known, and no later
  pass may move an access past one. They are checked again by an independent validator, and appear in a certificate
  that the verified checker accepts by the same rules. A program is only `proven` with its early frees included.
* The collector must agree. The runtime may decline any free, for example of an object that is in a remembered set,
  has a finalizer or a weak reference, is in an image, or while a sweep is running. A freed cell must never be
  visible to marking or sweeping as a live or as a doubly free cell. Accounting (`gc_num`, heap size) stays right.
* Buffers matter most: the `Memory` of an array, and buffers that growth has replaced.
* A collector without support for it (MMTk) ignores early frees.

## Escape analysis

`EscapeAnalysis` already computes, on optimized code, where values escape, what they may alias, and how arguments
escape through calls. The borrow checker uses it to

* skip work: an allocation that it says escapes is not analyzed further as a candidate for an early free;
* find candidates and add precision, for example for fields and for summaries of unannotated callees.

Its results are hints, not evidence, since it is not verified. A free is inserted only if the validator accepts it
without relying on a hint, and a hint never turns a violation into an accepted program. In the other direction, checked
`@own` signatures can make escape analysis more precise, but only for checked callees. The two share one summary cache
where possible. A disagreement in which escape analysis claims *less* escape than the checker derives is worth a report.

## Trusted base

The guarantee assumes, and does not prove, that the translation from Julia code to the certificates is faithful;
that inference, the optimizer, LLVM, the collector and the C runtime are correct; that the trusted signatures hold;
and that the operating system and hardware behave. Each report repeats this, with the trusted methods it used.

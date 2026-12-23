# Borrow checker

The borrow checker is a static analysis on top of the garbage collector. In checked code it also
hints to the collector where an object is dead, so that it can be cleared before the next collection. It does not
change how unannotated code is compiled or run. Its purpose is this guarantee:

> A fully borrow-annotated program with no borrow violations can be proven memory safe at compile time.

This document defines each word of that sentence. It is the contract between the compiler pass
(`Compiler/src/ssair/borrowck.jl`), the library (`base/borrowck.jl`) and the proof (`proof/borrowck`). If they
disagree, the more restrictive one applies until this text is corrected.

## Memory safe

An execution is memory safe if it never does any of the following:

1. **Dangling access**: use of a raw pointer after the object it points into was collected, or after the buffer was
   replaced. The collector may reclaim any object that is not reachable from a *live* variable, a `GC.@preserve`
   region that is still open, a global, or a suspended task. A raw pointer keeps nothing alive.
2. **Use after free, double free, invalid free**, of memory that is managed by hand (`Libc.malloc`, `Owned`),
   and of a finalizer's resource or an array buffer that was cleared because of a hint.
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

## Hints to the collector

Where the borrow checker proves that an object is dead, the compiler inserts a hint that it is ready to be cleared.
The collector stays in charge of all memory. A hint is a statically inserted call, in one of two forms:

* **Array buffers.** A `Memory` whose data is too large for the pools (about 2 kB) has it in a separate `malloc`ed
  block, which the collector tracks per thread and frees when a sweep finds the `Memory` unmarked. The hint is the
  built-in finalizer of such a buffer: one small runtime function that lets the collector release the block at once
  and stop counting it. It applies to the buffer of a dead `Array`, to a bare `Memory`, and to the buffer that growth
  has replaced. The collector may ignore it. It does so for anything other than a block that it allocated itself:
  small buffers stored in the pools, empty buffers, buffers owned by a `String`, and memory from `unsafe_wrap`. The
  `Memory` header, like every small object, is left to the next collection.
* **Objects with a finalizer.** The hint is the finalizer itself, replacing its registration, if both are visible in
  the method after inlining; otherwise `finalize(x)`, which runs and removes the finalizers that a callee registered.
  This generalizes what `try_resolve_finalizer!` (`Compiler/src/ssair/passes.jl`) does for objects that do not leave a
  method.

Nothing is inserted for other objects. The public `finalize(array)` keeps its meaning, since anyone may call it on an
array that is still in use. MMTk ignores the hint for buffers.

These rules apply to both forms:

* **It must be proven.** The object is uniquely owned there: no variable that is used later, no caller, task, global
  or live object can reach it, and no pointer derived from it, or from the buffer or resource that is released, is used
  later. For a buffer this includes every other array, view or reference that shares it. The collector acts on a hint
  without checking it, so a wrong one is a use after free. Whatever is not proven gets no hint, which is never unsafe.
* **Each finalizer runs once, and each buffer is released once**, on every path. On exceptional paths, or where paths disagree, it may be left to the
  collector.
* **Observable behaviour.** A finalizer now runs in the task that owned the object, possibly while it holds locks. The
  existing conditions for inlining finalizers (`is_finalizer_inlineable`) must hold, or the finalizer must be checked or
  trusted code that is known not to block or yield. Its own body is part of the program that is checked.
* Insertions are rechecked by an independent validator and appear in the certificate that the verified checker accepts.
  A program is only `proven` with its hints included.

## Escape analysis

`try_resolve_finalizer!` already relies on `EscapeAnalysis` when an object is passed to other code. The borrow checker
works with it rather than beside it:

* escape analysis finds candidates, rules out objects that escape, and gives liveness and alias information;
* the borrow checker adds what escape analysis cannot see: ownership across calls that are not inlined, moves,
  finalizers registered by a callee, and aliases through phi nodes;
* the two share summaries of callees where possible.

Escape analysis is not verified, so its results only guide the search. A hint to the collector is inserted only if the validator accepts it
without relying on them, and they never turn a violation into an accepted program. A disagreement in which escape
analysis claims *less* escape than the checker derives is worth a report.

## Trusted base

The guarantee assumes, and does not prove, that the translation from Julia code to the certificates is faithful;
that inference, the optimizer, LLVM, the collector and the C runtime are correct; that the trusted signatures hold;
and that the operating system and hardware behave. Each report repeats this, with the trusted methods it used.

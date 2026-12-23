# A verified checker for the borrow checker's drops

A Lean 4 (4.15.0, no dependencies) model of the rules in `doc/src/devdocs/borrowck.md`, with an executable
checker and a proof that programs it accepts never use freed memory.

```
lake build                               # checks all proofs, prints the axioms used, builds the tool
.lake/build/bin/borrowck-verify [-v] FILE...   # check files in the format of Compiler/src/ssair/borrowck_format.md
test/run.sh                              # examples for the tool
```

## What is proven

```lean
theorem check_sound {P : Program} {cs : Certificate} (ck : check P cs = true) : Safe P
```

`Safe P`: from any initial state, no sequence of steps reaches the error state. The error state is entered when an
operation accesses a freed object, when something is freed twice, or when the rest of the program ("the world")
can reach a freed object. (`Semantics.lean`)

* A program is a set of functions. The world calls them in any order. Each body is checked **against its own
  signature, assuming only the signatures of the others**. The theorem is about the whole program with real
  calls, so mutual recursion is included, and there is no assumption that callees behave.
* Unknown code may **call back**: while a function is in an unknown call (`extern`), the world can call any function of
  the program, to any depth. It can also catch exceptions of what it called, and then return to the suspended
  function. (`Examples.callback_frees` is such an execution.)
* Branches are nondeterministic. Between any two steps the world can allocate, and overwrite anything it can reach
  with anything it can reach. Any operation can throw, which ends the frames down to one that called the world. The
  operands are then in the hands of the world.
* What happens on paths that never return is not part of a signature (`FCert.doom`).

Further theorems:

* `freed_only_by_drop`: an object is freed only by a `drop` in the running function.
* `frames_live`: everything reachable from live variables of all suspended frames that can still resume is live. So
  neither callees nor callbacks free anything that a frame below them still uses.
* `Examples.*_ok`, `good_frees`, `callback_frees`: accepted programs, including one with mutual recursion and one with
  callbacks; objects really are freed.
* `Examples.*_rejected`: use after drop, double drop, drops of escaped, aliased and contained objects, a callee
  dropping its argument, a recursive function with a false signature, and the counterexamples to earlier versions of
  the contract (`ce1` to `ce4d`, `ce6`, `ce9` to `ce11`). For each, an execution reaches the error state, and so
  *every* certificate is rejected.

There is no `sorry` and no `native_decide`. `Axioms.lean` prints the axioms of each theorem during the build: at most
`propext`, `Classical.choice` and `Quot.sound`.

## What is not proven

**That Julia is memory safe.** The theorem is about the abstract programs of `Syntax.lean`. Nothing here shows that

* `borrowck.jl` extracts an abstract program that covers everything the Julia IR does, including its judgement of
  which types hold no references or may hold a buffer;
* code generation, LLVM, or the C runtime implement the operations as modelled, or that later passes keep the drops
  in the right place;
* `ccall`, `unsafe_*`, pointers, `gc_preserve`, or finalizers follow the rules. The signatures of C functions are
  assumed;
* the analysis in `borrowck.jl` is equivalent to `check`. It is a different program. Only the output that
  is passed through `borrowck-verify` is covered. Known differences are below.

**That memory is freed.** It is not: `Examples.leaky_leaks` is an accepted program that ends with a live object that
nothing refers to. Leaks come from objects that escape, exceptions, and places where no `drop` was inserted.

Assumptions of the model that the implementation has to meet:

* The world never frees anything. Code without a checked body, dynamic calls, and functions with exception
  handlers belong to the world: they must not drop anything, and their arguments must escape.
* There is **one stack**. Callbacks are nested: the function that made the unknown call resumes only after
  everything that was called back has returned or thrown. **Not modelled** are other tasks or threads that
  run checked code whose frames interleave with these in another order. Julia programs do that all the time. The
  expected argument is that another task only frees objects that it created itself and that did not escape, so
  that it looks like steps of the world to this one. That is not formalised.
* Callbacks happen at `extern`. Where the exporter prints a call with a known signature but without a body, for example
  a C function in `FOREIGN_SIGS`, the callee is assumed to obey its signature, *including* anything it calls back.
* Every step is atomic; there are no data races.
* `drop deep` frees each distinct buffer once. Zero-length `Memory` singletons are not freed. (`jl_own_drop_deep` and
  `own_is_droppable` in `src/gc-own.c` do this, judging by reading them.)
* An operation touches the objects that `OpErr` in `Semantics.lean` lists. Merely copying, storing or returning a
  dangling reference is not an error by itself; using it, or the world being able to reach it, is.
* A buffer is stored only through variables whose type can hold one (`maybuf`).

The parser (`Parse.lean`) and the inference of certificates (`Infer.lean`) are not verified. A wrong inference is
harmless, since its result is checked. A wrong parser is not. It also makes these translations:

* Arguments without a `loans` line hold no reference, according to the compiler, and are replaced by such a value.
* The model has no counterpart of a result that is anything reachable from an *escaped* argument (`er`). It
  is weakened to an external result, for the function and for its calls.
* A `call` without `fn=`, without arguments, and with `alias ext=1` is an unknown call (`extern`).
* A block without successors that does not `ret` gets a successor without effect, so that its last operation happens.
* A call of a function that is not in the file (or without `fn=`) **assumes** its signature. The tool then says
  `checked, assuming N callee signatures`. Only `whole program checked` is an instance of `check_sound`.

## Differences from `borrowck.jl`

The checker here is coarser, so it rejects some programs that the compiler accepts:

* `B(a)` is computed from `L`, not from what fields may *directly* point to (`direct`, `dcontents`). For example, a deep
  drop of a `Vector` whose elements are still used elsewhere is rejected. The refinement is not proven here.
* `ret=fresh` needs the returned variable to be the allocation itself, not a copy or a phi of it.
* The `BORROWCK_SELF_STORE` rule (off by default) is not covered.

In one respect it is finer: `home` tracks in which arguments a fresh object may end up. This is how the holes 9 and 10
(a fresh object stored into two arguments, or stored and also returned) are closed.

## Files

| file | content |
|:--|:--|
| `Syntax`, `Semantics` | programs and their execution |
| `Checker` | the executable `check` |
| `Invariant`, `Preserve`, `Calls` | the ghost state and how operations preserve it |
| `Bits`, `Extract` | from the `Bool` check to propositions |
| `Soundness`, `Corollaries`, `Axioms` | the theorems |
| `Trace`, `Examples` | running concrete programs; accepted and rejected examples |
| `Infer`, `Parse`, `Main.lean` | the tool; unverified |

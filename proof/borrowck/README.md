# A verified checker for the borrow checker

A Lean 4 (4.15.0, no dependencies) model of the programs of `Compiler/src/ssair/borrowck_format.md`, an executable
checker for them, and a proof that the programs that it accepts are memory safe. The contract is
`doc/src/devdocs/borrowck.md`.

```
lake build                                   # checks all proofs and builds the tool
.lake/build/bin/borrowck-verify [-q] FILE... # check certificates
test/run.sh                                  # examples for the tool
```

## The theorem

```lean
theorem check_sound (P : Program) (ok : check P = true) : Safe P
def Safe (P : Program) : Prop := ∀ s, Init P s → ∀ e, ¬ Steps P (.ok s) (.err e)
```

`Safe P` (`Safety.lean`): starting with a call of the entry point with arguments that satisfy its signature, no
sequence of steps ends in an error. The steps (`Semantics.lean`) are

* operations, calls, returns, branches (any successor) and exceptions (at any operation) of **any task**, in any
  order, where tasks create more tasks, and give objects to each other through handles and queues;
* **the collector**, between any two steps. It chooses any set that contains the roots (live variables of all frames,
  open preserve regions, globals) and is closed under references, and may mark any other object as collected, or start
  its finalizers in a new task. Raw pointers are not roots. Collected objects are never reused, so each access through
  a dangling pointer counts;
* **hints**: `release` marks any subset of the objects that its operands own as released, also none, and their
  finalizers may start.

Any of these is an error: access to a collected object; access to a released one, unless by its own finalizer, and
also to release it again; two tasks about to access one object that is neither immutable nor synchronized, one of them
to write; access outside of the valid bytes; write to an immutable object.

The initial heap is arbitrary: cyclic, with values in queues, registered finalizers, and garbage.

`Axioms.lean` makes the build fail if the theorem depends on more than `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no `native_decide`.

**It is not vacuous** (`Examples.lean`). `Works`: accepted programs that run to their end, with a pointer, a task, a
channel, an exception, a finalizer, a hint, and collection. `Fails`: for each kind of error, a program that the
checker rejects, with an execution that reaches the error. These are the files in `test`, read when Lean compiles the
examples. The executions are checked by the kernel, with the interpreter in `Run.lean`, which is proven to do only
steps of the semantics.

## What is not proven

**That Julia is memory safe.** The theorem is about the abstract programs. The word `PROVEN` in the output of the tool means that the
certificate was accepted, so that the theorem applies to it. It does not say that the certificate describes the Julia program
correctly. The part of Julia that writes certificates is not verified, and is experimental. It is assumed that

* the certificate describes the Julia program: all accesses, calls, tasks and pointers, and which types are immutable
  or synchronized (region 0);
* the reader (`Parse.lean`) understands the certificate as the format says. It is about 400 lines and not verified;
* trusted functions do nothing that the most general body for their signature could not do. The reader writes this
  body into the program (`Parse.trusted`), and `check` checks it. It does not link regions that the signature keeps
  apart. A finalizer that a trusted function registers itself is not in the model: it has to be safe whenever its
  object is unreachable or released;
* models do the same as the functions that they replace;
* inference, the optimizer, codegen, LLVM, the collector and the runtime are correct;
* the caller of the entry point keeps its signature;
* the compiled `check` computes the same as the function in the theorem: the Lean compiler is trusted when the tool
  runs.

The tool prints the names, signatures and reasons of all trusted functions, and the models, of an accepted program.
For a file with `stage optimized`, which is about one compiled function, it says `ACCEPTED`, not `PROVEN`, as the
signatures of the callees come from the typed certificate. How the two stages are connected is argued in the contract,
not proven.

Also not covered: type confusion (there is no operation for it), deadlocks, leaks, and stack overflow.

## The checker

`check` (`Checker.lean`) is one pass over each block, starting from the given `in` sets. It has no fixpoint, so there
is nothing to trust or prove about one. A program with 240000 lines takes about 2 seconds.

## The proof

The program runs together with ghost state (`Ghost.lean`). Each region of each frame stands for an *instance*, and so
does each value in a queue. Every object belongs to one instance. Giving a region away means that the frame continues
with a new instance. The invariant `Inv` says:

* fields lead to objects of the same instance, or to shared ones;
* an instance belongs to the frames of at most one task, or to one queue slot. Below a frame, `Sep` says what the
  callers have lent;
* usable variables refer to objects of the instance for their region;
* a usable pointer points into an object that an open preserve region holds, directly or through one field, in the
  frame or in a caller;
* released objects are in instances that nobody has;
* there is a set with all roots and no collected object;
* objects whose finalizers have started are out of reach for all other tasks.

| file | content |
|:--|:--|
| `Syntax`, `Semantics`, `Checker`, `Safety` | what the theorem is about. Read these to know what is proven |
| `Sets`, `Code` | from the `Bool` checks to propositions; live variables are usable |
| `Ghost` | the invariant |
| `Micro`, `Heap` | small changes of the ghost state that preserve it |
| `Exec`, `Calls` | operations; calls, tasks, returns, exceptions |
| `Soundness`, `Axioms` | states and steps, and the theorem |
| `Run`, `Load`, `Examples` | concrete executions |
| `Parse`, `Explain`, `Main.lean` | the tool; unverified. `Explain` only makes messages |

## Tests

`test/run.sh` runs the tool on `test/*.bck` and on `test/borrowck/certificates/*.bck`, and compares with the verdict
in the first line of each file: `accept`, `reject` or `malformed` (exit codes 0, 1 and 2).

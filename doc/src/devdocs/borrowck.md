# [Ownership and borrow checking](@id man-borrowck)

Julia built from this branch has no tracing garbage collector. Heap memory is reclaimed only by
*drops* that the compiler inserts after a borrow checker has proven them safe.

## Model

* Every heap allocation is an *allocation site* `a` (a mutable `Expr(:new)`, `Core.memorynew`, a
  whitelisted allocating `foreigncall`, or an `:invoke` whose callee summary says it returns a
  fresh, uniquely owned object).
* Every SSA value / argument `v` carries a set of *loans* `L(v)`: all sites that may be reached
  (transitively) from `v`.
* A site that may be reachable from outside the frame (stored to unknown memory, passed to an
  unknown callee, ...) has *escaped*. Escaped objects are `'static`: they are **never freed**.
* Ownership that cannot be proven is therefore a leak, never a use-after-free.

### Loan constraints (flow-insensitive, least fixpoint)

| statement | constraint |
|:--|:--|
| `v = alloc_a(args...)` | `a ∈ L(v)`, `C(a) ⊇ L(args)` |
| `v = copy(w...)` (Pi, phi, immutable `:new`, `memoryrefnew`, ifelse) | `L(v) ⊇ L(w)` |
| `v = load(w)` (getfield, memoryrefget) | `L(v) ⊇ L(w)` unless `v`'s type can hold no reference |
| `store(w, x)` | for `b ∈ L(w)`: `C(b) ⊇ L(x)`; if `w` may point outside local sites, `x` escapes |
| `v = call(w...)`, borrowing callee | `L(v) ⊇ L(wᵢ)` for each `i` the summary says is returned |
| closure | `a ∈ L(v) ∧ b ∈ C(a) ⟹ b ∈ L(v)` |

### Flow conditions (per program point)

* `Esc(p)`: may-escaped sites, forward, union at joins, closed under `C`.
* `Own(p)`: sites that are *definitely* allocated and not dropped, forward, intersection at joins.
* `Live(p)`: live SSA values, backward. `gc_preserve_begin` tokens carry the loans of their
  arguments and are used by `gc_preserve_end`.

`drop(a)` at `p` is accepted iff `a ∈ Own(p)`, `a ∉ Esc(p)`, and no `v` live after `p` has
`a ∈ L(v)`. Re-executing `alloc_a` while some live value still has `a ∈ L(v)` disqualifies `a`.

### Interprocedural summaries (cached on the `CodeInstance`)

For each argument: does it escape on some *normally returning* path; may the result alias it; are
its memory-typed fields overwritten with memory that is not fresh (`taint`). For the result: is it a
fresh uniquely owned object. No summary (dynamic call, recursion, `try`) means everything escapes.

### Drops

`drop` frees one object. A drop of an object whose directly referenced `Memory` buffers are fresh and
unshared is *deep* and also frees those buffers. Boxed elements are never freed through a buffer.
On exceptional exit nothing is dropped (leak).

## Amendments (these take precedence over the text above)

The first version of these rules was unsound; the holes were found by the Lean formalisation.

1. **`EXT`** is a pseudo-loan for "not created by this frame, or unknown". It is always in `Esc`.
   Arguments, globals and unknown results carry it, and so do loads from anything carrying it.
   Storing into `w` with `L(w) ∩ ({EXT} ∪ Esc(p)) ≠ ∅` escapes the stored value, including when it
   stores one part of an argument into another part of the same argument.
2. Summaries have two more bits: `writes_ext(i)`, a reference that is not fresh may be stored into
   the graph of argument `i` (the caller adds `EXT` to `C(b)` for every `b ∈ L(wᵢ)`), and `ret_ext`,
   the result may be an external object (the caller adds `EXT` to `L(v)`).
3. `Esc` is never killed when an allocation site is re-executed.
4. Let `B(a)` be the sites that a memory-typed field of `a` may reference directly. A deep drop of
   `a` frees `F = {a} ∪ B(a)`. It needs `F ∩ (Esc ∪ {EXT}) = ∅` and no live `v` with
   `L(v) ∩ F ≠ ∅`. It then removes `F` from `Own`, and any other site whose own `F` overlaps can no
   longer be deep dropped. Fresh memory stored by a callee avoids `writes_ext` only if it is stored
   exactly once and neither returned nor kept.
5. Zero-length `Memory` singletons are never freed. Memory with an owner (`String`, `unsafe_wrap`)
   aliases that owner.
6. A function that contains an exception handler has no drops and no summary.

## Annotations

`@own` states a method's ownership signature. It is stored as `Expr(:meta, Expr(:own, ...))` and is
usable from `boot.jl` onwards, before `Base` or the compiler exist.

```julia
@own dest=:mut src=:borrow ret=:dest function copyto!(dest, src) ... end
@own x=:borrow ret=:fresh function copy(x) ... end
```

| mode | the callee | the caller |
|:--|:--|:--|
| `:borrow` | keeps no reference to the argument and stores no reference into it | keeps ownership |
| `:mut` | keeps no reference; may mutate it, storing only fresh values | keeps ownership |
| `:move` | may keep it, but **never frees it** | loses ownership |
| `:static` | may do anything | the argument escapes |

`ret` is `:fresh`, `:static`, or the name of the argument it borrows from.

* Annotations are **checked against the body, never trusted**. A method that violates its
  signature gets the everything-escapes summary, and is rejected under `@borrowck`.
* While a recursive cycle is being checked, calls inside it may assume the annotated signatures.
  They are committed only when every body in the cycle checks; otherwise all of them are discarded.
  This is what annotations add over inference, which must give up on recursion.
* A callee never frees an argument, because an unannotated or dynamic caller may pass a shared
  object. Dynamic dispatch therefore still escapes its arguments.
* A `foreigncall` has no body to check, so its signature is a trusted axiom. These live in one
  audited table and nowhere else.
* During bootstrap no drop is executed until the compiler has checked itself: code running before
  that point is interpreted or uninferred, and simply leaks.

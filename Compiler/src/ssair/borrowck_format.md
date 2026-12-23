# Certificate format of the borrow checker

`Compiler.export_certificate(io, f, types; interp, link=false)` writes one certificate for each method of `f`
that matches `types`. It describes the abstract program that `borrowck.jl` extracted from the optimized IR, all
sets that the analysis computed for it, and the drops that it would insert. The rules are in
`doc/src/devdocs/borrowck.md`.

What a checker of this file establishes is that the drops are safe *for the abstract program*. That the
abstract program over-approximates the Julia IR (`bck_extract`), and the signatures of C functions
(`FOREIGN_SIGS`), have to be trusted.

## Lexical structure

A certificate is a sequence of lines, from `borrowck 1` to `end`. Tokens are separated by single spaces. A file
may contain several certificates.

* A *variable* is a number. `0` is the external constant: a global or literal that can hold a reference.
  `1` to `nargs` are the arguments (argument 1 is the called function itself), and `nargs + i` is the value of
  statement `i`. If `nvars` is `N`, then `N` is the unused result of a `call`, and `N + 2`
  is a value that holds no reference (only in a `call` with `fn=`).
* A *loan* is `0` for `EXT`, "not created by this function, or unknown", or else the variable that an allocation
  defines, which is also the name of the allocation site. Arguments are external.

## Header

| line | meaning |
|:--|:--|
| `name STRING` | the method instance, with `_` in place of spaces |
| `nargs N` | number of arguments |
| `sig RES ext=B taint=B FLAGS...` | the summary, with one `FLAGS` per argument. Absent if there is none: everything escapes |
| `nvars N` | number of variables |
| `maybuf V...` | variables whose type can hold a `Memory`, `MemoryRef` or `Ptr` directly |
| `site V drop=B buf=B str=B` | allocation site `V`: may a drop free it; is it a buffer; is it a `String` |

`RES` is `fresh`, if the result is a new object that only the caller refers to, or `alias`. `ext=1`: the result may
be, or contain, an external object. `taint=1`: buffers that a fresh result refers to directly may be shared.

`FLAGS` is `-` or a combination of

| flag | meaning for the argument |
|:--|:--|
| `e` | it may escape |
| `r` | the result may alias it, or contain a reference into it |
| `x` | a reference that is not fresh may be stored into it (`writes_ext`) |
| `t` | a buffer that is not fresh may be stored into it |
| `m` | anything may be stored into it. Informative, except for the check of `:borrow` in `@own` |

## Body

`block I reach=B succs J...` starts basic block `I`. Blocks are numbered from 1, in order. Execution
starts at block 1. The operations of the block follow, one per line, and they are executed in order.

| operation | meaning |
|:--|:--|
| `phi D P:V ...` | on entry from block `P`, `D = V`. A predecessor that is not listed gives a value without references. All `phi` of a block come first and are executed in parallel |
| `alloc D B V...` | `D` is a new object, a buffer if `B` is 1, that refers to `V...` |
| `copy D V...` | `D` is one of `V...`, or an immutable value that consists of them |
| `load D W` | `D` is read out of `W` |
| `store W X` | `X` is stored into `W` |
| `call D RES ext=B taint=B V:FLAGS ...` | a call with a known signature. Arguments that escape have an `escape` before it, and the flag `e` is not repeated |
| `call D RES ext=B taint=B fn=NAME V:FLAGS ...` | the same, only with `link=true`, and with all arguments in order. If the file has a certificate with that `name`, then its `sig` must match apart from `e` |
| `use V...` | the objects may be accessed |
| `escape V...` | each `V` becomes reachable from outside |
| `ret [V]` | return. No `V` if the value holds no reference |
| `drop V deep\|shallow` | frees the newest object of site `V`, and if `deep`, also the buffers that it refers to directly |

A statement that gives an unknown value is a `call` without arguments, and with `alias ext=1`. A call without a
summary is an `escape` of all arguments, followed by that. A block without successors that does not end in
`ret` throws.

A `drop` for a statement with several operations comes after the last one. A `drop` at the entry of
a block comes after its `phi`.

## Results of the analysis

All sets are lists of loans. Empty sets are omitted.

| line | meaning |
|:--|:--|
| `loans V S...` | `L(V)`: everything that may be reachable from variable `V` |
| `contents A S...` | `C(A)`: everything that may be reachable from the contents of `A`; transitively closed |
| `direct V S...` | what the reference in `V` itself may point to |
| `dcontents A S...` | what fields of `A` may directly point to |
| `bufs A S...` | `B(A)`: buffers that `A` may refer to directly. `0` if one of them may be shared |
| `escaped I S...` | `Esc` at the entry of block `I` |

`bufs` is computed from `direct`, where the contract and the Lean checker use `loans`. It is a subset of that, and
matters for a `Vector` of boxed elements: the elements are in `L` of its buffer, but are not freed with it. A
checker that uses `loans` therefore rejects some deep drops that the compiler makes, and some `sig` lines with
`fresh` and `taint=0`. Similarly, a result is `fresh` if all that it may *directly* be is fresh, even if its contents
have escaped.

A loan `S` counts as a possible buffer for `bufs` if its `site` line has `buf=1`, or if `S` is in its own `dcontents`:
that is the case if a callee may have allocated objects with the loan `S`.

A checker should recompute these sets, or check that they are a fixpoint, rather than trust them.

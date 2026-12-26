# Certificates of the borrow checker

A certificate describes a whole program as a small abstract program, with enough information to check the rules
of `doc/src/devdocs/borrowck.md` in one pass. `Compiler/src/ssair/borrowck.jl` writes it, and `proof/borrowck` reads it.
This file defines the text format, what each operation means, and which programs are accepted. `test/borrowck/certificates`
has examples, one for each rule that is easy to forget.

## Idea

Every variable that can hold a reference belongs to a **region** of its function. A region is a set of objects.
References only lead from an object to objects of the same region, or to *shared* objects, which are region `0`: those that
are deeply immutable or synchronized. So whoever has a region to itself has everything that can be reached from it.

At each point of a function there is a set `U` of variables that are *usable*. Giving a region away, releasing it, or
changing what a pointer relies on removes variables from `U`. Using a variable that is not in `U` is a violation.
That is the whole checker: regions do not depend on the program point, and `U` is computed forward.

## Text

One item per line, tokens separated by single spaces, `#` starts a comment line. Variables, regions and blocks are numbers.
There are no empty lines. Function names have no spaces and are unique. `_` stands for an operand or result that holds no
reference.

```
borrowck 2
stage typed|optimized
entry NAME
fn NAME checked|library|model|trusted [REASON]
region R borrow|mut|move|fin          one line for each region that contains a parameter
var V R                               a variable that holds references
var V R token                         a preserve region
var V R ptr K N                       a raw pointer, protected by token K, or by the caller if K is 0; N bytes are valid
params V ...                          variables, or _; all of them are declared by `var`
ret none|new|0|R                      no reference | a region of its own | shared | in the region R, which has a `region` line
block B [handler H]                   blocks are numbered from 1 in order; execution starts at 1, which has no predecessor
in V ...                              the set U at the start of the block
OPERATION                             any number of them
goto B ...  |  ret [V]  |  throw      the last line of a block
end                                   of the function
end                                   of the file
```

A `trusted` function has no blocks: `end` follows its `ret` line. A region without a `region` line, other than `0`, is
**local**. The parameters of a function are different variables, none is a token, and their regions are `0` or have a `region` line. A region is **owned** if it is local or `move`, and **writable** if it is owned or `mut`. A file that does not have
this form, uses something undeclared, or lacks the callee of a call, is rejected.

A variable may be assigned several times. There is no phi: the exporter splits critical edges, and writes `copy` at the
end of the predecessors, through temporaries where assignments are parallel.

## Meaning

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
| `global D NAME` | `D` is the shared object with this name: a constant global, or a literal. It is the same one in all functions and tasks. `NAME` has no spaces |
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
| `release ID V...` | release any of the objects reachable from `V...` along objects that are not shared, and start their finalizers. `ID` is the number of the hint, or 0 for `drop!` |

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
since the collector may find both to be garbage. The reader computes this from the calls.

**Exceptions.** Any operation may throw instead of having its effect; a `call` may also throw after any part of it. Frames
are popped up to the first one that is in a block with a `handler`, which continues there with no preserve region open.
If there is none, then the task has failed. An exception carries nothing, as no operation can read it.

**Trusted functions** behave like some execution of the most general body for their signature: a loop of any `load`, `copy`,
`alloc`, `read` in the regions of the parameters, in region 0 and in a local one, `global` for any global, `store` and `write` in
the writable ones, `release` of the owned ones,
`pacc` in the declared `N` bytes, ending with a `ret` that fits, or `throw`. Pointers are not used after a `store` or
`release` in their region. The reader writes this body into the program, and the checker checks it like any other, so it needs
no case of its own in the proof. It is quiet: a function that blocks, sends something to another task, or stores a reference
in a synchronized object cannot be trusted. The operations exist for that.

**Errors.** Execution goes wrong if

* an operation accesses an object that is collected, or one that is released, unless it is a finalizer's own argument;
* two tasks are about to access the same object that is not shared, and at least one of them to write it;
* `pacc` leaves the valid bytes;
* `pacc … w` writes a shared object.

`release` of an object that is released already counts as an access, so it does not happen either, although the runtime would
ignore it.

## Checks

`ρ(V)` is the region of `V`. All operands must be in `U`, and all of `U` is declared. Tokens are only operands of `ptr` and `unpres`, and pointers only of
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
| `global D NAME` | `ρ(D) = 0` | |
| `call D F V...` | see below | see below |
| `spawn D F V...` | like `call`; all regions of parameters of `F` are `move`, or `0`; no parameter is a pointer; `ρ(D)` is not `0` or `fin` | like `call` |
| `join D V` | `ρ(V)` is not `0` or `fin`, and `ρ(D)` is `ρ(V)` or `0` | |
| `send V X` | `ρ(V) = 0`; `ρ(X)` is owned or `0` | kill `ρ(X)`, unless it is `0` |
| `recv D V` | `ρ(V) = 0`; `ρ(D)` is not `fin` | |
| `pres K V` | `ρ(K) = ρ(V)`, not `fin` | remove the pointers of `K` |
| `ptr D K` | `D` is declared with token `K`, `ρ(D) = ρ(K)` | |
| `pacc P OFF LEN m` | `OFF + LEN ≤ N`; for `w`, `ρ(P)` is writable | |
| `unpres K` | `K` need not be in `U` | remove `K` and its pointers |
| `fin V F` | `ρ(V)` writable; `F` is quiet and has one parameter, in a `fin` region, and `ret none` | |
| `release ID V...` | each `ρ(V)` is owned | kill each `ρ(V)` |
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

**Functions.** `in` of block 1 is the set of parameters. Different `region` lines are different regions, and none is `0`.
A `trusted` function has no `fin` region. Parameters of the entry point are not pointers.

## Theorem

`check P = true → Safe P` (`check_sound` in `proof/borrowck/Borrowck/Soundness.lean`): no execution of `P` that starts from arguments that satisfy the signature of the entry point
goes wrong, for any schedule and collector as above. The arguments of the entry point satisfy it if they are in
separate, live, unreleased regions that no other task uses.

The proof needs a ghost assignment of objects to *instances* of regions. Kill abandons the instance, so that a loop gets a
new one in each iteration, and `call`, `join`, `recv` and `ret new` merge or hand over instances. The invariant
(`Borrowck/Ghost.lean`) says in essence:

1. Fields of an object that is not shared lead to its own instance or to shared objects.
2. Each instance belongs to exactly one frame, queue or task result, or is abandoned. A callee with a `borrow` or `mut` region
   uses the instance of a suspended caller in the same task.
3. A usable variable refers to its frame's instance for that region, or to shared objects.
4. In one frame, two regions have the same instance only if both are `borrow` parameters.
5. Only abandoned instances have released objects.
6. The object of a usable pointer is reachable from its open token through one instance.
7. An object whose finalizers were started is unreachable for all others, forever, or in an abandoned instance.

## Stages

`stage typed` describes the program before inlining, with the hints. It decides whether a program is accepted.
`stage optimized` describes one function as it is compiled, and decides only whether its hints stay there. The contract
says how they are connected. Such a file has this function as entry, and all callees as `trusted` with their signature
from the typed stage. Its own `borrow` parameters become `mut`, because statements that are not understood are written as a
`call` of a trusted function that has all its operands, and its result, in one `mut` region.

## Optional extensions

They are not part of the format until both the exporter and the proof have them. A reader rejects them as unknown lines.

* `par D F V... & D F V... ...`: run several calls in parallel, and continue when all have ended, also after an exception. Rule 4
  applies across all of them. This is how `@threads` and scoped tasks can borrow.
* `pacc` with a bound that is only known at run time, justified by a dominating comparison with the length.

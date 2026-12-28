# Julia SSA-form IR

Julia uses a static single assignment intermediate representation ([SSA IR](https://en.wikipedia.org/wiki/Static_single-assignment_form)) to perform optimization.
This IR is different from LLVM IR, and unique to Julia.
It allows for Julia specific optimizations.

1. Basic blocks (regions with no control flow) are explicitly annotated.
2. if/else and loops are turned into `goto` statements.
3. lines with multiple operations are split into multiple lines by introducing variables.

For example the following Julia code:
```julia
function foo(x)
    y = sin(x)
    if x > 5.0
        y = y + cos(x)
    end
    return exp(2) + y
end
```
when called with a `Float64` argument is translated into:

```julia
using InteractiveUtils
@code_typed foo(1.0)
```

```llvm
CodeInfo(
1 ─ %1 = invoke Main.sin(x::Float64)::Float64
│   %2 = Base.lt_float(5.0, x)::Bool
└──      goto #3 if not %2
2 ─ %4 = invoke Main.cos(x::Float64)::Float64
└── %5 = Base.add_float(%1, %4)::Float64
3 ┄ %6 = φ (#2 => %5, #1 => %1)::Float64
│   %7 = Base.add_float(7.38905609893065, %6)::Float64
└──      return %7
) => Float64
```

In this example, we can see all of these changes.
1. The first basic block is everything in
```llvm
1 ─ %1 = invoke Main.sin(x::Float64)::Float64
│   %2 = Base.lt_float(5.0, x)::Bool
└──      goto #3 if not %2
```
2. The `if` statement is translated into `goto #3 if not %2` which goes to the 3rd basic block if `x>5` isn't met and otherwise goes to the second basic block.
3. `%2` is an SSA value introduced to represent `x > 5`.

## [Printing IR in an explicit format](@id ssair-explicit-format)

By default, `CodeInfo`, `IRCode` and `IncrementalCompact` are printed for a human looking at a terminal:
the extent of basic blocks is drawn on the left, unused statements are not numbered, and some information is only
conveyed by color. Scripts and language models can easily misread that output. For these, set the
`:irformat => :explicit` `IOContext` property, which spells out everything as plain text:

```julia
show(IOContext(stdout, :irformat => :explicit), @code_typed foo(1.0))
```

```
CodeInfo(
parent: MethodInstance for foo(::Float64)
_1 arg "#self#" :: Core.Const(Main.foo)
_2 arg "x" :: Float64
return :: Float64
#1: preds=[entry] succs=[#3, #2]
  %1 :: Float64 = invoke Main.sin(_2) ; sig=Tuple{typeof(sin), Float64}
  %2 :: Bool = intrinsic Base.lt_float(5.0, _2)
  %3 = goto #3 if not %2 else #2
#2: preds=[#1] succs=[#3]
  %4 :: Float64 = invoke Main.cos(_2) ; sig=Tuple{typeof(cos), Float64}
  %5 :: Float64 = intrinsic Base.add_float(%1, %4)
#3: preds=[#1, #2] succs=[]
  %6 :: Float64 = phi(#2 => %5, #1 => %1)
  %7 :: Float64 = intrinsic Base.add_float(7.38905609893065, %6)
  %8 = return %7
) => Float64
```

`code_warntype(IOContext(stdout, :irformat => :explicit), foo, (Float64,))` uses the same format. To use it for all
output of a session, set `Base.IRShow.default_irformat[] = :explicit`. The format that is shown above, and used unless
set otherwise, is called `:pretty`. Use the `:irformat => :pretty` property to select it for some of the output of such a
session. In contrast, `:irformat => :default` refers to the format that is set for the session.

The format is not stable across Julia versions. It is structured as follows:

- `%n` always refers to a statement, `#n` to a basic block, and `_n` to an argument or a local variable (slot).
  The variables are listed at the top, with their name and, if known, their type.
- Each basic block starts with a line that lists its predecessors and successors. The predecessor `entry` is the
  entry of the function, and `exception` the virtual edge from outside of the function to a catch block.
- Each statement takes up exactly one line of the form `%n :: type = statement ; note ; note`. All statements are
  numbered. The type is left out if there is none, i.e. before inference and for statements without a value.
- Calls are always written in the form `f(args...)`, prefixed by what is known about the callee: `intrinsic`,
  `builtin`, `dynamic builtin`, `invoke` (a statically resolved method), `dynamic invoke`, `dynamic` or `unknown`.
  The prefix is `call` if calls have not been resolved yet, i.e. in lowered code and in unoptimized `code_warntype`
  output.
- `assign _n = value` assigns to a variable. Phi, PhiC, Upsilon and Pi nodes are written `phi`, `phic`, `upsilon`
  and `pi`, and any other expression as `Expr(:head, args...)`.
- Constants are written such that their type is clear, e.g. `1` is an `Int` and `Int8(1)` is not. If the way a type
  is shown does not make it clear, or could be mistaken for something else, the output is quoted: `<BigInt "1">`.
  This does not extend to the contents of arrays and structs, which are shown as usual.
- Symbols follow the Julia syntax. In a call, `:x` is a quoted symbol, i.e. a `QuoteNode`, and `var"x"` is a plain
  `Symbol`. Within `Expr(...)`, which is written like a call to its constructor, these are `QuoteNode(:x)` and `:x`.

- An `IncrementalCompact` has two sections, `compacted` and `uncompacted`. These number their statements and basic
  blocks independently, so a reference to a statement in the other section is written as `compacted.%n` or
  `uncompacted.%n`.

The format is meant for debugging the compiler, so it also works for IR that is not valid. Every statement is shown
in any case. Missing statements, types and operands are written `undef`, and a value whose `show` method throws is
replaced by `<showing a T failed: ErrorType>`. An expression that contains itself is cut off with
`<cyclic expression>`. Characters that are not printable are escaped. Long arrays are shortened with `…`, and any
other long value or type is cut off and ends in `<+n characters>`. Set the `:limit => false` property to show them in
full. `ENV` is always shown as `<Base.EnvDict>`, since environment variables often contain secrets. This does not apply
to copies of it, nor to values that show single variables.

The IR of a large function can have thousands of statements. Print it to a file, without source locations unless these
are needed, since they make it several times as long. All notes of a statement are on its line, so the file can be
searched line by line:

```sh
grep '= dynamic' ir.txt                 # calls that are dispatched at run time
grep -E '^  %12 ' ir.txt                # the definition of %12
grep -E '%12([^0-9]|$)' ir.txt          # everything that refers to %12, but not to %123
```

Optimization passes renumber the statements and basic blocks. To see what a pass changed, print the IR before and after it
(see the `optimize_until` keyword argument of `Base.code_ircode`), and leave out the numbers in the comparison:

```sh
diff <(sed -E 's/([%#])[0-9]+/\1/g' before.txt) <(sed -E 's/([%#])[0-9]+/\1/g' after.txt)
```

The following notes may follow a statement:

| Note                              | Meaning                                                                      |
|:--------------------------------- |:---------------------------------------------------------------------------- |
| `unused`                          | No other statement uses the value                                           |
| `type may be widened`             | Inference uses `Any` for the result of a call that is not used. This does not mean that the call is not type-stable. |
| `unreached`                       | Inference found that the statement is never reached, and replaced it by a constant. References in it are written `Core.SSAValue(n)`, since they may be out of date. |
| `never assigned`                  | There is no assignment to the local variable that is ever reached            |
| `unproven=[...]`                  | The effects that the statement is not known to have, e.g. `nothrow` if it may throw, or `all`. Set the `:irflags => true` property to show this and `flags`. A statement without this note has all effects. This only reflects the flags of the statement: `unproven=all` can also mean that the optimizer did not record any effects for it, even if inference knows them. For control flow, only `consistent`, `nothrow` and `noub` are listed, and for `phi` and `pi` all but `nortcall` and `reset_safe`, since the optimizer does not use the other ones. |
| `unrecorded=[...]`                | Effects that are `unproven` for this `invoke`, even though inference found that the called function has them. The optimizer does not make use of these. |
| `flags=[...]`                     | Any other flags of the statement. `marked_unused` is the flag that the optimizer sets on a statement without uses. Unlike the note `unused`, it can be out of date. `undef` if there are no flags at all. |
| `sig=Tuple{...}`                  | The signature that an `invoke` was compiled for                              |
| `loc=f@file:line -> g@file:line`  | The source location, followed by those in functions inlined there. Paths are shortened. A list of the form `file "name" = "path"` at the end contains the whole paths. Use the `:debuginfo => :none` property to omit both. |
| `new=before %n`, `new=after %n`   | A pending node, which has not been compacted into the IR yet                 |
| `invalid=[%n, #n, _n]`            | The statement refers to these, but they do not exist, or the basic blocks do not have that edge. For a basic block, these are edges that the other block does not have. |
| `invalid range=%n:%n`             | The statements of this basic block do not directly follow those of the previous one |
| `outside of any block`            | None of the basic blocks contains the statement                              |
| `unstable`, `small-union`         | Types that `code_warntype` highlights in red and yellow, respectively        |

## Background

Beginning in Julia 0.7, parts of the compiler use a new [SSA-form](https://en.wikipedia.org/wiki/Static_single_assignment_form)
intermediate representation (IR). Historically, the compiler would directly generate LLVM IR from a lowered form of the Julia
AST. This form had most syntactic abstractions removed, but still looked a lot like an abstract syntax tree.
Over time, in order to facilitate optimizations, SSA values were introduced to this IR and the IR was
linearized (i.e. turned into a form where function arguments could only be SSA values or constants). However, non-SSA values
(slots) remained in the IR due to the lack of Phi nodes in the IR (necessary for back-edges and re-merging of
conditional control flow). This negated much of the usefulness of SSA form representation when performing
middle end optimizations. Some heroic effort was put into making these optimizations work without a complete SSA
form representation, but the lack of such a representation ultimately proved prohibitive.
## Categories of IR nodes

The SSA IR representation has four categories of IR nodes: Phi, Pi, PhiC, and Upsilon nodes (the latter two are only used for exception handling).

### Phi nodes and Pi nodes

Phi nodes are part of generic SSA abstraction (see the link above if you're not familiar with
the concept). In the Julia IR, these nodes are represented as:
```
struct PhiNode
    edges::Vector{Int32}
    values::Vector{Any}
end
```
where we ensure that both vectors always have the same length. In the canonical representation (the one
handled by codegen and the interpreter), the edge values indicate come-from statement numbers (i.e.
if edge has an entry of `15`, there must be a `goto`, `gotoifnot` or implicit fall through from
statement `15` that targets this phi node). Values are either SSA values or constants. It is also
possible for a value to be unassigned if the variable was not defined on this path. However, undefinedness
checks get explicitly inserted and represented as booleans after middle end optimizations, so code generators
may assume that any use of a Phi node will have an assigned value in the corresponding slot. It is also legal
for the mapping to be incomplete, i.e. for a Phi node to have missing incoming edges. In that case, it must
be dynamically guaranteed that the corresponding value will not be used.

Note that SSA uses semantically occur after the terminator of the corresponding predecessor ("on the edge").
Consequently, if multiple Phi nodes appear at the start of a basic block, they are run simultaneously.
This means that in the following IR snippet, if we came from block `23`, `%46` will take the value associated to
`%45` _before_ we entered this block.
```julia
%45 = φ (#18 => %23, #23 => %50)
%46 = φ (#18 => 1.0, #23 => %45)
```

PiNodes encode statically proven information that may be implicitly assumed in basic blocks dominated by a given
pi node. They are conceptually equivalent to the technique introduced in the paper
[ABCD: Eliminating Array Bounds Checks on Demand](https://dl.acm.org/citation.cfm?id=358438.349342) or the predicate info nodes in LLVM. To see how they work, consider,
e.g.

```julia
%x::Union{Int, Float64} # %x is some Union{Int, Float64} typed ssa value
if isa(x, Int)
    # use x
else
    # use x
end
```

We can perform predicate insertion and turn this into:

```julia
%x::Union{Int, Float64} # %x is some Union{Int, Float64} typed ssa value
if isa(x, Int)
    %x_int = PiNode(x, Int)
    # use %x_int
else
    %x_float = PiNode(x, Float64)
    # use %x_float
end
```

Pi nodes are generally ignored in the interpreter, since they don't have any effect on the values,
but they may sometimes lead to code generation in the compiler (e.g. to change from an implicitly
union split representation to a plain unboxed representation). The main usefulness of PiNodes stems
from the fact that path conditions of the values can be accumulated simply by def-use chain walking
that is generally done for most optimizations that care about these conditions anyway.

### PhiC nodes and Upsilon nodes

Exception handling complicates the SSA story moderately, because exception handling
introduces additional control flow edges into the IR across which values must be tracked.
One approach to do so, which is followed by LLVM, is to make calls which may throw exceptions
into basic block terminators and add an explicit control flow edge to the catch handler:

```
invoke @function_that_may_throw() to label %regular unwind to %catch

regular:
# Control flow continues here

catch:
# Exceptions go here
```

However, this is problematic in a language like Julia, where at the start of the optimization
pipeline, we do not know which calls throw. We would have to conservatively assume that every
call (which in Julia is every statement) throws. This would have several negative effects.
On the one hand, it would essentially reduce the scope of every basic block to a single call,
defeating the purpose of having operations be performed at the basic block level. On the other
hand, every catch basic block would have `n*m` phi node arguments (`n`, the number of statements
in the critical region, `m` the number of live values through the catch block).

To work around this, we use a combination of `Upsilon` and `PhiC` nodes (the C standing for `catch`,
written `φᶜ` in the IR pretty printer, because unicode subscript c is not available). There are several ways to think of these nodes, but
perhaps the easiest is to think of each `PhiC` as a load from a unique store-many, read-once slot,
with `Upsilon` being the corresponding store operation. The `PhiC` has an operand list of all the
upsilon nodes that store to its implicit slot. The `Upsilon` nodes however, do not record which `PhiC`
node they store to. This is done for more natural integration with the rest of the SSA IR. E.g.
if there are no more uses of a `PhiC` node, it is safe to delete it, and the same is true of an
`Upsilon` node. In most IR passes, `PhiC` nodes can be treated like `Phi` nodes. One can follow
use-def chains through them, and they can be lifted to new `PhiC` nodes and new `Upsilon` nodes (in the
same places as the original `Upsilon` nodes). The result of this scheme is that the number of
`Upsilon` nodes (and `PhiC` arguments) is proportional to the number of assigned values to a particular
variable (before SSA conversion), rather than the number of statements in the critical region.

To see this scheme in action, consider the function

```julia
@noinline opaque() = invokelatest(identity, nothing) # Something opaque
function foo()
    local y
    x = 1
    try
        y = 2
        opaque()
        y = 3
        error()
    catch
    end
    (x, y)
end
```

The corresponding IR (with irrelevant types stripped) is:

```
1 ─       nothing::Nothing
2 ─ %2  = $(Expr(:enter, #4))
3 ─ %3  = ϒ (false)
│   %4  = ϒ (#undef)
│   %5  = ϒ (1)
│   %6  = ϒ (true)
│   %7  = ϒ (2)
│         invoke Main.opaque()
│   %9  = ϒ (true)
│   %10 = ϒ (3)
│         invoke Main.error()::Union{}
└──       $(Expr(:unreachable))::Union{}
4 ┄ %13 = φᶜ (%3, %6, %9)::Bool
│   %14 = φᶜ (%4, %7, %10)::Core.Compiler.MaybeUndef(Int64)
│   %15 = φᶜ (%5)::Core.Const(1)
└──       $(Expr(:leave, Core.SSAValue(2)))
5 ─       $(Expr(:pop_exception, :(%2)))::Any
│         $(Expr(:throw_undef_if_not, :y, :(%13)))::Any
│   %19 = Core.tuple(%15, %14)
└──       return %19
```

Note in particular that every value live into the critical region gets
an upsilon node at the top of the critical region. This is because
catch blocks are considered to have an invisible control flow edge
from outside the function. As a result, no SSA value dominates the
catch blocks, and all incoming values have to come through a `φᶜ` node.

## Main SSA data structure

The main `SSAIR` data structure is worthy of discussion. It draws inspiration from LLVM and Webkit's B3 IR.
The core of the data structure is a flat vector of statements. Each statement is implicitly assigned
an SSA value based on its position in the vector (i.e. the result of the statement at idx 1 can be
accessed using `SSAValue(1)` etc). For each SSA value, we additionally maintain its type. Since, SSA values
are definitionally assigned only once, this type is also the result type of the expression at the corresponding
index. However, while this representation is rather efficient (since the assignments don't need to be explicitly
encoded), it of course carries the drawback that order is semantically significant, so reorderings and insertions
change statement numbers. Additionally, we do not keep use lists (i.e. it is impossible to walk from a def to
all its uses without explicitly computing this map--def lists however are trivial since you can look up the
corresponding statement from the index), so the LLVM-style RAUW (replace-all-uses-with) operation is unavailable.

Instead, we do the following:

- We keep a separate buffer of nodes to insert (including the position to insert them at, the type of the
  corresponding value and the node itself). These nodes are numbered by their occurrence in the insertion
  buffer, allowing their values to be immediately used elsewhere in the IR (i.e. if there are 12 statements in
  the original statement list, the first new statement will be accessible as `SSAValue(13)`).
- RAUW style operations are performed by setting the corresponding statement index to the replacement
  value.
- Statements are erased by setting the corresponding statement to `nothing` (this is essentially just a special-case
  convention of the above).
- If there are any uses of the statement being erased, they will be set to `nothing`.

There is a `compact!` function that compacts the above data structure by performing the insertion of nodes in the appropriate place, trivial copy propagation, and renaming of uses to any changed SSA values. However, the clever part
of this scheme is that this compaction can be done lazily as part of the subsequent pass. Most optimization passes
need to walk over the entire list of statements, performing analysis or modifications along the way. We provide an
`IncrementalCompact` iterator that can be used to iterate over the statement list. It will perform any necessary compaction
and return the new index of the node, as well as the node itself. It is legal at this point to walk def-use chains,
as well as make any modifications or deletions to the IR (insertions are disallowed however).

The idea behind this arrangement is that, since the optimization passes need to touch the corresponding memory anyway
and incur the corresponding memory access penalty, performing the extra housekeeping should have comparatively little
overhead (and save the overhead of maintaining these data structures during IR modification).

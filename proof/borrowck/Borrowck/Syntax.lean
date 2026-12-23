/-!
# Programs

A program is a set of functions. A function body is a control flow graph with one operation per node and
an explicit successor list. The operations are those of the table in `doc/src/devdocs/borrowck.md`.

An allocation *site* is identified with the variable the operation defines (in Julia IR both are the
SSA statement number); a parameter is identified with the pseudo-site "graph of that argument".
Site `0` is reserved: it is the pseudo-loan `EXT`, "not created by this frame, or unknown".
-/
namespace Borrowck

abbrev Var := Nat
abbrev Site := Nat
abbrev Addr := Nat

/-- Finite sets of small naturals, as bit masks. -/
abbrev BitSet := Nat

/-- What the signature (the `@own` annotation, or the inferred summary) says about a parameter.
`:borrow` and `:mut` are `{}`; `:move` and `:static` are `{ esc := true }`. -/
structure ArgSig where
  /-- the callee may let it escape; it is lost to the caller -/
  esc : Bool := false
  /-- the result may alias, or contain references into, the graph of this argument -/
  ret : Bool := false
  /-- `writes_ext`: the callee may store references that are not fresh into the graph -/
  ext : Bool := false
  /-- the callee may store a buffer that is not fresh into the graph -/
  taint : Bool := false
deriving Repr, DecidableEq, Inhabited

structure Sig where
  args : List ArgSig
  /-- the result is a new, uniquely owned object (its contents are described by the other bits) -/
  fresh : Bool := false
  /-- `ret_ext`: the result may be, or contain, an external object -/
  retExt : Bool := false
  /-- buffers directly referenced by the result may be shared -/
  retTaint : Bool := false
deriving Repr, DecidableEq, Inhabited

inductive Op where
  /-- `dst = alloc(args...)`; `buf` says whether the object is a `Memory` buffer. -/
  | alloc (dst : Var) (buf : Bool) (args : List Var)
  /-- `dst = copy(srcs...)`: Pi node, immutable `new`, `memoryrefnew`, `ifelse`, `gc_preserve_begin`. -/
  | copy (dst : Var) (srcs : List Var)
  | load (dst : Var) (src : Var)
  /-- `store obj val`: `obj.f = val` for some field `f`. -/
  | store (obj : Var) (val : Var)
  /-- `dst = fn(args...)` where `fn` is a function of the program with a signature. -/
  | call (dst : Var) (fn : Nat) (args : List Var)
  /-- `dst =` something the outside world knows: a global, or the result of an unknown call. An unknown
  call is `escape`s of its arguments followed by `extern`. -/
  | extern (dst : Var)
  /-- Direct access to objects; also branch conditions, loads of bits, `gc_preserve_end`. `use []` is a
  no-op and, with its successor list, serves as `goto`. -/
  | use (vs : List Var)
  | escape (v : Var)
  | drop (a : Site) (deep : Bool)
  /-- Parallel assignment, placed on a control flow edge. -/
  | phi (moves : List (Var × List Var))
  | ret (v : Var)
deriving Repr, Inhabited

structure Instr where
  op : Op
  /-- With more than one successor the choice is nondeterministic. -/
  succs : List Nat
deriving Repr, Inhabited

/-- The parameters of a function are the variables `1 .. sig.args.length`. Execution starts at node 0. -/
structure Func where
  sig : Sig
  code : Array Instr
  /-- Type information: variables whose type can directly hold a `Memory`/`MemoryRef`, so that storing
  them may give an object a new directly referenced buffer. -/
  mayBuf : BitSet
deriving Repr, Inhabited

abbrev Program := Array Func

/-- Variables whose value an operation needs (`drop` needs only its owner token). -/
def Op.uses : Op → List Var
  | .alloc _ _ args => args
  | .copy _ srcs => srcs
  | .load _ w => [w]
  | .store w x => [w, x]
  | .call _ _ args => args
  | .extern _ => []
  | .use vs => vs
  | .escape v => [v]
  | .drop _ _ => []
  | .phi ms => ms.flatMap (·.2)
  | .ret v => [v]

def Op.defs : Op → List Var
  | .alloc d _ _ => [d]
  | .copy d _ => [d]
  | .load d _ => [d]
  | .call d _ _ => [d]
  | .extern d => [d]
  | .phi ms => ms.map (·.1)
  | _ => []

end Borrowck

/-!
# Programs

The programs of `Compiler/src/ssair/borrowck_format.md`: a set of functions, each a control flow graph of blocks. Every
variable has a fixed region and kind. Region `0` is "shared".
-/
namespace Borrowck

abbrev Var := Nat
abbrev Reg := Nat
abbrev Addr := Nat

/-- Who a region belongs to. `loc` is a region that contains no parameter. -/
inductive Mode | loc | move | mut | borrow | fin
deriving DecidableEq, Repr, Inhabited

inductive Kind
  /-- references to objects -/
  | obj
  /-- a preserve region (the result of `gc_preserve_begin`) -/
  | tok
  /-- a raw pointer protected by token `k`, or by a caller if `k = 0`, with `n` valid bytes -/
  | ptr (k : Var) (n : Nat)
deriving DecidableEq, Repr, Inhabited

inductive Ret
  /-- no reference -/
  | none
  /-- in a region of its own -/
  | new
  | shared
  /-- in this region of the function -/
  | reg (r : Reg)
deriving DecidableEq, Repr, Inhabited

inductive Op
  | alloc (d : Var) (vs : List Var)
  | copy (d : Var) (vs : List Var)
  | load (d v : Var)
  | store (v x : Var)
  | read (v : Var)
  | write (v : Var)
  | global (d : Var) (g : Nat)
  | call (d : Option Var) (f : Nat) (args : List (Option Var))
  | spawn (d : Var) (f : Nat) (args : List (Option Var))
  | join (d v : Var)
  | send (v x : Var)
  | recv (d v : Var)
  | pres (k v : Var)
  | ptr (d k : Var)
  | pacc (p : Var) (off len : Nat) (w : Bool)
  | unpres (k : Var)
  | fin (v : Var) (f : Nat)
  | release (id : Nat) (vs : List Var)
deriving DecidableEq, Repr, Inhabited

/-- How a block ends. -/
inductive Term
  /-- one of these blocks, nondeterministically -/
  | goto (bs : List Nat)
  | ret (v : Option Var)
  | throw
deriving DecidableEq, Repr, Inhabited

/-- A set of variables, as a bit mask. -/
abbrev VarSet := Nat

structure Block where
  handler : Option Nat := none
  /-- certificate: the usable variables at the start -/
  inn : VarSet := 0
  ops : List Op := []
  term : Term := .throw
deriving Repr, Inhabited

/-- Execution starts at block 0 (block 1 of the text format). -/
structure Func where
  vars : Array (Reg × Kind)
  modes : Array Mode
  params : List (Option Var)
  ret : Ret
  blocks : Array Block
deriving Repr, Inhabited

structure Program where
  funcs : Array Func
  entry : Nat
  /-- certificate: functions that a finalizer may run -/
  quiet : Array Bool
deriving Repr, Inhabited

def Func.reg (F : Func) (v : Var) : Reg := (F.vars[v]?.getD (0, .obj)).1
def Func.kind (F : Func) (v : Var) : Kind := (F.vars[v]?.getD (0, .obj)).2
def Func.mode (F : Func) (r : Reg) : Mode := if r = 0 then .loc else F.modes[r]?.getD .loc
def Func.block (F : Func) (b : Nat) : Block := F.blocks[b]?.getD {}
def Kind.isPtr : Kind → Bool | .ptr _ _ => true | _ => false

/-- The variables that an operation reads. `unpres` does not read its token. -/
def Op.uses : Op → List Var
  | .alloc _ vs | .copy _ vs | .release _ vs => vs
  | .load _ v | .read v | .write v | .join _ v | .recv _ v | .pres _ v | .pacc v _ _ _ | .fin v _ => [v]
  | .ptr _ k => [k]
  | .store v x | .send v x => [v, x]
  | .call _ _ as | .spawn _ _ as => as.filterMap id
  | .global _ _ | .unpres _ => []

/-- The variable that an operation assigns. -/
def Op.dst : Op → Option Var
  | .alloc d _ | .copy d _ | .load d _ | .global d _ | .spawn d _ _ | .join d _ | .recv d _ | .pres d _ | .ptr d _ => some d
  | .call d _ _ => d
  | _ => none

end Borrowck

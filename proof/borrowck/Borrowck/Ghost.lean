import Borrowck.Semantics
import Borrowck.Sets
/-!
# The invariant

The proof runs a program together with ghost state:

* every object belongs to an *instance* of a region, `inst`;
* every region of every frame stands for an instance, `AF.I`, and so does every value in a queue, `Q`. Giving a region away means
  that the frame continues with a new instance, so an instance without a frame or slot is abandoned;
* `M` is a set that contains all roots and no collected object;
* `N false` contains everything that ordinary tasks can still get at, `N true` the same for finalizer tasks. Objects whose
  finalizers were started are in neither. Finalizer tasks cannot take values out of queues, so that `N true` needs
  not be closed under that.

`Inv` says how these fit together. The lemmas in the next files say that small changes of the ghost state preserve it. Each
operation is a sequence of such changes.
-/
namespace Borrowck

/-- An instance: a time stamp, to have new ones, and the region that it was made for. -/
abbrev Inst := Nat × Nat

/-- A frame with its ghost state. -/
structure AF where
  F : Func
  val : Vals
  opn : Var → Bool
  /-- usable variables -/
  U : Var → Prop
  /-- live variables -/
  L : Var → Prop
  I : Reg → Inst
  dst : Option (Option Var)

structure AT where
  stack : List AF := []
  self : Option Addr := none
  more : List Nat := []
  handle : Option Addr := none

structure AS where
  heap : Heap
  hn : Addr
  glob : List (List Addr)
  tasks : Nat → AT
  tn : Nat
  inst : Addr → Inst
  Q : Addr → Nat → Inst
  next : Nat
  M : Addr → Prop
  N : Bool → Addr → Prop

abbrev AS.sh (A : AS) (a : Addr) : Prop := (A.heap a).shared = true
/-- Slot `i` of `c` holds a value. -/
def AS.Full (A : AS) (c : Addr) (i : Nat) : Prop := ∃ S, Slot A.heap c i S
abbrev AF.fin (af : AF) (v : Var) : Prop := af.F.inFin v = true
abbrev AF.isPtr (af : AF) (v : Var) : Prop := af.F.isPtr v = true

/-- The value `a` of `v` fits to the region of `v`. -/
structure Typed (A : AS) (slf : Option Addr) (af : AF) (v : Var) (a : Addr) : Prop where
  zero : af.F.reg v = 0 → A.sh a
  self : af.fin v → A.sh a ∨ slf = some a
  inst : af.F.reg v ≠ 0 → ¬ af.fin v → A.sh a ∨ A.inst a = af.I (af.F.reg v)
  ptr : af.isPtr v → ¬ af.fin v ∧ (af.F.writable (af.F.reg v) = true → ¬ A.sh a)

/-- `o` is in an open preserve region `K` of the frame, or a field of such an object refers to it. -/
def Prot (A : AS) (af : AF) (K : Var) (o : Addr) : Prop :=
  af.opn K = true ∧ ∃ k, k ∈ af.val K ∧ (k = o ∨ (¬ A.sh k ∧ ¬ A.sh o ∧ Field A.heap k o))

/-- What makes a pointer `v` to `a` valid; `bl` are the frames below. -/
def PtrOk (A : AS) (bl : List AF) (af : AF) (v : Var) (a : Addr) : Prop :=
  ∀ K n, af.F.kind v = .ptr K n →
    n ≤ (A.heap a).size ∧ ((K ≠ 0 ∧ Prot A af K a) ∨ ∃ lo, lo ∈ bl ∧ ∃ K', Prot A lo K' a)

structure FrameOk (A : AS) (slf : Option Addr) (bl : List AF) (af : AF) : Prop where
  al : ∀ v a, a ∈ af.val v → a < A.hn
  lu : ∀ v, af.L v → af.U v
  ty : ∀ v a, af.U v → a ∈ af.val v → Typed A slf af v a
  pt : ∀ v a, af.U v → a ∈ af.val v → PtrOk A bl af v a
  tok : ∀ k, af.opn k = true → af.F.kind k = .tok
  ot : ∀ k, af.U k → af.F.kind k = .tok → af.opn k = true
  inj : ∀ r r', r ≠ r' → af.I r = af.I r' → af.F.mode r = .borrow ∧ af.F.mode r' = .borrow
  st : ∀ r, (af.I r).1 < A.next
  lm : ∀ v a, af.L v → ¬ af.isPtr v → a ∈ af.val v → A.M a
  om : ∀ k a, af.opn k = true → a ∈ af.val k → A.M a
  ln : ∀ v a, af.L v → (af.fin v → A.sh a) → a ∈ af.val v → A.N slf.isSome a

/-- What the frame `lo` below lends to `up`: `up` cannot give it away, and if it can write to it, then `lo` has no usable
pointer into it. -/
def Sep (up lo : AF) : Prop :=
  ∀ r' r, up.I r' = lo.I r →
    up.F.mode r' = .borrow ∨ (up.F.mode r' = .mut ∧ ∀ p, lo.U p → lo.isPtr p → lo.F.reg p ≠ r)

/-- A result of `up` fits to the instance `J` of the frame that waits for it. -/
def RetLink (up : AF) (bl : List AF) (J : Inst) : Prop :=
  match up.F.ret with
  | .none => False
  | .new | .shared => True
  | .reg R => up.F.owned R = true ∨ up.I R = J ∨ ∀ lo, lo ∈ bl → ∀ r, up.I R ≠ lo.I r

def Link (up : AF) : List AF → Prop
  | [] => True
  | lo :: bl => ∃ d, lo.dst = some d ∧ ∀ v, d = some v →
      dstObj lo.F v = true ∧ (lo.F.reg v = 0 ∧ up.F.ret ≠ .none ∨ RetLink up (lo :: bl) (lo.I (lo.F.reg v)))

def StackOk (A : AS) (slf : Option Addr) : List AF → Prop
  | [] => True
  | af :: bl => FrameOk A slf bl af ∧ (∀ lo, lo ∈ bl → Sep af lo) ∧ Link af bl ∧ StackOk A slf bl

structure Inv (P : Program) (A : AS) : Prop where
  tk : ∀ t, StackOk A (A.tasks t).self (A.tasks t).stack
  emp : ∀ t, A.tn ≤ t → A.tasks t = {}
  /- instances have one owner -/
  x1 : ∀ t t' af af' r r', t ≠ t' → af ∈ (A.tasks t).stack → af' ∈ (A.tasks t').stack → af.I r ≠ af'.I r'
  x2 : ∀ t af r c i, af ∈ (A.tasks t).stack → A.Full c i → af.I r ≠ A.Q c i
  x3 : ∀ c i c' i', A.Full c i → A.Full c' i' → A.Q c i = A.Q c' i' → c = c' ∧ i = i'
  /- references -/
  e1 : ∀ a b, Edge A.heap a b → b < A.hn
  e2 : ∀ a b, A.sh a → Edge1 A.heap a b → A.sh b
  e3 : ∀ a b, ¬ A.sh a → Edge1 A.heap a b → A.sh b ∨ A.inst b = A.inst a
  e4 : ∀ c i S b, Slot A.heap c i S → b ∈ S → A.sh b ∨ A.inst b = A.Q c i
  s1 : ∀ a, (A.inst a).1 < A.next
  s2 : ∀ c i, (A.Q c i).1 < A.next
  un : ∀ a, A.hn ≤ a → A.heap a = {}
  /- released objects are in abandoned instances -/
  rl : ∀ a, (A.heap a).released = true → ¬ A.sh a ∧ (∀ t af r, af ∈ (A.tasks t).stack → A.inst a ≠ af.I r) ∧
    ∀ c i, A.Full c i → A.inst a ≠ A.Q c i
  fn : ∀ a f, f ∈ (A.heap a).fins → ¬ A.sh a ∧ isFinalizer P f = true
  fm : ∀ t f, f ∈ (A.tasks t).more → isFinalizer P f = true
  gl : ∀ l a, l ∈ A.glob → a ∈ l → a < A.hn ∧ A.sh a ∧ A.M a ∧ A.N false a
  /- the collector -/
  m1 : ∀ a b, A.M a → Edge A.heap a b → A.M b
  m2 : ∀ a, (A.heap a).fins ≠ [] → A.M a
  m3 : ∀ t a, (A.tasks t).self = some a → (A.tasks t).more ≠ [] → A.M a
  m4 : ∀ a, A.M a → (A.heap a).collected = false
  /- finalizers -/
  n1 : ∀ k a b, A.N k a → Edge1 A.heap a b → A.N k b
  n2 : ∀ c i S b, A.N false c → Slot A.heap c i S → b ∈ S → A.N false b
  n3 : ∀ a, A.sh a → A.N true a
  n4 : ∀ t a k, (A.tasks t).self = some a → ¬ A.N k a
  n5 : ∀ t a, (A.tasks t).handle = some a → ¬ A.N true a ∧ ¬ A.sh a ∧ a < A.hn
  hs : ∀ t a, (A.tasks t).handle = some a → (A.tasks t).self = none
  sf : ∀ t a, (A.tasks t).self = some a → ¬ A.sh a ∧ (A.heap a).fins = [] ∧ a < A.hn
  su : ∀ t t' a, (A.tasks t).self = some a → (A.tasks t').self = some a → t = t'

/-- No frame or slot has instance `J`. -/
structure Unheld (A : AS) (J : Inst) : Prop where
  fr : ∀ t af r, af ∈ (A.tasks t).stack → af.I r ≠ J
  sl : ∀ c i, A.Full c i → A.Q c i ≠ J

/-- And no object of it was released, so that it can be given to somebody. -/
structure Free (A : AS) (J : Inst) extends Unheld A J : Prop where
  rl : ∀ a, (A.heap a).released = true → A.inst a ≠ J
  st : J.1 < A.next

end Borrowck

import Borrowck.Syntax
/-!
# Small-step semantics

A state is a heap and any number of tasks, each with a stack of frames. Any task may make the next step. Between any
two steps, the collector may mark an object as collected, or start its finalizers, if the object is not in some set
that contains the roots and is closed under references. Marked objects keep their contents and are never reused, so that
every access through a dangling reference is seen as an error.

`Conf.err` is entered when an operation that is about to run would do something that is not memory safe. No rule for
the operations checks that they are safe; ruling errors out is what the checker is for.

Where a rule lets an operation choose, it allows at least what the format document describes, so that the theorem holds for
all of that.
-/
namespace Borrowck

structure Obj where
  /-- immutable or synchronized -/
  shared : Bool := false
  /-- the memory was reclaimed by the collector -/
  collected : Bool := false
  /-- the buffer was released by a hint, or `drop!`, or finalized because of that -/
  released : Bool := false
  /-- valid bytes -/
  size : Nat := 0
  /-- the references in each field -/
  fields : List (List Addr) := []
  /-- the result of the task, if this is a handle -/
  res : List Addr := []
  done : Bool := false
  /-- values that were sent to this object and not yet received; a received value leaves `none` -/
  slots : List (Option (List Addr)) := []
  /-- registered finalizers -/
  fins : List Nat := []
deriving Repr, Inhabited

abbrev Heap := Addr → Obj
abbrev Vals := Var → List Addr

def upd {α} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

structure Frame where
  fn : Nat
  F : Func
  /-- handler of the current block, and what remains of the block -/
  h : Option Nat
  rest : List Op
  term : Term
  val : Vals
  /-- preserve regions that are open -/
  opn : Var → Bool
  /-- `some d` while the frame waits for a call whose result goes to `d` -/
  susp : Option (Option Var)

/-- `stack` has the running frame first. -/
structure Task where
  stack : List Frame := []
  /-- the object that this task finalizes -/
  self : Option Addr := none
  /-- further finalizers of `self` -/
  more : List Nat := []
  /-- where the result goes -/
  handle : Option Addr := none

/-- Addresses from `hn` and tasks from `tn` are not used yet. -/
structure State where
  heap : Heap
  hn : Addr
  tasks : Nat → Task
  tn : Nat
  /-- the values of global constants -/
  glob : List (List Addr)

/-! ## References and the collector -/

/-- A field of `a` refers to `b`. -/
def Field (h : Heap) (a b : Addr) : Prop := ∃ l, l ∈ (h a).fields ∧ b ∈ l
/-- A field or the result of `a` refers to `b`. -/
def Edge1 (h : Heap) (a b : Addr) : Prop := Field h a b ∨ b ∈ (h a).res
/-- A value `S` waits in slot `i` of `c`. -/
def Slot (h : Heap) (c : Addr) (i : Nat) (S : List Addr) : Prop := (h c).slots[i]? = some (some S)
/-- All references of `a`. -/
def Edge (h : Heap) (a b : Addr) : Prop := Edge1 h a b ∨ ∃ i S, Slot h a i S ∧ b ∈ S

/-- `v` may be read before it is assigned, when `ops` and then `t` remain of a block with handler `h`. Every operation may
throw. -/
inductive LiveAt (F : Func) : Option Nat → List Op → Term → Var → Prop
  | use {h op ops t v} : v ∈ op.uses → LiveAt F h (op :: ops) t v
  | skip {h op ops t v} : op.dst ≠ some v → LiveAt F h ops t v → LiveAt F h (op :: ops) t v
  | opThrows {H op ops t v} :
      LiveAt F (F.block H).handler (F.block H).ops (F.block H).term v → LiveAt F (some H) (op :: ops) t v
  | goto {h bs b v} :
      b ∈ bs → LiveAt F (F.block b).handler (F.block b).ops (F.block b).term v → LiveAt F h [] (.goto bs) v
  | ret {h v} : LiveAt F h [] (.ret (some v)) v
  | throw {H v} :
      LiveAt F (F.block H).handler (F.block H).ops (F.block H).term v → LiveAt F (some H) [] .throw v

def LiveB (F : Func) (b : Nat) (v : Var) : Prop := LiveAt F (F.block b).handler (F.block b).ops (F.block b).term v

/-- `v` is live in the frame. A waiting frame continues after the call, or in its handler. -/
def Live (fr : Frame) (v : Var) : Prop :=
  match fr.susp with
  | none => LiveAt fr.F fr.h fr.rest fr.term v
  | some d => (d ≠ some v ∧ LiveAt fr.F fr.h fr.rest fr.term v) ∨ ∃ H, fr.h = some H ∧ LiveB fr.F H v

/-- `M` contains what the collector starts from: live variables (but not raw pointers) and open preserve regions of all
frames, globals, and objects that have to be passed to further finalizers. -/
structure Rooted (s : State) (M : Addr → Prop) : Prop where
  live : ∀ t fr v a, fr ∈ (s.tasks t).stack → Live fr v → (fr.F.kind v).isPtr = false → a ∈ fr.val v → M a
  opn : ∀ t fr k a, fr ∈ (s.tasks t).stack → fr.opn k = true → a ∈ fr.val k → M a
  glob : ∀ l a, l ∈ s.glob → a ∈ l → M a
  more : ∀ t a, (s.tasks t).self = some a → (s.tasks t).more ≠ [] → M a

/-- `M` is a possible result of marking. The smallest such set is what is reachable from the roots. -/
structure Marked (s : State) (M : Addr → Prop) extends Rooted s M : Prop where
  closed : ∀ a b, M a → Edge s.heap a b → M b

/-- Reachable from `S` without passing through a shared object, or being one. -/
inductive Owned (h : Heap) (S : Addr → Prop) : Addr → Prop
  | base {a} : S a → (h a).shared = false → Owned h S a
  | step {a b} : Owned h S a → Edge1 h a b → (h b).shared = false → Owned h S b

/-! ## Operations -/

/-- What an operation works on. -/
structure LS where
  heap : Heap
  hn : Addr
  val : Vals
  opn : Var → Bool

/-- Variables of region 0 only hold shared objects: their static types guarantee it. -/
def Fil (F : Func) (d : Var) (h : Heap) (rs : List Addr) : Prop := F.reg d = 0 → ∀ a, a ∈ rs → (h a).shared = true

def LS.set (s : LS) (d : Var) (rs : List Addr) : LS := { s with val := upd s.val d rs }

/-- Execution of one operation other than `call` and `spawn`. -/
inductive Exec (gl : List (List Addr)) (F : Func) : Op → LS → LS → Prop
  | alloc {s d vs fields size} :
      (∀ l, l ∈ fields → ∀ a, a ∈ l → ∃ v, v ∈ vs ∧ a ∈ s.val v) →
      Exec gl F (.alloc d vs) s
        { s with
          heap := upd s.heap s.hn { shared := F.reg d == 0, size, fields }
          hn := s.hn + 1
          val := upd s.val d [s.hn] }
  | copy {s d vs rs} : (∀ a, a ∈ rs → ∃ v, v ∈ vs ∧ a ∈ s.val v) → Fil F d s.heap rs → Exec gl F (.copy d vs) s (s.set d rs)
  | load {s d v rs} :
      (∀ a, a ∈ rs → a ∈ s.val v ∨ ∃ o, o ∈ s.val v ∧ Field s.heap o a) → Fil F d s.heap rs →
      Exec gl F (.load d v) s (s.set d rs)
  /-- Overwrite a field. In region 0 this is an atomic store into a synchronized object. -/
  | store {s v x o f rs} :
      o ∈ s.val v → (s.heap o).shared = (F.reg v == 0) → (∀ a, a ∈ rs → a ∈ s.val x) →
      Exec gl F (.store v x) s
        { s with heap := upd s.heap o { s.heap o with fields := (s.heap o).fields.set f rs } }
  | storeNone {s v x} : Exec gl F (.store v x) s s
  | read {s v} : Exec gl F (.read v) s s
  | write {s v} : Exec gl F (.write v) s s
  | global {s d g} : Exec gl F (.global d g) s (s.set d (gl[g]?.getD []))
  | join {s d v h rs} :
      h ∈ s.val v → (s.heap h).done = true → (∀ a, a ∈ rs → a ∈ (s.heap h).res) → Fil F d s.heap rs →
      Exec gl F (.join d v) s (s.set d rs)
  | send {s v x c rs} :
      c ∈ s.val v → (s.heap c).shared = true → (∀ a, a ∈ rs → a ∈ s.val x) →
      Exec gl F (.send v x) s
        { s with heap := upd s.heap c { s.heap c with slots := (s.heap c).slots ++ [some rs] } }
  | recv {s d v c i S rs} :
      c ∈ s.val v → (s.heap c).shared = true → Slot s.heap c i S → (∀ a, a ∈ rs → a ∈ S) → Fil F d s.heap rs →
      Exec gl F (.recv d v) s
        { s with
          heap := upd s.heap c { s.heap c with slots := (s.heap c).slots.set i none }
          val := upd s.val d rs }
  | pres {s k v} : Exec gl F (.pres k v) s { s with val := upd s.val k (s.val v), opn := upd s.opn k true }
  /-- A pointer into an object that is preserved, or that a field of one that is not shared refers to. The static type
  says whether the object is shared. -/
  | ptr {s d k o a} :
      o ∈ s.val k → (a = o ∨ ((s.heap o).shared = false ∧ Field s.heap o a)) → (s.heap a).shared = (F.reg d == 0) →
      (∀ k' n, F.kind d = .ptr k' n → n ≤ (s.heap a).size) →
      Exec gl F (.ptr d k) s (s.set d [a])
  | pacc {s p off len w} : Exec gl F (.pacc p off len w) s s
  | unpres {s k} : Exec gl F (.unpres k) s { s with opn := upd s.opn k false }
  | fin {s v f o} :
      o ∈ s.val v → (s.heap o).shared = false →
      Exec gl F (.fin v f) s { s with heap := upd s.heap o { s.heap o with fins := f :: (s.heap o).fins } }
  | finNone {s v f} : Exec gl F (.fin v f) s s
  /-- Release any of the objects that the values own. Their finalizers may start from now on (`Step.finRel`). -/
  | release {s id vs} {S : List Addr} :
      (∀ a, a ∈ S → Owned s.heap (fun a => ∃ v, v ∈ vs ∧ a ∈ s.val v) a) →
      Exec gl F (.release id vs) s
        { s with heap := fun a => if a ∈ S then { s.heap a with released := true } else s.heap a }

/-- The operation accesses object `a`; `w` says whether it is a write. Writes of shared objects do not exist, except
through pointers, and atomic stores count as reads because they cannot race. -/
inductive Touch (F : Func) (s : LS) : Op → Addr → Bool → Prop
  | load {d v a} : a ∈ s.val v → Touch F s (.load d v) a false
  | read {v a} : a ∈ s.val v → Touch F s (.read v) a false
  | write {v a} : a ∈ s.val v → (s.heap a).shared = false → Touch F s (.write v) a true
  | store {v x a} : a ∈ s.val v → (s.heap a).shared = false → Touch F s (.store v x) a true
  | storeAtomic {v x a} : a ∈ s.val v → (s.heap a).shared = true → Touch F s (.store v x) a false
  | join {d v a} : a ∈ s.val v → Touch F s (.join d v) a false
  | send {v x a} : a ∈ s.val v → Touch F s (.send v x) a false
  | recv {d v a} : a ∈ s.val v → Touch F s (.recv d v) a false
  | ptr {d k a} : a ∈ s.val k → Touch F s (.ptr d k) a false
  | pacc {p off len w a} : a ∈ s.val p → Touch F s (.pacc p off len w) a w
  | fin {v f a} : a ∈ s.val v → (s.heap a).shared = false → Touch F s (.fin v f) a true
  | release {id vs a} : Owned s.heap (fun a => ∃ v, v ∈ vs ∧ a ∈ s.val v) a → Touch F s (.release id vs) a true

/-! ## Steps -/

/-- The variables of a new frame: each parameter gets the value of its argument. -/
def bind : List (Option Var) → List (Option Var) → Vals → Vals
  | some p :: ps, some a :: as, val => upd (bind ps as val) p (val a)
  | _ :: ps, _ :: as, val => bind ps as val
  | _, _, _ => fun _ => []

def Frame.start (fn : Nat) (F : Func) (val : Vals) : Frame :=
  { fn, F, h := (F.block 0).handler, rest := (F.block 0).ops, term := (F.block 0).term, val, opn := fun _ => false, susp := none }

/-- The argument of a finalizer. -/
def finArg (G : Func) (o : Addr) : Vals := match G.params with
  | some p :: _ => upd (fun _ => []) p [o]
  | _ => fun _ => []

def Frame.goto (fr : Frame) (b : Nat) : Frame :=
  { fr with h := (fr.F.block b).handler, rest := (fr.F.block b).ops, term := (fr.F.block b).term, susp := none }

/-- An exception ends all frames up to the first that is in a block with a handler, and leaves its preserve regions. -/
def unwind : List Frame → List Frame
  | [] => []
  | fr :: below => match fr.h with
    | some H => { fr.goto H with opn := fun _ => false } :: below
    | none => unwind below

def Frame.ls (fr : Frame) (s : State) : LS := ⟨s.heap, s.hn, fr.val, fr.opn⟩

/-- The references in a returned value. -/
def optVal (val : Vals) : Option Var → List Addr
  | some v => val v
  | none => []

def setOpt (val : Vals) : Option Var → List Addr → Vals
  | some d, rs => upd val d rs
  | none, _ => val

inductive ErrKind
  /-- access to an object that was collected -/
  | collected
  /-- access to, or another release of, an object that was released -/
  | released
  /-- two tasks access an object at the same time, and one writes -/
  | race
  /-- access outside of the valid bytes -/
  | bounds
  /-- a write to a shared object -/
  | sharedWrite
deriving DecidableEq, Repr

inductive Conf
  | ok (s : State)
  | err (e : ErrKind)

def State.setTask (s : State) (t : Nat) (T : Task) : State := { s with tasks := upd s.tasks t T }

/-- Task `t` is about to execute `op`. -/
def State.at (s : State) (t : Nat) (fr : Frame) (op : Op) : Prop :=
  ∃ below rest, (s.tasks t).stack = fr :: below ∧ fr.rest = op :: rest

inductive Step (P : Program) : Conf → Conf → Prop
  | op {s t fr below op rest l} :
      (s.tasks t).stack = fr :: below → fr.rest = op :: rest → Exec s.glob fr.F op (fr.ls s) l →
      Step P (.ok s) (.ok { s with
        heap := l.heap
        hn := l.hn
        tasks := upd s.tasks t { s.tasks t with stack := { fr with rest, val := l.val, opn := l.opn } :: below } })
  | call {s t fr below d f as rest G} :
      (s.tasks t).stack = fr :: below → fr.rest = .call d f as :: rest → P.funcs[f]? = some G →
      Step P (.ok s) (.ok (s.setTask t { s.tasks t with
        stack := Frame.start f G (bind G.params as fr.val) :: { fr with rest, susp := some d } :: below }))
  /-- The handle is a new object, and the new task gets the number `tn`. -/
  | spawn {s t fr below d f as rest G} :
      (s.tasks t).stack = fr :: below → fr.rest = .spawn d f as :: rest → P.funcs[f]? = some G →
      Step P (.ok s) (.ok { s with
        heap := upd s.heap s.hn {}
        hn := s.hn + 1
        tn := s.tn + 1
        tasks := upd (upd s.tasks t { s.tasks t with stack := { fr with rest, val := upd fr.val d [s.hn] } :: below })
          s.tn { stack := [Frame.start f G (bind G.params as fr.val)], handle := some s.hn } })
  | goto {s t fr below bs b} :
      (s.tasks t).stack = fr :: below → fr.rest = [] → fr.term = .goto bs → b ∈ bs →
      Step P (.ok s) (.ok (s.setTask t { s.tasks t with stack := fr.goto b :: below }))
  | ret {s t fr lo below v d rs} :
      (s.tasks t).stack = fr :: lo :: below → fr.rest = [] → fr.term = .ret v → lo.susp = some d →
      (∀ a, a ∈ rs → a ∈ optVal fr.val v) → (∀ d', d = some d' → Fil lo.F d' s.heap rs) →
      Step P (.ok s) (.ok (s.setTask t { s.tasks t with stack := { lo with val := setOpt lo.val d rs, susp := none } :: below }))
  /-- The last frame of a task returns. The result becomes available through the handle, if there is one. -/
  | finish {s t fr v rs} :
      (s.tasks t).stack = [fr] → fr.rest = [] → fr.term = .ret v → (∀ a, a ∈ rs → a ∈ optVal fr.val v) →
      Step P (.ok s) (.ok { s with
        heap := match (s.tasks t).handle with
          | some h => upd s.heap h { s.heap h with res := rs, done := true }
          | none => s.heap
        tasks := upd s.tasks t { s.tasks t with stack := [] } })
  /-- Any operation may throw. -/
  | throw {s t fr below} :
      (s.tasks t).stack = fr :: below → (fr.rest = [] → fr.term = .throw) →
      Step P (.ok s) (.ok (s.setTask t { s.tasks t with stack := unwind (fr :: below) }))
  /-- The collector takes an object that is not even reachable from one that still has finalizers. -/
  | collect {s M a} :
      Marked s M → (∀ o, (s.heap o).fins ≠ [] → M o) → ¬ M a → a < s.hn →
      Step P (.ok s) (.ok { s with heap := upd s.heap a { s.heap a with collected := true } })
  /-- The collector starts the finalizers of an object that is not reachable. They run one after the other in a new task. -/
  | finGC {s M o} :
      Marked s M → ¬ M o → (s.heap o).fins ≠ [] →
      Step P (.ok s) (.ok { s with
        heap := upd s.heap o { s.heap o with fins := [] }
        tn := s.tn + 1
        tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } })
  /-- The finalizers of an object that was released start. -/
  | finRel {s o} :
      (s.heap o).released = true → (s.heap o).fins ≠ [] →
      Step P (.ok s) (.ok { s with
        heap := upd s.heap o { s.heap o with fins := [] }
        tn := s.tn + 1
        tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } })
  /-- The next finalizer of a finalizer task. -/
  | finNext {s t o f fs G} :
      (s.tasks t).stack = [] → (s.tasks t).self = some o → (s.tasks t).more = f :: fs → P.funcs[f]? = some G →
      Step P (.ok s) (.ok (s.setTask t { s.tasks t with
        more := fs
        stack := [Frame.start f G (finArg G o)] }))
  | errCollected {s t fr op a w} :
      s.at t fr op → Touch fr.F (fr.ls s) op a w → (s.heap a).collected = true → Step P (.ok s) (.err .collected)
  /-- A finalizer may access its own object. -/
  | errReleased {s t fr op a w} :
      s.at t fr op → Touch fr.F (fr.ls s) op a w → (s.heap a).released = true → (s.tasks t).self ≠ some a →
      Step P (.ok s) (.err .released)
  | errRace {s t t' fr fr' op op' a w} :
      t ≠ t' → s.at t fr op → s.at t' fr' op' → Touch fr.F (fr.ls s) op a true → Touch fr'.F (fr'.ls s) op' a w →
      (s.heap a).shared = false → Step P (.ok s) (.err .race)
  | errBounds {s t fr p off len w a} :
      s.at t fr (.pacc p off len w) → a ∈ fr.val p → (s.heap a).size < off + len → Step P (.ok s) (.err .bounds)
  | errSharedWrite {s t fr op a} :
      s.at t fr op → Touch fr.F (fr.ls s) op a true → (s.heap a).shared = true → Step P (.ok s) (.err .sharedWrite)

inductive Steps (P : Program) : Conf → Conf → Prop
  | refl {c} : Steps P c c
  | tail {a b c} : Steps P a b → Step P b c → Steps P a c

end Borrowck

import Borrowck.Syntax
/-!
# Small-step semantics

The machine has a call stack, a heap, and a set `known` of addresses the rest of the world can get at.
The rest of the world (other tasks, globals, unknown callees that retained something) is an adversary
that may take a step between any two steps of the program: it can read, write and allocate, using
everything reachable from what it knows. Whenever it is in control, that is, when the stack is empty or the
running frame is at an `extern` (an unknown call), it can call any function of the program. So unknown code
may call back into the program, to any depth, while the caller is suspended.

Touching an object that is not live, or freeing it, leads to the configuration `Conf.err`. No guard in
the step relation prevents that; ruling it out is what the checker is for. In particular, addresses are
never recycled, so every access through a dangling reference is observed as an error.
-/
namespace Borrowck

inductive Status | unalloc | live | freed
deriving Repr, DecidableEq

structure Obj where
  /-- Is this a `Memory` buffer? -/
  buf : Bool
  fields : Nat → List Addr
  st : Status

abbrev Heap := Addr → Obj

/-- Object `r` directly references `r'`. -/
def Edge (h : Heap) (r r' : Addr) : Prop := ∃ f, r' ∈ (h r).fields f

inductive Reach (h : Heap) (S : Addr → Prop) : Addr → Prop
  | base {r} : S r → Reach h S r
  | step {r r'} : Reach h S r → Edge h r r' → Reach h S r'

def Live (h : Heap) (r : Addr) : Prop := (h r).st = .live

def Heap.write (h : Heap) (o : Addr) (f : Nat) (rs : List Addr) : Heap := fun r =>
  if r = o then { h o with fields := fun g => if g = f then rs else (h o).fields g } else h r

def Heap.new (h : Heap) (o : Addr) (ob : Obj) : Heap := fun r => if r = o then ob else h r

abbrev Vals := Var → List Addr

def setVal (val : Vals) (d : Var) (rs : List Addr) : Vals := fun v => if v = d then rs else val v

/-- What one frame can see: its variables, the heap, and what the world knows. A variable holds a list of
references because values of immutable aggregate type may contain several. -/
structure LS where
  val : Vals
  heap : Heap
  known : Addr → Prop

/-- What the world can reach. -/
def KR (h : Heap) (known : Addr → Prop) : Addr → Prop := Reach h known

/-- The set of objects freed by a drop: the value of `a` and, if deep, the buffers it directly
references. (As a set: the implementation must free a buffer referenced twice only once.) -/
def FreeSet (s : LS) (a : Site) (deep : Bool) (r : Addr) : Prop :=
  r ∈ s.val a ∨ (deep = true ∧ (s.heap r).buf = true ∧ ∃ o, o ∈ s.val a ∧ Edge s.heap o r)

/-- `t` is an element of the set `S`. -/
def mem (S : BitSet) (t : Nat) : Prop := S.testBit t = true

/-- Successful execution of one operation other than `call` and `ret`. -/
inductive Exec (mayBuf : BitSet) : Op → LS → LS → Prop
  /-- The new object refers to anything the arguments refer to, in any layout; the buffers among its
  contents come from arguments that can hold buffers. -/
  | alloc {s d buf args o ob} :
      (s.heap o).st = .unalloc → ob.st = .live → ob.buf = buf →
      (∀ f r, r ∈ ob.fields f →
        ∃ x, x ∈ args ∧ r ∈ s.val x ∧ ((s.heap r).buf = true → mem mayBuf x)) →
      Exec mayBuf (.alloc d buf args) s { s with val := setVal s.val d [o], heap := s.heap.new o ob }
  /-- An allocation may also produce an immortal shared object (the empty `Memory`). References to
  immortal objects are not tracked; the runtime must ignore requests to free them. -/
  | allocImmortal {s d buf args} :
      Exec mayBuf (.alloc d buf args) s { s with val := setVal s.val d [] }
  | copy {s d srcs rs} :
      (∀ r, r ∈ rs → ∃ x, x ∈ srcs ∧ r ∈ s.val x) →
      Exec mayBuf (.copy d srcs) s { s with val := setVal s.val d rs }
  /-- A load yields part of the value itself (immutable aggregates) and of the contents of the objects
  it refers to. -/
  | load {s d w rs} :
      (∀ r, r ∈ rs → r ∈ s.val w ∨ ∃ o, o ∈ s.val w ∧ Edge s.heap o r) →
      Exec mayBuf (.load d w) s { s with val := setVal s.val d rs }
  | store {s w x o f rs} :
      o ∈ s.val w →
      (∀ r, r ∈ rs → r ∈ s.val x ∧ ((s.heap r).buf = true → mem mayBuf x)) →
      Exec mayBuf (.store w x) s { s with heap := s.heap.write o f rs }
  /-- Storing through a value with no reference (e.g. to an immortal object) has no tracked effect. -/
  | storeNone {s w x} : s.val w = [] → Exec mayBuf (.store w x) s s
  | extern {s d rs} :
      (∀ r, r ∈ rs → KR s.heap s.known r) →
      Exec mayBuf (.extern d) s { s with val := setVal s.val d rs }
  | use {s vs} : Exec mayBuf (.use vs) s s
  | escape {s v} :
      Exec mayBuf (.escape v) s { s with known := fun r => s.known r ∨ r ∈ s.val v }
  | drop {s a deep h'} :
      (∀ r, FreeSet s a deep r → h' r = { s.heap r with st := .freed }) →
      (∀ r, ¬ FreeSet s a deep r → h' r = s.heap r) →
      Exec mayBuf (.drop a deep) s { s with heap := h' }
  /-- All right-hand sides are evaluated in the old state. -/
  | phi {s ms val'} :
      (∀ v, (∀ m, m ∈ ms → m.1 ≠ v) → val' v = s.val v) →
      (∀ v, (∃ m, m ∈ ms ∧ m.1 = v) →
        ∃ m, m ∈ ms ∧ m.1 = v ∧ ∀ r, r ∈ val' v → ∃ x, x ∈ m.2 ∧ r ∈ s.val x) →
      Exec mayBuf (.phi ms) s { s with val := val' }

/-- Operations that touch, or free, an object that is not live. (These overlap with `Exec`: a bad access
may also go unnoticed.) -/
inductive OpErr : Op → LS → Prop
  | load {s d w o} : o ∈ s.val w → ¬ Live s.heap o → OpErr (.load d w) s
  | store {s w x o} : o ∈ s.val w → ¬ Live s.heap o → OpErr (.store w x) s
  | use {s vs v r} : v ∈ vs → r ∈ s.val v → ¬ Live s.heap r → OpErr (.use vs) s
  | call {s d g args v r} : v ∈ args → r ∈ s.val v → ¬ Live s.heap r → OpErr (.call d g args) s
  | drop {s a deep r} : FreeSet s a deep r → ¬ Live s.heap r → OpErr (.drop a deep) s

structure Frame where
  fn : Nat
  pc : Nat
  val : Vals

/-- `n` is the height of the stack; its frames are `fr 1, ..., fr n`, and `fr n` is running. The others
are suspended at a `call`. -/
structure St where
  n : Nat
  fr : Nat → Frame
  heap : Heap
  known : Addr → Prop

def St.ls (s : St) : LS := ⟨(s.fr s.n).val, s.heap, s.known⟩

def setFr (fr : Nat → Frame) (n : Nat) (f : Frame) : Nat → Frame := fun j => if j = n then f else fr j

def instrAt (P : Program) (f : Frame) (i : Instr) : Prop :=
  ∃ F, P[f.fn]? = some F ∧ F.code[f.pc]? = some i

/-- The frame is in an unknown call. -/
def AtWorld (P : Program) (f : Frame) : Prop := ∃ d succs, instrAt P f ⟨.extern d, succs⟩

/-- The code directly above level `j` of the stack is the world. -/
def WorldAt (P : Program) (s : St) (j : Nat) : Prop := j = 0 ∨ AtWorld P (s.fr j)

/-- Values of the variables on entry: parameter `i+1` is argument `i`; all others hold no reference. -/
def bindArgs (val : Vals) (args : List Var) : Vals
  | 0 => []
  | i + 1 => match args[i]? with
    | some a => val a
    | none => []

/-- The adversary. -/
inductive Env : Heap → (Addr → Prop) → Heap → (Addr → Prop) → Prop
  | write {h k o f rs} :
      KR h k o → (∀ r, r ∈ rs → KR h k r) → Env h k (h.write o f rs) k
  | alloc {h k o ob} :
      (h o).st = .unalloc → ob.st = .live → (∀ f r, r ∈ ob.fields f → KR h k r) →
      Env h k (h.new o ob) (fun r => k r ∨ r = o)

inductive Conf | ok (s : St) | err

inductive Step (P : Program) : Conf → Conf → Prop
  | op {s F i l' m} :
      0 < s.n → P[(s.fr s.n).fn]? = some F → F.code[(s.fr s.n).pc]? = some i →
      Exec F.mayBuf i.op s.ls l' → m ∈ i.succs →
      Step P (.ok s) (.ok ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, l'.val⟩, l'.heap, l'.known⟩)
  | opErr {s i} : 0 < s.n → instrAt P (s.fr s.n) i → OpErr i.op s.ls → Step P (.ok s) .err
  /-- The caller's program counter stays at the call until the callee returns. -/
  | call {s d g args succs} :
      0 < s.n → instrAt P (s.fr s.n) ⟨.call d g args, succs⟩ →
      Step P (.ok s) (.ok { s with
        n := s.n + 1
        fr := setFr s.fr (s.n + 1) ⟨g, 0, bindArgs (s.fr s.n).val args⟩ })
  /-- Return to a caller in the program, which receives (part of) the value of `v`. -/
  | ret {s j v succs' d g args succs m rs} :
      s.n = j + 1 → 0 < j →
      instrAt P (s.fr s.n) ⟨.ret v, succs'⟩ →
      instrAt P (s.fr j) ⟨.call d g args, succs⟩ → m ∈ succs →
      (∀ r, r ∈ rs → r ∈ (s.fr s.n).val v) →
      Step P (.ok s) (.ok { s with
        n := j
        fr := setFr s.fr j ⟨(s.fr j).fn, m, setVal (s.fr j).val d rs⟩ })
  /-- Return to the world, which may itself have been called by frame `j`; that call is still going on. -/
  | retWorld {s j v succs'} :
      s.n = j + 1 → WorldAt P s j → instrAt P (s.fr s.n) ⟨.ret v, succs'⟩ →
      Step P (.ok s) (.ok { s with
        n := j
        known := fun r => s.known r ∨ r ∈ (s.fr s.n).val v })
  /-- Any operation may throw. The program has no handlers (functions with handlers are part of the world), so
  the exception ends all frames down to one that called the world, where it may be caught, or down to the
  bottom. Whatever the operation was given may be in the exception. -/
  | throw {s i j} :
      j < s.n → WorldAt P s j → instrAt P (s.fr s.n) i →
      Step P (.ok s) (.ok { s with
        n := j
        known := fun r => s.known r ∨ ∃ v, v ∈ i.op.uses ∧ r ∈ (s.fr s.n).val v })
  /-- The world calls a function of the program with arguments it knows. If there are other frames, then this
  is a callback from the unknown call that the topmost one is in. -/
  | enter {s g F val} :
      WorldAt P s s.n → P[g]? = some F →
      (∀ v r, r ∈ val v → (0 < v ∧ v ≤ F.sig.args.length) ∧ KR s.heap s.known r) →
      Step P (.ok s) (.ok { s with n := s.n + 1, fr := setFr s.fr (s.n + 1) ⟨g, 0, val⟩ })
  | env {s h' k'} : Env s.heap s.known h' k' → Step P (.ok s) (.ok { s with heap := h', known := k' })
  | envErr {s r} : KR s.heap s.known r → ¬ Live s.heap r → Step P (.ok s) .err

inductive Steps (P : Program) : Conf → Conf → Prop
  | refl {c} : Steps P c c
  | tail {a b c} : Steps P a b → Step P b c → Steps P a c

/-- Initial states: nothing is running, and the heap is an arbitrary graph of live objects, all of which
the world knows. -/
structure Init (s : St) : Prop where
  n : s.n = 0
  live : ∀ r, s.known r → Live s.heap r
  known : ∀ r, (s.heap r).st ≠ .unalloc → s.known r
  edge : ∀ r r', s.known r → Edge s.heap r r' → s.known r'

/-- Memory safety: no use after free and no double free, in any frame or in the world. -/
def Safe (P : Program) : Prop := ∀ s, Init s → ¬ Steps P (.ok s) .err

end Borrowck

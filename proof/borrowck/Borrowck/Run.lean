import Borrowck.Safety
import Borrowck.Code
/-!
# Running programs

An interpreter that is told every choice that the semantics leaves open. `runs_steps`: what it does are steps of the
semantics. So a trace that it accepts proves that an execution exists.
-/
namespace Borrowck

/-- The choices for one operation. Which fields matter depends on the operation. -/
structure Ch where
  o : Addr := 0
  i : Nat := 0
  rs : List Addr := []
  fields : List (List Addr) := []
  size : Nat := 0

inductive Act
  | op (t : Nat) (c : Ch := {})
  | call (t : Nat)
  | spawn (t : Nat)
  | goto (t b : Nat)
  /-- return the values `rs`, also from the last frame of a task -/
  | ret (t : Nat) (rs : List Addr := [])
  | throw (t : Nat)
  /-- `M` is what was marked -/
  | collect (M : List Addr) (a : Addr)
  | finGC (M : List Addr) (o : Addr)
  | finRel (o : Addr)
  | finNext (t : Nat)
  /-- the error `e` for an access of `a` by task `t`, and by `t'` if it is a race -/
  | err (e : ErrKind) (t : Nat) (a : Addr) (t' : Nat := 0)

/-! ## Liveness -/

def union (l : List VarSet) : VarSet := l.foldr (· ||| ·) 0

theorem mem_or {a b : VarSet} {v} : mem (a ||| b) v ↔ mem a v ∨ mem b v := by unfold mem; rw [Nat.testBit_or, Bool.or_eq_true]

theorem mem_union {l : List VarSet} {v} : mem (union l) v ↔ ∃ s, s ∈ l ∧ mem s v := by
  induction l with
  | nil => simp [union, not_mem_zero]
  | cons a l ih => simp only [union, List.foldr_cons, mem_or, List.mem_cons, exists_eq_or_imp] at *; rw [ih]

/-- What is live, if `B` is what is live at the start of the blocks. -/
def liveOps (h : Option Nat) (B : Nat → VarSet) : List Op → Term → VarSet
  | [], .goto bs => union (bs.map B)
  | [], .ret v => insertOpt 0 v
  | [], .throw => (h.map B).getD 0
  | op :: ops, t => union [ofList op.uses, remove (liveOps h B ops t) (fun v => op.dst == some v), (h.map B).getD 0]

def liveStep (F : Func) (B : Nat → VarSet) (b : Nat) : VarSet := liveOps (F.block b).handler B (F.block b).ops (F.block b).term

def lookup (l : List VarSet) (b : Nat) : VarSet := l[b]?.getD 0

def liveIter (F : Func) : Nat → List VarSet
  | 0 => []
  | n + 1 => let l := liveIter F n; (List.range F.blocks.size).map (liveStep F (lookup l))

/-- The live sets of the blocks, if the iteration has ended. -/
def liveSets (F : Func) : Option (Nat → VarSet) :=
  let B := lookup (liveIter F (F.blocks.size + 1))
  if (List.range F.blocks.size).all fun b => sub (liveStep F B b) (B b) then some B else none

theorem live_sets {F : Func} {B} (e : liveSets F = some B) {h ops t v} (l : LiveAt F h ops t v) : mem (liveOps h B ops t) v := by
  have blk : ∀ {b v}, mem (liveStep F B b) v → mem (B b) v := by
    intro b v m
    unfold liveSets at e
    simp only at e
    split at e
    · next c =>
      cases e
      by_cases lt : b < F.blocks.size
      · exact mem_sub (List.all_eq_true.1 c b (List.mem_range.2 lt)) m
      · unfold liveStep Func.block at m
        rw [Array.getElem?_eq_none_iff.2 (Nat.le_of_not_lt lt)] at m
        exact absurd m not_mem_zero
    · cases e
  induction l with
  | use m => exact mem_union.2 ⟨_, .head _, mem_ofList.2 m⟩
  | skip n _ ih => exact mem_union.2 ⟨_, .tail _ (.head _), mem_remove.2 ⟨ih, by simpa using n⟩⟩
  | opThrows _ ih => exact mem_union.2 ⟨_, .tail _ (.tail _ (.head _)), blk ih⟩
  | goto m _ ih => exact mem_union.2 ⟨_, List.mem_map_of_mem _ m, blk ih⟩
  | ret => exact mem_insertOpt.2 (.inr rfl)
  | throw _ ih => exact blk ih

/-- All of what is live in the frame. -/
def frameLive (fr : Frame) : Option VarSet := (liveSets fr.F).map fun B => match fr.susp with
  | none => liveOps fr.h B fr.rest fr.term
  | some d => union [remove (liveOps fr.h B fr.rest fr.term) (fun v => d == some v), (fr.h.map (liveStep fr.F B)).getD 0]

theorem frame_live {fr : Frame} {S v} (e : frameLive fr = some S) (l : Live fr v) : mem S v := by
  unfold frameLive at e
  rw [Option.map_eq_some'] at e
  obtain ⟨B, eB, e⟩ := e
  unfold Live at l
  split at e
  · next sn => rw [sn] at l; subst e; exact live_sets eB l
  · next d sn =>
    rw [sn] at l; subst e
    rcases l with ⟨n, l⟩ | ⟨H, eh, l⟩
    · exact mem_union.2 ⟨_, .head _, mem_remove.2 ⟨live_sets eB l, by simpa using n⟩⟩
    · refine mem_union.2 ⟨_, .tail _ (.head _), ?_⟩
      rw [eh]; exact live_sets eB l

/-! ## Marking -/

theorem has_iff {l : List Addr} {a} : l.contains a = true ↔ a ∈ l := by simp

def subset (a b : List Addr) : Bool := a.all b.contains

theorem subset_iff {a b : List Addr} : subset a b = true ↔ ∀ x, x ∈ a → x ∈ b := by
  unfold subset; simp only [List.all_eq_true, has_iff]

def Obj.refs (o : Obj) : List Addr := o.fields.flatten ++ o.res ++ (o.slots.filterMap id).flatten

theorem mem_refs {h : Heap} {a b} (e : Edge h a b) : b ∈ (h a).refs := by
  unfold Obj.refs
  rcases e with (⟨l, i, j⟩ | j) | ⟨i, S, e, j⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatten.2 ⟨l, i, j⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ j)
  · refine List.mem_append_right _ (List.mem_flatten.2 ⟨S, List.mem_filterMap.2 ⟨some S, List.mem_of_getElem? e, rfl⟩, j⟩)

def frameRooted (M : List Addr) (fr : Frame) : Bool := match frameLive fr with
  | none => false
  | some S => (List.range fr.F.vars.size).all fun v =>
      (!(S.testBit v && !(fr.F.kind v).isPtr) && !fr.opn v) || subset (fr.val v) M

/-- Values of variables that are not declared are not tracked. -/
def frameSmall (fr : Frame) (S : VarSet) : Bool := decide (S < 2 ^ fr.F.vars.size)

def rooted (s : State) (M : List Addr) : Bool :=
  (List.range s.tn).all (fun t =>
    (s.tasks t).stack.all (fun fr => frameRooted M fr && ((frameLive fr).map (frameSmall fr)).getD false) &&
    (match (s.tasks t).self with | some a => (s.tasks t).more.isEmpty || M.contains a | none => true)) &&
  s.glob.all (fun l => subset l M)

def marked (s : State) (M : List Addr) : Bool := rooted s M && M.all fun a => subset (s.heap a).refs M

/-- What the interpreter preserves: unused parts of the state are empty, and preserve regions that are open have a
declared token. -/
structure Tidy (s : State) : Prop where
  tasks : ∀ t, s.tn ≤ t → s.tasks t = {}
  heap : ∀ a, s.hn ≤ a → s.heap a = {}
  opn : ∀ t fr k, fr ∈ (s.tasks t).stack → fr.opn k = true → k < fr.F.vars.size

theorem marked_ok {s M} (w : Tidy s) (h : marked s M = true) : Marked s (· ∈ M) := by
  unfold marked rooted at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨r, g⟩, c⟩ := h
  have lt : ∀ {t fr}, fr ∈ (s.tasks t).stack → t < s.tn := by
    intro t fr i; apply Classical.byContradiction; intro n
    rw [w.tasks t (Nat.le_of_not_lt n)] at i; cases i
  have fr_ok : ∀ t fr, fr ∈ (s.tasks t).stack → ∃ S, frameLive fr = some S ∧ S < 2 ^ fr.F.vars.size ∧ ∀ v, v < fr.F.vars.size →
      ((S.testBit v = true ∧ (fr.F.kind v).isPtr = false) ∨ fr.opn v = true) → ∀ a, a ∈ fr.val v → a ∈ M := by
    intro t fr i
    obtain ⟨a, b⟩ := (r t (lt i)).1 fr i
    unfold frameRooted at a
    cases e : frameLive fr with
    | none => rw [e] at a; cases a
    | some S =>
      rw [e] at a b
      refine ⟨S, rfl, of_decide_eq_true b, fun v l h => ?_⟩
      have := List.all_eq_true.1 a v (List.mem_range.2 l)
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
      rcases this with ⟨x, y⟩ | x
      · rcases h with ⟨h1, h2⟩ | h
        · rw [h1, h2] at x; cases x
        · rw [h] at y; cases y
      · exact subset_iff.1 x
  refine ⟨⟨fun t fr v a i l p m => ?_, fun t fr k a i o m => ?_, fun l a i m => subset_iff.1 (g l i) a m, fun t a e n => ?_⟩, fun a b m e => subset_iff.1 (c a m) b (mem_refs e)⟩
  · obtain ⟨S, e, b, h⟩ := fr_ok t fr i
    have x := frame_live e l
    have lv : v < fr.F.vars.size := by
      apply Classical.byContradiction; intro n
      have : S.testBit v = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt n)))
      unfold mem at x; rw [this] at x; cases x
    exact h v lv (.inl ⟨x, p⟩) a m
  · obtain ⟨S, _, _, h⟩ := fr_ok t fr i
    exact h k (w.opn t fr k i o) (.inr o) a m
  · have lt : t < s.tn := by
      apply Classical.byContradiction; intro n'
      rw [w.tasks t (Nat.le_of_not_lt n')] at e; cases e
    have := (r t lt).2
    rw [e] at this
    simp only [Bool.or_eq_true, List.isEmpty_iff, has_iff] at this
    exact this.resolve_left n

/-! ## Operations -/

def filOk (F : Func) (d : Var) (h : Heap) (rs : List Addr) : Bool := F.reg d != 0 || rs.all fun a => (h a).shared

theorem fil_iff {F d h rs} (e : filOk F d h rs = true) : Fil F d h rs := by
  unfold filOk at e; unfold Fil
  intro z a m; rw [z] at e
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at e
  exact e a m

def anyVal (val : Vals) (vs : List Var) : List Addr := (vs.map val).flatten

theorem mem_anyVal {val vs a} : a ∈ anyVal val vs ↔ ∃ v, v ∈ vs ∧ a ∈ val v := by
  unfold anyVal; rw [List.mem_flatten]; constructor
  · rintro ⟨l, i, j⟩; obtain ⟨v, i', rfl⟩ := List.mem_map.1 i; exact ⟨v, i', j⟩
  · rintro ⟨v, i, j⟩; exact ⟨_, List.mem_map_of_mem _ i, j⟩

/-- `S` lists objects, each of which `base` has or is referred to from a later one. -/
def ownedOk (h : Heap) (base : List Addr) : List Addr → Bool
  | [] => true
  | a :: S => ownedOk h base S && !(h a).shared &&
      (base.contains a || S.any fun b => (h b).fields.flatten.contains a || (h b).res.contains a)

theorem owned_ok {h : Heap} {base S} (e : ownedOk h base S = true) : ∀ a, a ∈ S → Owned h (· ∈ base) a := by
  induction S with
  | nil => intro a m; cases m
  | cons x S ih =>
    unfold ownedOk at e
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true, has_iff] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    intro a m
    rcases List.mem_cons.1 m with rfl | m
    · rcases e3 with e3 | ⟨b, i, j⟩
      · exact .base e3 e2
      · refine .step (ih e1 b i) (j.imp (fun j => ?_) id) e2
        obtain ⟨l, p, q⟩ := List.mem_flatten.1 j; exact ⟨l, p, q⟩
    · exact ih e1 a m

def guard' {α} (b : Bool) (x : α) : Option α := if b then some x else none

theorem guard_some {α} {b : Bool} {x y : α} (h : guard' b x = some y) : b = true ∧ x = y := by
  unfold guard' at h; split at h
  · next e => exact ⟨e, Option.some.inj h⟩
  · cases h

/-- One operation other than `call` and `spawn`, with the choices `c`. -/
def exec (gl : List (List Addr)) (F : Func) (s : LS) (c : Ch) : Op → Option LS
  | .alloc d vs => guard' (c.fields.all fun l => subset l (anyVal s.val vs))
      { s with heap := upd s.heap s.hn { shared := F.reg d == 0, size := c.size, fields := c.fields }, hn := s.hn + 1, val := upd s.val d [s.hn] }
  | .copy d vs => guard' (subset c.rs (anyVal s.val vs) && filOk F d s.heap c.rs) (s.set d c.rs)
  | .load d v => guard' (c.rs.all (fun a => (s.val v).contains a || (s.val v).any fun o => (s.heap o).fields.flatten.contains a) && filOk F d s.heap c.rs)
      (s.set d c.rs)
  | .store v x => guard' ((s.val v).contains c.o && (s.heap c.o).shared == (F.reg v == 0) && subset c.rs (s.val x) && decide (c.o < s.hn))
      { s with heap := upd s.heap c.o { s.heap c.o with fields := (s.heap c.o).fields.set c.i c.rs } }
  | .read _ | .write _ | .pacc .. => some s
  | .global d g => some (s.set d (gl[g]?.getD []))
  | .join d v => guard' ((s.val v).contains c.o && (s.heap c.o).done && subset c.rs (s.heap c.o).res && filOk F d s.heap c.rs) (s.set d c.rs)
  | .send v x => guard' ((s.val v).contains c.o && (s.heap c.o).shared && subset c.rs (s.val x) && decide (c.o < s.hn))
      { s with heap := upd s.heap c.o { s.heap c.o with slots := (s.heap c.o).slots ++ [some c.rs] } }
  | .recv d v => match (s.heap c.o).slots[c.i]? with
    | some (some S) => guard' ((s.val v).contains c.o && (s.heap c.o).shared && subset c.rs S && filOk F d s.heap c.rs && decide (c.o < s.hn))
        { s with heap := upd s.heap c.o { s.heap c.o with slots := (s.heap c.o).slots.set c.i none }, val := upd s.val d c.rs }
    | _ => none
  | .pres k v => guard' (decide (k < F.vars.size)) { s with val := upd s.val k (s.val v), opn := upd s.opn k true }
  | .ptr d k => match c.rs with
    | [a] => guard' ((s.val k).contains c.o && (a == c.o || !(s.heap c.o).shared && (s.heap c.o).fields.flatten.contains a) &&
        (s.heap a).shared == (F.reg d == 0) && (match F.kind d with | .ptr _ n => decide (n ≤ (s.heap a).size) | _ => true)) (s.set d [a])
    | _ => none
  | .unpres k => some { s with opn := upd s.opn k false }
  | .fin v f => guard' ((s.val v).contains c.o && !(s.heap c.o).shared && decide (c.o < s.hn))
      { s with heap := upd s.heap c.o { s.heap c.o with fins := f :: (s.heap c.o).fins } }
  | .release _ vs => guard' (ownedOk s.heap (anyVal s.val vs) c.rs && c.rs.all fun a => decide (a < s.hn))
      { s with heap := fun a => if a ∈ c.rs then { s.heap a with released := true } else s.heap a }
  | .call .. | .spawn .. => none

theorem mem_flat {h : Heap} {o a} : (h o).fields.flatten.contains a = true ↔ Field h o a := by
  simp only [has_iff, List.mem_flatten]; rfl

theorem exec_exec {gl F s c op l} (e : exec gl F s c op = some l) : Exec gl F op s l := by
  cases op with
  | alloc d vs =>
    obtain ⟨a, rfl⟩ := guard_some e
    exact .alloc fun l i x j => mem_anyVal.1 (subset_iff.1 (List.all_eq_true.1 a l i) x j)
  | copy d vs =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    exact .copy (fun x i => mem_anyVal.1 (subset_iff.1 a.1 x i)) (fil_iff a.2)
  | load d v =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    refine .load (fun x i => ?_) (fil_iff a.2)
    have := List.all_eq_true.1 a.1 x i
    rw [Bool.or_eq_true, List.any_eq_true] at this
    refine this.imp (fun h => by simpa using h) (fun ⟨o, i, j⟩ => ⟨o, i, mem_flat.1 j⟩)
  | store v x =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    exact .store (by simpa using a.1.1.1) (by simpa using a.1.1.2) (subset_iff.1 a.1.2)
  | read v => cases e; exact .read
  | write v => cases e; exact .write
  | pacc p o l w => cases e; exact .pacc
  | global d g => cases e; exact .global
  | join d v =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    exact .join (by simpa using a.1.1.1) a.1.1.2 (subset_iff.1 a.1.2) (fil_iff a.2)
  | send v x =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    exact .send (by simpa using a.1.1.1) a.1.1.2 (subset_iff.1 a.1.2)
  | recv d v =>
    simp only [exec] at e; split at e
    · next S sl =>
      obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
      exact .recv (S := S) (by simpa using a.1.1.1.1) a.1.1.1.2 sl (subset_iff.1 a.1.1.2) (fil_iff a.1.2)
    · cases e
  | pres k v => obtain ⟨_, rfl⟩ := guard_some e; exact .pres
  | ptr d k =>
    simp only [exec] at e; split at e
    · next a _ =>
      obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      refine .ptr (o := c.o) (by simpa using h.1.1.1) (h.1.1.2.imp (fun x => by simpa using x) (fun x => ⟨by simpa using x.1, mem_flat.1 x.2⟩))
        (by simpa using h.1.2) (fun k' n ek => ?_)
      have := h.2; rw [ek] at this; exact of_decide_eq_true this
    · cases e
  | unpres k => cases e; exact .unpres
  | fin v f =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    exact .fin (by simpa using a.1.1) (by simpa using a.1.2)
  | release i vs =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    refine .release (fun x m => ?_)
    have x := owned_ok a.1 x m
    clear a m
    induction x with
    | base i j => exact .base (mem_anyVal.1 i) j
    | step _ i j ih => exact .step ih i j
  | call d f as => cases e
  | spawn d f as => cases e

/-- Whether `op` accesses `a`. -/
def touches (s : LS) (a : Addr) (w : Bool) : Op → Bool
  | .load _ v | .read v | .join _ v | .send v _ | .recv _ v | .ptr _ v => !w && (s.val v).contains a
  | .write v => w && (s.val v).contains a && !(s.heap a).shared
  | .store v _ => (s.val v).contains a && (s.heap a).shared == !w
  | .pacc p _ _ w' => w' == w && (s.val p).contains a
  | .fin v _ => w && (s.val v).contains a && !(s.heap a).shared
  | .release _ vs => w && (anyVal s.val vs).contains a && !(s.heap a).shared
  | _ => false

theorem touches_ok {F s a w op} (e : touches s a w op = true) : Touch F s op a w := by
  cases op <;> simp only [touches, Bool.and_eq_true, Bool.not_eq_true', has_iff, beq_iff_eq, Bool.false_eq_true] at e
  case load => obtain ⟨rfl, e⟩ := e; exact .load e
  case read => obtain ⟨rfl, e⟩ := e; exact .read e
  case join => obtain ⟨rfl, e⟩ := e; exact .join e
  case send => obtain ⟨rfl, e⟩ := e; exact .send e
  case recv => obtain ⟨rfl, e⟩ := e; exact .recv e
  case ptr => obtain ⟨rfl, e⟩ := e; exact .ptr e
  case write => obtain ⟨⟨rfl, e⟩, h⟩ := e; exact .write e h
  case store =>
    cases w with
    | true => exact .store e.1 e.2
    | false => exact .storeAtomic e.1 e.2
  case pacc => obtain ⟨rfl, e⟩ := e; exact .pacc e
  case fin => obtain ⟨⟨rfl, e⟩, h⟩ := e; exact .fin e h
  case release => obtain ⟨⟨rfl, e⟩, h⟩ := e; exact .release (.base (mem_anyVal.1 e) h)

/-! ## Steps -/

/-- The next operation of the running frame. -/
def opAt (s : State) (t : Nat) : Option (Frame × Op) := match (s.tasks t).stack with
  | fr :: _ => match fr.rest with
    | op :: _ => some (fr, op)
    | [] => none
  | [] => none

theorem opAt_ok {s t fr op} (e : opAt s t = some (fr, op)) : s.at t fr op := by
  unfold opAt at e
  split at e
  · next st =>
    split at e
    · next er => cases e; exact ⟨_, _, st, er⟩
    · cases e
  · cases e

def accesses (s : State) (t : Nat) (a : Addr) (w : Bool) : Bool := match opAt s t with
  | some (fr, op) => touches (fr.ls s) a w op
  | none => false

theorem accesses_ok {s t a w} (e : accesses s t a w = true) : ∃ fr op, s.at t fr op ∧ Touch fr.F (fr.ls s) op a w := by
  unfold accesses at e
  split at e
  · next h => exact ⟨_, _, opAt_ok h, touches_ok e⟩
  · cases e

/-- The error that `t` is about to make with object `a`. -/
def errs (s : State) (t : Nat) (a : Addr) (t' : Nat) : ErrKind → Bool
  | .collected => (accesses s t a true || accesses s t a false) && (s.heap a).collected
  | .released => (accesses s t a true || accesses s t a false) && (s.heap a).released && (s.tasks t).self != some a
  | .race => t != t' && accesses s t a true && (accesses s t' a true || accesses s t' a false) && !(s.heap a).shared
  | .bounds => match opAt s t with
    | some (fr, .pacc p off len _) => (fr.val p).contains a && decide ((s.heap a).size < off + len)
    | _ => false
  | .sharedWrite => accesses s t a true && (s.heap a).shared

theorem errs_step {P s t a t' e} (h : errs s t a t' e = true) : Step P (.ok s) (.err e) := by
  have any : ∀ {t}, (accesses s t a true || accesses s t a false) = true → ∃ fr op w, s.at t fr op ∧ Touch fr.F (fr.ls s) op a w := by
    intro t h
    rcases Bool.or_eq_true _ _ ▸ h with h | h <;> obtain ⟨fr, op, x, y⟩ := accesses_ok h <;> exact ⟨fr, op, _, x, y⟩
  cases e with
  | collected =>
    simp only [errs, Bool.and_eq_true] at h
    obtain ⟨fr, op, w, x, y⟩ := any h.1; exact .errCollected x y h.2
  | released =>
    simp only [errs, Bool.and_eq_true] at h
    obtain ⟨fr, op, w, x, y⟩ := any h.1.1; exact .errReleased x y h.1.2 (by simpa using h.2)
  | race =>
    simp only [errs, Bool.and_eq_true] at h
    obtain ⟨fr, op, x, y⟩ := accesses_ok h.1.1.2
    obtain ⟨fr', op', w, x', y'⟩ := any h.1.2
    exact .errRace (by simpa using h.1.1.1) x x' y y' (by simpa using h.2)
  | bounds =>
    simp only [errs] at h
    split at h
    · next p off len w e =>
      simp only [Bool.and_eq_true] at h
      exact .errBounds (opAt_ok e) (by simpa using h.1) (of_decide_eq_true h.2)
    · cases h
  | sharedWrite =>
    simp only [errs, Bool.and_eq_true] at h
    obtain ⟨fr, op, x, y⟩ := accesses_ok h.1; exact .errSharedWrite x y h.2

def startFins (s : State) (o : Addr) : State := { s with
  heap := upd s.heap o { s.heap o with fins := [] }
  tn := s.tn + 1
  tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } }

/-- One step that is not an error. -/
def act (P : Program) (s : State) : Act → Option State
  | .op t c => match (s.tasks t).stack with
    | fr :: below => match fr.rest with
      | op :: rest => match exec s.glob fr.F (fr.ls s) c op with
        | some l => guard' (decide (t < s.tn)) { s with
            heap := l.heap, hn := l.hn
            tasks := upd s.tasks t { s.tasks t with stack := { fr with rest, val := l.val, opn := l.opn } :: below } }
        | none => none
      | [] => none
    | [] => none
  | .call t => match (s.tasks t).stack with
    | fr :: below => match fr.rest with
      | .call d f as :: rest => match P.funcs[f]? with
        | some G => guard' (decide (t < s.tn)) (s.setTask t { s.tasks t with
            stack := Frame.start f G (bind G.params as fr.val) :: { fr with rest, susp := some d } :: below })
        | none => none
      | _ => none
    | [] => none
  | .spawn t => match (s.tasks t).stack with
    | fr :: below => match fr.rest with
      | .spawn d f as :: rest => match P.funcs[f]? with
        | some G => guard' (decide (t < s.tn)) { s with
            heap := upd s.heap s.hn {}
            hn := s.hn + 1
            tn := s.tn + 1
            tasks := upd (upd s.tasks t { s.tasks t with stack := { fr with rest, val := upd fr.val d [s.hn] } :: below })
              s.tn { stack := [Frame.start f G (bind G.params as fr.val)], handle := some s.hn } }
        | none => none
      | _ => none
    | [] => none
  | .goto t b => match (s.tasks t).stack with
    | fr :: below => match fr.rest, fr.term with
      | [], .goto bs => guard' (bs.contains b && decide (t < s.tn)) (s.setTask t { s.tasks t with stack := fr.goto b :: below })
      | _, _ => none
    | [] => none
  | .ret t rs => match (s.tasks t).stack with
    | fr :: lo :: below => match fr.rest, fr.term, lo.susp with
      | [], .ret v, some d => guard' (subset rs (optVal fr.val v) && (match d with | some d' => filOk lo.F d' s.heap rs | none => true) && decide (t < s.tn))
          (s.setTask t { s.tasks t with stack := { lo with val := setOpt lo.val d rs, susp := none } :: below })
      | _, _, _ => none
    | [fr] => match fr.rest, fr.term with
      | [], .ret v => guard' (subset rs (optVal fr.val v) && decide (t < s.tn) && (match (s.tasks t).handle with | some h => decide (h < s.hn) | none => true)) { s with
          heap := match (s.tasks t).handle with
            | some h => upd s.heap h { s.heap h with res := rs, done := true }
            | none => s.heap
          tasks := upd s.tasks t { s.tasks t with stack := [] } }
      | _, _ => none
    | [] => none
  | .throw t => match (s.tasks t).stack with
    | fr :: below => guard' ((!fr.rest.isEmpty || fr.term == .throw) && decide (t < s.tn))
        (s.setTask t { s.tasks t with stack := unwind (fr :: below) })
    | [] => none
  | .collect M a => guard' (marked s M && (List.range s.hn).all (fun o => (s.heap o).fins.isEmpty || M.contains o) && !M.contains a && decide (a < s.hn))
      { s with heap := upd s.heap a { s.heap a with collected := true } }
  | .finGC M o => guard' (marked s M && !M.contains o && !(s.heap o).fins.isEmpty && decide (o < s.hn)) (startFins s o)
  | .finRel o => guard' ((s.heap o).released && !(s.heap o).fins.isEmpty && decide (o < s.hn)) (startFins s o)
  | .finNext t => match (s.tasks t).stack, (s.tasks t).self, (s.tasks t).more with
    | [], some o, f :: fs => match P.funcs[f]? with
      | some G => guard' (decide (t < s.tn)) (s.setTask t { s.tasks t with more := fs, stack := [Frame.start f G (finArg G o)] })
      | none => none
    | _, _, _ => none
  | .err .. => none

theorem act_step {P s a s'} (w : Tidy s) (e : act P s a = some s') : Step P (.ok s) (.ok s') := by
  cases a with
  | op t c =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er =>
        split at e
        · next h => obtain ⟨_, rfl⟩ := guard_some e; exact .op st er (exec_exec h)
        · cases e
      · cases e
    · cases e
  | call t =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er =>
        split at e
        · next h => obtain ⟨_, rfl⟩ := guard_some e; exact .call st er h
        · cases e
      · cases e
    · cases e
  | spawn t =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er =>
        split at e
        · next h => obtain ⟨_, rfl⟩ := guard_some e; exact .spawn st er h
        · cases e
      · cases e
    · cases e
  | goto t b =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er et =>
        obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
        exact .goto st er et (by simpa using h.1)
      · cases e
    · cases e
  | ret t rs =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er et sl =>
        obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
        refine .ret st er et sl (subset_iff.1 h.1.1) (fun d' ed => ?_)
        have := h.1.2; subst ed; exact fil_iff this
      · cases e
    · next st =>
      split at e
      · next er et =>
        obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
        exact .finish st er et (subset_iff.1 h.1.1)
      · cases e
    · cases e
  | throw t =>
    simp only [act] at e
    split at e
    · next st =>
      obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact .throw st (fun er => h.1.resolve_left (by rw [er]; exact Bool.false_ne_true))
    · cases e
  | collect M a =>
    obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
    refine .collect (M := (· ∈ M)) (marked_ok w h.1.1.1) (fun o n => ?_) (by simpa using h.1.2) (of_decide_eq_true h.2)
    have lt : o < s.hn := by
      apply Classical.byContradiction; intro c; rw [w.heap o (Nat.le_of_not_lt c)] at n; exact n rfl
    have := List.all_eq_true.1 h.1.1.2 o (List.mem_range.2 lt)
    simp only [Bool.or_eq_true, List.isEmpty_iff, has_iff] at this
    exact this.resolve_left n
  | finGC M o =>
    obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
    exact .finGC (M := (· ∈ M)) (marked_ok w h.1.1.1) (by simpa using h.1.1.2) (fun n => by rw [n] at h; exact absurd h.1.2 Bool.false_ne_true)
  | finRel o =>
    obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
    exact .finRel h.1.1 (fun n => by rw [n] at h; exact absurd h.1.2 Bool.false_ne_true)
  | finNext t =>
    simp only [act] at e
    split at e
    · next st sl mo =>
      split at e
      · next h => obtain ⟨_, rfl⟩ := guard_some e; exact .finNext st sl mo h
      · cases e
    · cases e
  | err => cases e

/-! ## The interpreter preserves `Tidy` -/

theorem Tidy.upd {s : State} (w : Tidy s) {t T h hn} (lt : t < s.tn) (hh : ∀ a, hn ≤ a → h a = {})
    (o : ∀ fr k, fr ∈ T.stack → fr.opn k = true → k < fr.F.vars.size) :
    Tidy { s with heap := h, hn, tasks := upd s.tasks t T } where
  tasks t' le := by
    show Borrowck.upd s.tasks t T t' = {}
    unfold Borrowck.upd
    rw [if_neg (fun e => by subst e; exact absurd lt (Nat.not_lt.2 le))]; exact w.tasks t' le
  heap := hh
  opn t' fr k m := by
    by_cases e : t' = t
    · subst e; simp only [Borrowck.upd, if_true] at m; exact o fr k m
    · simp only [Borrowck.upd, e, if_false] at m; exact w.opn t' fr k m

theorem upd_heap {h : Heap} {hn} (w : ∀ a, hn ≤ a → h a = {}) {o x} (lt : o < hn) : ∀ a, hn ≤ a → upd h o x a = {} := by
  intro a le; unfold upd; rw [if_neg (fun e => by subst e; exact absurd lt (Nat.not_lt.2 le))]; exact w a le

theorem exec_heap {gl F s c op l} (w : ∀ a, s.hn ≤ a → s.heap a = {}) (e : exec gl F s c op = some l) : ∀ a, l.hn ≤ a → l.heap a = {} := by
  cases op with
  | alloc d vs =>
    obtain ⟨a, rfl⟩ := guard_some e
    exact upd_heap (hn := s.hn + 1) (fun a le => w a (Nat.le_of_succ_le le)) (Nat.lt_succ_self _)
  | copy d vs => obtain ⟨a, rfl⟩ := guard_some e; exact w
  | load d v => obtain ⟨a, rfl⟩ := guard_some e; exact w
  | store v x => obtain ⟨a, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at a; exact upd_heap w (of_decide_eq_true a.2)
  | read v => cases e; exact w
  | write v => cases e; exact w
  | pacc p o l w' => cases e; exact w
  | global d g => cases e; exact w
  | join d v => obtain ⟨a, rfl⟩ := guard_some e; exact w
  | send v x => obtain ⟨a, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at a; exact upd_heap w (of_decide_eq_true a.2)
  | recv d v =>
    simp only [exec] at e; split at e
    · obtain ⟨a, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at a; exact upd_heap w (of_decide_eq_true a.2)
    · cases e
  | pres k v => obtain ⟨_, rfl⟩ := guard_some e; exact w
  | ptr d k =>
    simp only [exec] at e; split at e
    · obtain ⟨a, rfl⟩ := guard_some e; exact w
    · cases e
  | unpres k => cases e; exact w
  | fin v f => obtain ⟨a, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at a; exact upd_heap w (of_decide_eq_true a.2)
  | release i vs =>
    obtain ⟨a, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at a
    intro b le
    have : b ∉ c.rs := fun m => absurd (of_decide_eq_true (List.all_eq_true.1 a.2 b m)) (Nat.not_lt.2 le)
    simp only [this, if_false]; exact w b le
  | call d f as => cases e
  | spawn d f as => cases e

theorem exec_opn {gl F s c op l} (w : ∀ k, s.opn k = true → k < F.vars.size) (e : exec gl F s c op = some l) :
    ∀ k, l.opn k = true → k < F.vars.size := by
  cases op with
  | pres k v =>
    obtain ⟨lt, rfl⟩ := guard_some e
    intro k' o; simp only [upd] at o; split at o
    · next h => rw [h]; exact of_decide_eq_true lt
    · exact w k' o
  | unpres k =>
    cases e; intro k' o; simp only [upd] at o; split at o
    · cases o
    · exact w k' o
  | recv d v =>
    simp only [exec] at e; split at e
    · obtain ⟨a, rfl⟩ := guard_some e; exact w
    · cases e
  | ptr d k =>
    simp only [exec] at e; split at e
    · obtain ⟨a, rfl⟩ := guard_some e; exact w
    · cases e
  | read v => cases e; exact w
  | write v => cases e; exact w
  | pacc p o l w' => cases e; exact w
  | global d g => cases e; exact w
  | call d f as => cases e
  | spawn d f as => cases e
  | _ => obtain ⟨a, rfl⟩ := guard_some e; exact w

theorem unwind_opn : ∀ (l : List Frame), (∀ fr k, fr ∈ l → fr.opn k = true → k < fr.F.vars.size) →
    ∀ fr k, fr ∈ unwind l → fr.opn k = true → k < fr.F.vars.size
  | [], w, fr, k, m, _ => by cases m
  | x :: l, w, fr, k, m, o => by
    unfold unwind at m; split at m
    · rcases List.mem_cons.1 m with rfl | m
      · cases o
      · exact w fr k (.tail _ m) o
    · exact unwind_opn l (fun fr k m => w fr k (.tail _ m)) fr k m o

theorem startFins_tidy {s : State} (w : Tidy s) {o} (lt : o < s.hn) : Tidy (startFins s o) where
  tasks t le := by
    have : t ≠ s.tn := fun e => by subst e; exact absurd le (Nat.not_succ_le_self _)
    simp only [startFins, upd, this, if_false]; exact w.tasks t (Nat.le_of_succ_le le)
  heap := upd_heap w.heap lt
  opn t fr k m := by
    by_cases e : t = s.tn
    · subst e; simp only [startFins, upd, if_true] at m; cases m
    · simp only [startFins, upd, e, if_false] at m; exact w.opn t fr k m

theorem act_tidy {P s a s'} (w : Tidy s) (e : act P s a = some s') : Tidy s' := by
  have frs : ∀ {t fr below}, (s.tasks t).stack = fr :: below →
      (∀ k, fr.opn k = true → k < fr.F.vars.size) ∧ ∀ x k, x ∈ below → x.opn k = true → k < x.F.vars.size := by
    intro t fr below st
    exact ⟨fun k => w.opn t fr k (by rw [st]; exact .head _), fun x k m => w.opn t x k (by rw [st]; exact .tail _ m)⟩
  have cons : ∀ {fr : Frame} {l : List Frame}, (∀ k, fr.opn k = true → k < fr.F.vars.size) → (∀ x k, x ∈ l → x.opn k = true → k < x.F.vars.size) →
      ∀ x k, x ∈ fr :: l → x.opn k = true → k < x.F.vars.size := by
    intro fr l a b x k m
    rcases List.mem_cons.1 m with rfl | m
    · exact a k
    · exact b x k m
  cases a with
  | op t c =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er =>
        split at e
        · next h =>
          obtain ⟨lt, rfl⟩ := guard_some e
          exact w.upd (of_decide_eq_true lt) (exec_heap w.heap h) (cons (exec_opn (frs st).1 h) (frs st).2)
        · cases e
      · cases e
    · cases e
  | call t =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er =>
        split at e
        · next h =>
          obtain ⟨lt, rfl⟩ := guard_some e
          exact w.upd (of_decide_eq_true lt) w.heap (cons (fun k o => by cases o) (cons (frs st).1 (frs st).2))
        · cases e
      · cases e
    · cases e
  | spawn t =>
    simp only [act] at e
    split at e
    · next fr below st =>
      split at e
      · next d f as rest er =>
        split at e
        · next h =>
          obtain ⟨lt, rfl⟩ := guard_some e
          have h1 := w.upd (T := { s.tasks t with stack := { fr with rest, val := upd fr.val d [s.hn] } :: below }) (of_decide_eq_true lt) w.heap (cons (frs st).1 (frs st).2)
          refine ⟨fun t' le => ?_, upd_heap (hn := s.hn + 1) (fun a le => w.heap a (Nat.le_of_succ_le le)) (Nat.lt_succ_self _), fun t' fr k m => ?_⟩
          · have : t' ≠ s.tn := fun e => by subst e; exact absurd le (Nat.not_succ_le_self _)
            simp only [upd, this, if_false]; exact h1.tasks t' (Nat.le_of_succ_le le)
          · by_cases e : t' = s.tn
            · subst e; simp only [upd, if_true] at m; cases List.mem_singleton.1 m; intro o; cases o
            · refine h1.opn t' fr k ?_
              simp only [upd, e, if_false] at m; exact m
        · cases e
      · cases e
    · cases e
  | goto t b =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er et =>
        obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
        exact w.upd (of_decide_eq_true h.2) w.heap (cons (frs st).1 (frs st).2)
      · cases e
    · cases e
  | ret t rs =>
    simp only [act] at e
    split at e
    · next st =>
      split at e
      · next er et sl =>
        obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
        have x := (frs st).2
        have x0 := fun k => x _ k (.head _)
        exact w.upd (of_decide_eq_true h.2) w.heap (cons x0 (fun y k m => x y k (.tail _ m)))
      · cases e
    · next st =>
      split at e
      · next er et =>
        obtain ⟨h, rfl⟩ := guard_some e; simp only [Bool.and_eq_true] at h
        have hh : ∀ hd : Option Addr, (match hd with | some h => decide (h < s.hn) | none => true) = true → ∀ a, s.hn ≤ a →
            (match hd with | some h => upd s.heap h { s.heap h with res := rs, done := true } | none => s.heap) a = {} := by
          intro hd h; cases hd with
          | none => exact w.heap
          | some hd => exact upd_heap w.heap (of_decide_eq_true h)
        exact w.upd (of_decide_eq_true h.1.2) (hh _ h.2) (fun _ _ m => by cases m)
      · cases e
    · cases e
  | throw t =>
    simp only [act] at e
    split at e
    · next st =>
      obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
      exact w.upd (of_decide_eq_true h.2) w.heap (unwind_opn _ (cons (frs st).1 (frs st).2))
    · cases e
  | collect M a =>
    obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
    exact ⟨w.tasks, upd_heap w.heap (of_decide_eq_true h.2), w.opn⟩
  | finGC M o =>
    obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
    exact startFins_tidy w (of_decide_eq_true h.2)
  | finRel o =>
    obtain ⟨h, rfl⟩ := guard_some e; rw [Bool.and_eq_true] at h
    exact startFins_tidy w (of_decide_eq_true h.2)
  | finNext t =>
    simp only [act] at e
    split at e
    · next st sl mo =>
      split at e
      · next h =>
        obtain ⟨lt, rfl⟩ := guard_some e
        exact w.upd (of_decide_eq_true lt) w.heap (cons (fun k o => by cases o) (fun _ _ m => by cases m))
      · cases e
    · cases e
  | err => cases e

/-! ## Traces -/

def run (P : Program) (s : State) : List Act → Option Conf
  | [] => some (.ok s)
  | [.err e t a t'] => if errs s t a t' e then some (.err e) else none
  | a :: as => match act P s a with
    | some s' => run P s' as
    | none => none

theorem run_steps {P} : ∀ {as : List Act} {s c} {s0 : Conf}, Tidy s → Steps P s0 (.ok s) → run P s as = some c → Steps P s0 c := by
  intro as
  induction as with
  | nil => intro s c s0 _ st e; cases e; exact st
  | cons a as ih =>
    intro s c s0 w st e
    unfold run at e
    split at e
    · next h => cases h
    · next h =>
      cases h
      split at e
      · next h => cases e; exact .tail st (errs_step h)
      · cases e
    · next h =>
      cases h
      split at e
      · next h => exact ih (act_tidy w h) (.tail st (act_step w h)) e
      · cases e

/-- The initial state with an empty heap, for an entry point without arguments. -/
def empty (P : Program) : State where
  heap := fun _ => {}
  hn := 0
  tasks := fun t => if t = 0 then { stack := [Frame.start P.entry (P.funcs[P.entry]?.getD default) (fun _ => [])] } else {}
  tn := 1
  glob := []

theorem empty_init {P : Program} (h : P.entry < P.funcs.size) : Init P (empty P) := by
  have e : P.funcs[P.entry]? = some (P.funcs[P.entry]?.getD default) := by rw [Array.getElem?_eq_getElem h]; rfl
  have ne1 : ∀ {a b}, ¬ Edge1 (empty P).heap a b := by
    rintro a b (⟨l, m, _⟩ | m) <;> cases m
  have ns : ∀ {c i S}, ¬ Slot (empty P).heap c i S := by
    intro c i S m; unfold Slot empty at m; simp at m
  refine ⟨⟨_, _, e, rfl, fun v a m => (by cases m), fun _ => .nobody, fun v a m => (by cases m), fun a b _ e => absurd e ne1, fun c i S b e => absurd e ns⟩,
    fun t n => by simp [empty, n], Nat.zero_lt_one, fun a b _ e => absurd e ne1, ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ m => (by cases m), fun _ _ m => (by cases m)⟩
  rintro a b (e | ⟨i, S, e, _⟩)
  · exact absurd e ne1
  · exact absurd e ns

theorem empty_tidy (P : Program) : Tidy (empty P) where
  tasks t le := by
    have : t ≠ 0 := by rintro rfl; exact absurd le (by decide : ¬ 1 ≤ 0)
    simp [empty, this]
  heap _ _ := rfl
  opn t fr k m := by
    by_cases e : t = 0
    · simp only [empty, e, if_true] at m; cases List.mem_singleton.1 m; intro o; cases o
    · simp only [empty, e, if_false] at m; cases m

/-- The error that the trace ends with. -/
def reaches (P : Program) (as : List Act) : Option ErrKind := match run P (empty P) as with
  | some (.err e) => some e
  | _ => none

/-- `Q` holds after the trace. -/
def ends (P : Program) (as : List Act) (Q : State → Bool) : Bool := match run P (empty P) as with
  | some (.ok s) => Q s
  | _ => false

theorem reaches_ok {P as e} (h : reaches P as = some e) (l : P.entry < P.funcs.size) : ∃ s, Init P s ∧ Steps P (.ok s) (.err e) := by
  unfold reaches at h; split at h
  · next h' => cases h; exact ⟨_, empty_init l, run_steps (empty_tidy P) .refl h'⟩
  · cases h

theorem ends_ok {P as Q} (h : ends P as Q = true) (l : P.entry < P.funcs.size) :
    ∃ s s', Init P s ∧ Steps P (.ok s) (.ok s') ∧ Q s' = true := by
  unfold ends at h; split at h
  · next h' => exact ⟨_, _, empty_init l, run_steps (empty_tidy P) .refl h', h⟩
  · cases h

/-- All tasks have ended. -/
def finished (s : State) : Bool := (List.range s.tn).all fun t => (s.tasks t).stack.isEmpty && (s.tasks t).more.isEmpty

end Borrowck

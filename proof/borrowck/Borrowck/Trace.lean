import Borrowck.Soundness
/-!
# Executable traces

`run P acts` replays a concrete execution, checking every side condition of the step relation. It is used
to show that error states are reachable (`trace_unsafe`) and that accepted programs do something
(`trace_reach`). It only covers some executions: one reference per field, no environment steps.
-/
namespace Borrowck

/-- One step of a concrete execution; `m` is the successor node taken. -/
inductive Act
  /-- the world calls function `g` with one known object per argument -/
  | enter (g : Nat) (args : List Addr)
  /-- allocate at address `o`; the value of argument `i` goes to field `i` -/
  | alloc (o : Addr) (m : Nat)
  | load (f : Nat) (m : Nat)
  /-- store to field `f` of object `o` -/
  | store (o : Addr) (f : Nat) (m : Nat)
  | extern (r : Addr) (m : Nat)
  /-- copy, use, escape, drop -/
  | go (m : Nat)
  | call
  | ret (m : Nat)
  /-- return to the world -/
  | retWorld
  /-- an exception that is caught by the world above frame `j` -/
  | throw (j : Nat)
deriving Repr

/-- Objects of these executions have at most this many fields. -/
def nf : Nat := 8

structure Sim where
  s : St
  /-- some objects that the world knows -/
  kl : List Addr

structure Good (σ : Sim) : Prop where
  known : ∀ r, r ∈ σ.kl → σ.s.known r
  fields : ∀ r f, nf ≤ f → (σ.s.heap r).fields f = []

def fieldRefs (h : Heap) (o : Addr) : List Addr := (List.range nf).flatMap (h o).fields

def freeList (l : LS) (a : Site) (deep : Bool) : List Addr :=
  l.val a ++ (if deep then ((l.val a).flatMap (fieldRefs l.heap)).filter (fun r => (l.heap r).buf) else [])

def freeHeap (h : Heap) (fs : List Addr) : Heap := fun r =>
  if r ∈ fs then { h r with st := .freed } else h r

theorem mem_fieldRefs {h : Heap} (g : ∀ r f, nf ≤ f → (h r).fields f = []) {o r} :
    r ∈ fieldRefs h o ↔ Edge h o r := by
  simp only [fieldRefs, List.mem_flatMap, List.mem_range, Edge]
  constructor
  · rintro ⟨f, _, m⟩; exact ⟨f, m⟩
  · rintro ⟨f, m⟩
    refine ⟨f, ?_, m⟩
    apply Classical.byContradiction
    intro n; rw [g o f (by omega)] at m; cases m

theorem mem_freeList {l : LS} (g : ∀ r f, nf ≤ f → (l.heap r).fields f = []) {a deep r} :
    r ∈ freeList l a deep ↔ FreeSet l a deep r := by
  unfold freeList FreeSet
  cases deep
  · simp
  · simp only [if_true, List.mem_append, List.mem_filter, List.mem_flatMap, mem_fieldRefs g, true_and]
    constructor
    · rintro (h | ⟨⟨o, a, b⟩, c⟩)
      · exact .inl h
      · exact .inr ⟨c, o, a, b⟩
    · rintro (h | ⟨c, o, a, b⟩)
      · exact .inl h
      · exact .inr ⟨⟨o, a, b⟩, c⟩

/-- Execute one operation of the running frame. -/
def exec1 (mb : BitSet) (l : LS) (kl : List Addr) : Op → Act → Option (LS × List Addr)
  | .alloc d buf args, .alloc o _ =>
    if (l.heap o).st = .unalloc ∧ args.length ≤ nf ∧
        (∀ x ∈ args, ∀ r ∈ l.val x, (l.heap r).buf = true → mb.testBit x = true) then
      some ({ l with
        val := setVal l.val d [o]
        heap := l.heap.new o ⟨buf, fun f => match args[f]? with | some x => l.val x | none => [], .live⟩ }, kl)
    else none
  | .copy d srcs, .go _ => some ({ l with val := setVal l.val d (srcs.flatMap l.val) }, kl)
  | .load d w, .load f _ =>
    some ({ l with val := setVal l.val d ((l.val w).flatMap fun o => (l.heap o).fields f) }, kl)
  | .store w x, .store o f _ =>
    if o ∈ l.val w ∧ f < nf ∧ (∀ r ∈ l.val x, (l.heap r).buf = true → mb.testBit x = true) then
      some ({ l with heap := l.heap.write o f (l.val x) }, kl)
    else none
  | .extern d, .extern r _ => if r ∈ kl then some ({ l with val := setVal l.val d [r] }, kl) else none
  | .use _, .go _ => some (l, kl)
  | .escape v, .go _ => some ({ l with known := fun r => l.known r ∨ r ∈ l.val v }, l.val v ++ kl)
  | .drop a deep, .go _ => some ({ l with heap := freeHeap l.heap (freeList l a deep) }, kl)
  | _, _ => none

def Act.succ : Act → Nat
  | .alloc _ m | .load _ m | .store _ _ m | .extern _ m | .go m => m
  | _ => 0

theorem exec1_sound {mb l kl op a l' kl'} (g : ∀ r f, nf ≤ f → (l.heap r).fields f = [])
    (hk : ∀ r, r ∈ kl → l.known r) (h : exec1 mb l kl op a = some (l', kl')) :
    Exec mb op l l' ∧ (∀ r f, nf ≤ f → (l'.heap r).fields f = []) ∧ (∀ r, r ∈ kl' → l'.known r) := by
  unfold exec1 at h
  split at h
  · next d buf args o _ =>
    split at h
    · next c =>
      cases h
      refine ⟨.alloc c.1 rfl rfl ?_, ?_, hk⟩
      · intro f r hr
        simp only at hr
        split at hr
        · next x e =>
          exact ⟨x, List.mem_of_getElem? e, hr, c.2.2 x (List.mem_of_getElem? e) r hr⟩
        · cases hr
      · intro r f hf
        by_cases e : r = o
        · subst e
          simp only [new_eq]
          rw [List.getElem?_eq_none (by omega)]
        · simp only [new_ne e]; exact g r f hf
    · cases h
  · cases h
    refine ⟨.copy (fun r hr => ?_), g, hk⟩
    simpa [List.mem_flatMap] using hr
  · cases h
    refine ⟨.load (fun r hr => ?_), g, hk⟩
    obtain ⟨o, a, b⟩ := List.mem_flatMap.1 hr
    exact .inr ⟨o, a, _, b⟩
  · split at h
    · next c =>
      cases h
      refine ⟨.store c.1 (fun r hr => ⟨hr, c.2.2 r hr⟩), fun r f' hf => ?_, hk⟩
      simp only [Heap.write]; split
      · have := c.2.1
        simp only; rw [if_neg (by omega)]; exact g _ f' hf
      · exact g r f' hf
    · cases h
  · split at h
    · next c =>
      cases h
      refine ⟨.extern (fun r hr => ?_), g, hk⟩
      simp at hr; subst hr; exact .base (hk _ c)
    · cases h
  · cases h; exact ⟨.use, g, hk⟩
  · cases h
    exact ⟨.escape, g, fun r hr => (List.mem_append.1 hr).elim .inr (fun h => .inl (hk r h))⟩
  · next a deep _ =>
    cases h
    refine ⟨.drop (fun r hr => ?_) (fun r hr => ?_), fun r f hf => ?_, hk⟩
    · simp only [freeHeap]; rw [if_pos ((mem_freeList g).2 hr)]
    · simp only [freeHeap]; rw [if_neg (fun h => hr ((mem_freeList g).1 h))]
    · simp only [freeHeap]; split
      · exact g r f hf
      · exact g r f hf
  · cases h

/-- The instruction that the running frame is at. -/
def cur (P : Program) (f : Frame) : Option (Func × Instr) := do
  let F ← P[f.fn]?
  let i ← F.code[f.pc]?
  return (F, i)

theorem cur_some {P f F i} (h : cur P f = some (F, i)) : P[f.fn]? = some F ∧ F.code[f.pc]? = some i := by
  unfold cur at h
  cases a : P[f.fn]? with
  | none => rw [a] at h; cases h
  | some G =>
    rw [a] at h
    cases b : G.code[f.pc]? with
    | none => simp [b] at h
    | some j => simp [b] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, b⟩

def atWorld (P : Program) (s : St) (j : Nat) : Bool := j == 0 || match cur P (s.fr j) with
  | some (_, ⟨.extern _, _⟩) => true
  | _ => false

theorem atWorld_sound {P s j} (h : atWorld P s j = true) : WorldAt P s j := by
  simp only [atWorld, Bool.or_eq_true, beq_iff_eq] at h
  refine h.imp id (fun h => ?_)
  split at h
  · next F d succs e => exact ⟨d, succs, F, cur_some e⟩
  · cases h

def enterVal (args : List Addr) : Vals
  | 0 => []
  | i + 1 => match args[i]? with | some a => [a] | none => []

def act (P : Program) (σ : Sim) (a : Act) : Option Sim :=
  match a with
  | .enter g args =>
    match P[g]? with
    | some F =>
      if atWorld P σ.s σ.s.n = true ∧ args.length = F.sig.args.length ∧ ∀ a ∈ args, a ∈ σ.kl then
        some { σ with s := { σ.s with n := σ.s.n + 1, fr := setFr σ.s.fr (σ.s.n + 1) ⟨g, 0, enterVal args⟩ } }
      else none
    | none => none
  | .call =>
    match cur P (σ.s.fr σ.s.n) with
    | some (_, ⟨.call _ g args, _⟩) =>
      if 0 < σ.s.n then
        some { σ with s := { σ.s with
          n := σ.s.n + 1, fr := setFr σ.s.fr (σ.s.n + 1) ⟨g, 0, bindArgs (σ.s.fr σ.s.n).val args⟩ } }
      else none
    | _ => none
  | .ret m =>
    match σ.s.n with
    | j + 1 =>
      match cur P (σ.s.fr (j + 1)), cur P (σ.s.fr j) with
      | some (_, ⟨.ret v, _⟩), some (_, ⟨.call d _ _, succs⟩) =>
        if 0 < j ∧ m ∈ succs then
          some { σ with s := { σ.s with
            n := j
            fr := setFr σ.s.fr j ⟨(σ.s.fr j).fn, m, setVal (σ.s.fr j).val d ((σ.s.fr (j + 1)).val v)⟩ } }
        else none
      | _, _ => none
    | 0 => none
  | .retWorld =>
    match cur P (σ.s.fr σ.s.n) with
    | some (_, ⟨.ret v, _⟩) =>
      if 0 < σ.s.n ∧ atWorld P σ.s (σ.s.n - 1) = true then
        some ⟨{ σ.s with n := σ.s.n - 1, known := fun r => σ.s.known r ∨ r ∈ (σ.s.fr σ.s.n).val v },
          (σ.s.fr σ.s.n).val v ++ σ.kl⟩
      else none
    | _ => none
  | .throw j =>
    match cur P (σ.s.fr σ.s.n) with
    | some (_, i) =>
      if j < σ.s.n ∧ atWorld P σ.s j = true then
        some ⟨{ σ.s with n := j, known := fun r => σ.s.known r ∨ ∃ v, v ∈ i.op.uses ∧ r ∈ (σ.s.fr σ.s.n).val v },
          i.op.uses.flatMap (σ.s.fr σ.s.n).val ++ σ.kl⟩
      else none
    | none => none
  | a =>
    match cur P (σ.s.fr σ.s.n) with
    | some (F, i) =>
      if 0 < σ.s.n ∧ a.succ ∈ i.succs then
        match exec1 F.mayBuf σ.s.ls σ.kl i.op a with
        | some (l, kl) => some ⟨⟨σ.s.n, setFr σ.s.fr σ.s.n ⟨(σ.s.fr σ.s.n).fn, a.succ, l.val⟩, l.heap, l.known⟩, kl⟩
        | none => none
      else none
    | none => none

theorem act_sound {P σ a σ'} (g : Good σ) (h : act P σ a = some σ') :
    Step P (.ok σ.s) (.ok σ'.s) ∧ Good σ' := by
  have gen : ∀ {F i l kl}, cur P (σ.s.fr σ.s.n) = some (F, i) → (0 < σ.s.n ∧ a.succ ∈ i.succs) →
      exec1 F.mayBuf σ.s.ls σ.kl i.op a = some (l, kl) →
      let σ' : Sim := ⟨⟨σ.s.n, setFr σ.s.fr σ.s.n ⟨(σ.s.fr σ.s.n).fn, a.succ, l.val⟩, l.heap, l.known⟩, kl⟩
      Step P (.ok σ.s) (.ok σ'.s) ∧ Good σ' := by
    intro F i l kl c1 c2 e
    obtain ⟨x, y, z⟩ := exec1_sound (l := σ.s.ls) g.fields g.known e
    obtain ⟨p, q⟩ := cur_some c1
    exact ⟨.op c2.1 p q x c2.2, ⟨z, y⟩⟩
  unfold act at h
  split at h
  · next gn args =>
    split at h
    · next F hF =>
      split at h
      · next c =>
        cases h
        refine ⟨.enter (atWorld_sound c.1) hF (fun v r hr => ?_), ⟨g.known, g.fields⟩⟩
        cases v with
        | zero => simp [enterVal] at hr
        | succ i =>
          simp only [enterVal] at hr
          split at hr
          · next a e =>
            simp at hr; subst hr
            obtain ⟨l, _⟩ := List.getElem?_eq_some_iff.1 e
            exact ⟨⟨Nat.succ_pos _, by rw [← c.2.1]; exact l⟩, .base (g.known _ (c.2.2 _ (List.mem_of_getElem? e)))⟩
          · cases hr
      · cases h
    · cases h
  · split at h
    · next F d gn args succs e =>
      split at h
      · next c =>
        cases h
        exact ⟨.call c ⟨F, cur_some e⟩, ⟨g.known, g.fields⟩⟩
      · cases h
    · cases h
  · split at h
    · next j hj =>
      split at h
      · next F v succs' F' d gn args succs e1 e2 =>
        split at h
        · next c =>
          cases h
          have e1' : cur P (σ.s.fr σ.s.n) = some (F, ⟨.ret v, succs'⟩) := by rw [hj]; exact e1
          exact ⟨.ret hj c.1 ⟨_, cur_some e1'⟩ ⟨_, cur_some e2⟩ c.2 (fun r hr => by rw [hj]; exact hr),
            ⟨g.known, g.fields⟩⟩
        · cases h
      · cases h
    · cases h
  · split at h
    · next F v succs e =>
      split at h
      · next c =>
        cases h
        exact ⟨.retWorld (by omega) (atWorld_sound c.2) ⟨_, cur_some e⟩, ⟨fun r hr =>
          (List.mem_append.1 hr).elim .inr (fun h => .inl (g.known r h)), g.fields⟩⟩
      · cases h
    · cases h
  · split at h
    · next F i e =>
      split at h
      · next c =>
        cases h
        exact ⟨.throw c.1 (atWorld_sound c.2) ⟨_, cur_some e⟩, ⟨fun r hr =>
          (List.mem_append.1 hr).elim (fun h => .inr (by simpa [List.mem_flatMap] using h)) (fun h => .inl (g.known r h)),
          g.fields⟩⟩
      · cases h
    · cases h
  · split at h
    · next F i e =>
      split at h
      · next c =>
        split at h
        · next l kl e' => cases h; exact gen e c e'
        · cases h
      · cases h
    · cases h

/-- Does the pending operation touch, or free, an object that is not live? -/
def bad (P : Program) (σ : Sim) : Bool :=
  let l := σ.s.ls
  let dead (r : Addr) : Bool := decide ((l.heap r).st ≠ .live)
  decide (0 < σ.s.n) && match cur P (σ.s.fr σ.s.n) with
  | some (_, i) => match i.op with
    | .load _ w => (l.val w).any dead
    | .store w _ => (l.val w).any dead
    | .use vs => vs.any fun v => (l.val v).any dead
    | .call _ _ args => args.any fun v => (l.val v).any dead
    | .drop a deep => (freeList l a deep).any dead
    | _ => false
  | none => false

/-- Or can the world? It follows `path`, a list of fields, from a known object. -/
def badWorld (σ : Sim) : List Addr → Bool
  | [] => false
  | r :: rs => decide (r ∈ σ.kl) && go r rs
where
  go (r : Addr) : List Addr → Bool
    | [] => decide ((σ.s.heap r).st ≠ .live)
    | r' :: rs => decide (r' ∈ fieldRefs σ.s.heap r) && go r' rs

theorem bad_sound {P σ} (g : Good σ) (h : bad P σ = true) : Step P (.ok σ.s) .err := by
  unfold bad at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n, h⟩ := h
  split at h
  · next F i e =>
    have ia : instrAt P (σ.s.fr σ.s.n) i := ⟨F, cur_some e⟩
    split at h
    all_goals (try cases h)
    all_goals next eq =>
      simp only [List.any_eq_true, decide_eq_true_eq] at h
      first
      | (obtain ⟨r, a, b⟩ := h; exact .opErr n ia (by rw [eq]; exact .load a b))
      | (obtain ⟨r, a, b⟩ := h; exact .opErr n ia (by rw [eq]; exact .store a b))
      | (obtain ⟨v, c, r, a, b⟩ := h; exact .opErr n ia (by rw [eq]; exact .use c a b))
      | (obtain ⟨v, c, r, a, b⟩ := h; exact .opErr n ia (by rw [eq]; exact .call c a b))
      | (obtain ⟨r, a, b⟩ := h
         exact .opErr n ia (by rw [eq]; exact .drop ((mem_freeList (l := σ.s.ls) g.fields).1 a) b))
  · cases h

theorem badWorld_sound {P σ path} (g : Good σ) (h : badWorld σ path = true) : Step P (.ok σ.s) .err := by
  have go : ∀ rs r, KR σ.s.heap σ.s.known r → badWorld.go σ r rs = true → Step P (.ok σ.s) .err := by
    intro rs
    induction rs with
    | nil => intro r k h; exact .envErr k (by simpa [badWorld.go, Live] using h)
    | cons r' rs ih =>
      intro r k h
      simp only [badWorld.go, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ih r' (.step k ((mem_fieldRefs g.fields).1 h.1)) h.2
  cases path with
  | nil => cases h
  | cons r rs =>
    simp only [badWorld, Bool.and_eq_true, decide_eq_true_eq] at h
    exact go rs r (.base (g.known r h.1)) h.2

/-- Initially the world knows the objects 100 and 101, which are empty. -/
def start : Sim where
  s := {
    n := 0
    fr := fun _ => ⟨0, 0, fun _ => []⟩
    heap := fun r => ⟨false, fun _ => [], if r = 100 ∨ r = 101 then .live else .unalloc⟩
    known := fun r => r = 100 ∨ r = 101 }
  kl := [100, 101]

theorem start_good : Good start := ⟨fun r h => by simpa [start] using h, fun _ _ _ => rfl⟩

theorem start_init : Init start.s := by
  refine ⟨rfl, fun r h => ?_, fun r h => ?_, fun r r' _ ⟨f, h⟩ => by cases h⟩
  · have h : r = 100 ∨ r = 101 := h
    simp [Live, start, h]
  · apply Classical.byContradiction
    intro n
    have n : ¬ (r = 100 ∨ r = 101) := n
    simp [start, n] at h

def run (P : Program) : List Act → Sim → Option Sim
  | [], σ => some σ
  | a :: as, σ => match act P σ a with
    | some σ' => run P as σ'
    | none => none

theorem run_sound {P as σ σ'} (g : Good σ) (h : run P as σ = some σ') {c} (st : Steps P c (.ok σ.s)) :
    Steps P c (.ok σ'.s) ∧ Good σ' := by
  induction as generalizing σ with
  | nil => cases h; exact ⟨st, g⟩
  | cons a as ih =>
    unfold run at h
    split at h
    · next e => obtain ⟨x, y⟩ := act_sound g e; exact ih y h (st.tail x)
    · cases h

/-- The execution `as` ends just before an error; `path` is the world's way to it, or empty if the program
itself makes it. -/
def errs (P : Program) (as : List Act) (path : List Addr) : Bool := match run P as start with
  | some σ => if path.isEmpty then bad P σ else badWorld σ path
  | none => false

theorem trace_unsafe {P as path} (h : errs P as path = true) : ¬ Safe P := by
  intro s
  unfold errs at h
  split at h
  · next σ e =>
    obtain ⟨x, y⟩ := run_sound start_good e .refl
    split at h
    · exact s _ start_init (x.tail (bad_sound y h))
    · exact s _ start_init (x.tail (badWorld_sound y h))
  · cases h

/-- No certificate makes the checker accept a program with an error. -/
theorem trace_rejected {P as path} (h : errs P as path = true) (cs : Certificate) : check P cs = false := by
  cases e : check P cs with
  | false => rfl
  | true => exact absurd (check_sound e) (trace_unsafe h)

theorem trace_reach {P as σ} (h : run P as start = some σ) : Steps P (.ok start.s) (.ok σ.s) :=
  (run_sound start_good h .refl).1

end Borrowck

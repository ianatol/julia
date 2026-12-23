import Borrowck.Extract
/-!
# Soundness of the checker

`check_sound`: if every function body checks against its own signature, assuming the signatures of the
others, then no reachable state of the whole program (with arbitrary mutual recursion, and an adversarial
world) is an error.
-/
namespace Borrowck
open Classical

/-! ## Static facts of a frame -/

section
variable {P : Program} {cs : Certificate} (hc : ∀ g, Closed (certOf P cs g))

def opAt (P : Program) (f : Frame) : Option Op := (P[f.fn]?.bind (·.code[f.pc]?)).map (·.op)

/-- `Esc` once the pending operation has had its effect. -/
def escS (P : Program) (cs : Certificate) (f : Frame) : BitSet :=
  match opAt P f with
  | some op => escAfter P (certOf P cs f.fn) ((certOf P cs f.fn).E f.pc) op
  | none => (certOf P cs f.fn).E f.pc

def argsAt (P : Program) (f : Frame) : List Var :=
  match opAt P f with
  | some (.call _ _ args) => args
  | _ => []

/-- For the running frame. -/
def topStat (f : Frame) : Stat where
  L v := mem ((certOf P cs f.fn).L v)
  C a b := a ≠ 0 ∧ mem ((certOf P cs f.fn).C a) b
  B a := mem ((certOf P cs f.fn).B a)
  H a := mem ((certOf P cs f.fn).H a)
  E := mem ((certOf P cs f.fn).E f.pc)
  V := mem ((certOf P cs f.fn).V f.pc)
  O := mem ((certOf P cs f.fn).O f.pc)
  D := mem ((certOf P cs f.fn).D f.pc)
  P i t := (∃ a, (argsAt P f)[i]? = some a ∧ mem ((certOf P cs f.fn).L a) t) ∨ (t = 0 ∧ AtWorld P f)
  closed v a b m c := hc f.fn v a b m c.2
  closedP _ a b := fun h c => h.elim (fun ⟨v, h, m⟩ => .inl ⟨v, h, hc f.fn v a b m c.2⟩)
    (fun h => absurd h.1 c.1)

/-- For a frame suspended at a call, or at an `extern` while the world calls back. In the latter case the
"arguments" of the frame above are external. -/
def stat (f : Frame) : Stat := (topStat hc f).setE (mem (escS P cs f))

theorem instrAt_op {f i} (h : instrAt P f i) : opAt P f = some i.op := by
  obtain ⟨F, a, b⟩ := h
  simp [opAt, a, b]

/-- The frame will not return normally. -/
def DM (P : Program) (cs : Certificate) (f : Frame) : Prop := (certOf P cs f.fn).X f.pc = true

/-- The invariant of a machine in which only frames that were called by the world may be doomed. -/
structure SInv (s : St) (g : Gh) : Prop where
  low : Low g s.n s.heap s.known (fun j => stat hc (s.fr j)) (fun j => (s.fr j).val)
  top : 0 < s.n → FInv g s.n s.heap (topStat hc (s.fr s.n)) (s.fr s.n).val
  calls : ∀ j, 0 < j → j < s.n →
    (∃ d args succs, instrAt P (s.fr j) ⟨.call d (s.fr (j + 1)).fn args, succs⟩) ∨ AtWorld P (s.fr j)
  nd : ∀ j, 0 < j → j + 1 < s.n → DM P cs (s.fr (j + 1)) → AtWorld P (s.fr j)
end

/-- The same for the running frame. -/
def NT (P : Program) (cs : Certificate) (s : St) : Prop :=
  ∀ j, 0 < j → s.n = j + 1 → DM P cs (s.fr (j + 1)) → AtWorld P (s.fr j)

/-- The running frame was called by the world. -/
def Bot (P : Program) (s : St) : Prop := ∀ j, s.n = j + 1 → WorldAt P s j

variable {P : Program} {cs : Certificate} {g : Gh} {n : Nat} {h : Heap} {known : Addr → Prop}

theorem Low.congr {M M' : Nat → Stat} {val val' : Nat → Vals} (L : Low g n h known M val)
    (e : ∀ j, 0 < j → j < n → M' j = M j ∧ val' j = val j) : Low g n h known M' val' where
  glob := L.glob
  frame j h0 hj := by rw [(e j h0 hj).1, (e j h0 hj).2]; exact L.frame j h0 hj
  link0 := L.link0
  link j h0 hj := by rw [(e j h0 hj).1]; exact L.link j h0 hj

theorem Low.setKnown {M val} (L : Low g n h known M val) {k' : Addr → Prop} (hk : ∀ r, k' r → g.K 0 r) :
    Low g n h k' M val :=
  { L with glob := { L.glob with world := hk } }

theorem setFr_ne {fr n f j} (e : j ≠ n) : setFr fr n f j = fr j := by simp [setFr, e]
theorem setFr_eq {fr n f} : setFr fr n f n = f := by simp [setFr]

theorem ValOK.plain {j M d rs} (hO : ¬ M.O d)
    (hv : M.V d → ∀ r, Reach h (· ∈ rs) r → Live h r ∧ g.δ r ≤ j ∧ Cov g j M.E M.H (M.L d) r) :
    ValOK g j h M d rs :=
  ⟨hv, fun x => absurd x hO, fun _ x => absurd x hO⟩

section main
variable {ck : check P cs = true}

abbrev tst (ck : check P cs = true) (f : Frame) : Stat := topStat (closedOf ck) f
abbrev sst (ck : check P cs = true) (f : Frame) : Stat := stat (closedOf ck) f
abbrev SI (ck : check P cs = true) (s : St) : Prop := ∃ g, SInv (closedOf ck) s g

/-- Move the running frame to a successor; `op` is not a drop. -/
theorem finish {j f i m val'} (hi : instrAt P f i) (ok : SuccOK P (certOf P cs f.fn)
      f.pc i.op m) (I : FInv g j h (sst ck f) f.val)
    (hv : ∀ v, (val' v = f.val v ∧ v ∉ i.op.defs) ∨ ValOK g j h (tst ck ⟨f.fn, m, val'⟩) v (val' v))
    (gen : ∀ a, ownGen P i.op a = true → a ∈ i.op.defs) :
    FInv g j h (tst ck ⟨f.fn, m, val'⟩) val' := by
  have e : escS P cs f = escAfter P (certOf P cs f.fn) ((certOf P cs f.fn).E f.pc) i.op := by
    unfold escS; rw [instrAt_op hi]
  have J : FInv g j h { sst ck f with
      E := mem ((certOf P cs f.fn).E m), V := mem ((certOf P cs f.fn).V m)
      O := mem ((certOf P cs f.fn).O m), D := mem ((certOf P cs f.fn).D m) } val' := by
    refine I.move (fun t ht => ok.esc t (e ▸ ht)) (fun v => ?_)
    rcases hv v with ⟨a, b⟩ | c
    · refine .inl ⟨a, fun x => (ok.live v x).1.resolve_right b, fun x => ?_, fun x y => ?_⟩
      · exact ((ok.own v x).resolve_left (fun z => b (gen v z))).1
      · exact ((ok.deep v x y).resolve_left (fun z => b (gen v z))).1
    · exact .inr ⟨c.vals, c.own, c.deep⟩
  exact ⟨J.vals, J.own, J.deep⟩

theorem FInv.esc {j M val} {E' : Site → Prop} (I : FInv g j h M val) (hE : ∀ t, M.E t → E' t) :
    FInv g j h (M.setE E') val := by
  have J := I.move (V' := M.V) (O' := M.O) (D' := M.D) (val' := val) hE
    (fun v => .inl ⟨rfl, id, id, fun _ => id⟩)
  exact ⟨J.vals, J.own, J.deep⟩

theorem gen_defs {op a} (h : ownGen P op a = true) : a ∈ op.defs := by
  unfold ownGen at h; split at h
  · simp at h; simp [Op.defs, h]
  · simp at h; simp [Op.defs, h.1]
  · cases h

/-- Rebuild the invariant after the running frame moved. -/
theorem SInv.stepTop {s : St} {g'} {f' h' k'} (S : SInv (closedOf ck) s g) (fn : f'.fn = (s.fr s.n).fn)
    (L : Low g' s.n h' k' (fun j => sst ck (s.fr j)) (fun j => (s.fr j).val))
    (T : 0 < s.n → FInv g' s.n h' (tst ck f') f'.val) :
    SI ck ⟨s.n, setFr s.fr s.n f', h', k'⟩ := by
  refine ⟨g', L.congr (fun j _ hj => ?_), fun h0 => ?_, fun j h0 hj => ?_, fun j h0 hj => ?_⟩
  · simp [setFr_ne (Nat.ne_of_lt hj)]
  · simp only [setFr_eq]; exact T h0
  · refine (S.calls j h0 hj).imp (fun ⟨d, args, succs, c⟩ => ⟨d, args, succs, ?_⟩)
      (fun h => by simp only [setFr_ne (Nat.ne_of_lt hj)]; exact h)
    simp only [setFr_ne (Nat.ne_of_lt hj)]
    by_cases e : j + 1 = s.n
    · rw [e, setFr_eq, fn, ← e]; exact c
    · rw [setFr_ne e]; exact c
  · have hj : j + 1 < s.n := hj
    simp only [setFr_ne (Nat.ne_of_lt hj), setFr_ne (show j ≠ s.n by omega)]; exact S.nd j h0 hj

/-! ## The running operation -/

/-- Everything known when the running frame is about to execute `i`. -/
structure Ctx (ck : check P cs = true) (s : St) (g : Gh) (F : Func) (i : Instr) : Prop where
  S : SInv (closedOf ck) s g
  h0 : 0 < s.n
  hF : P[(s.fr s.n).fn]? = some F
  hi : F.code[(s.fr s.n).pc]? = some i
  nt : NT P cs s

variable {s : St} {F : Func} {i : Instr}

theorem Ctx.ia (x : Ctx ck s g F i) : instrAt P (s.fr s.n) i := ⟨F, x.hF, x.hi⟩
theorem Ctx.fo (x : Ctx ck s g F i) : FuncOK P F (certOf P cs (s.fr s.n).fn) := funcOK (check_func ck x.hF)
theorem Ctx.io (x : Ctx ck s g F i) : InstrOK P F (certOf P cs (s.fr s.n).fn) (s.fr s.n).pc i := x.fo.at x.hi
theorem Ctx.T (x : Ctx ck s g F i) : FInv g s.n s.heap (tst ck (s.fr s.n)) (s.fr s.n).val := x.S.top x.h0

theorem Ctx.escS_eq (x : Ctx ck s g F i) : escS P cs (s.fr s.n) =
    escAfter P (certOf P cs (s.fr s.n).fn) ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc) i.op := by
  unfold Borrowck.escS; rw [instrAt_op x.ia]

theorem escS_mono {f t} (m : mem ((certOf P cs f.fn).E f.pc) t) : mem (escS P cs f) t := by
  unfold escS; split
  · exact escAfter_mono m
  · exact m

theorem Ctx.T' (x : Ctx ck s g F i) : FInv g s.n s.heap (sst ck (s.fr s.n)) (s.fr s.n).val :=
  x.T.esc (fun _ => escS_mono)

theorem Ctx.use (x : Ctx ck s g F i) {v} (hv : v ∈ i.op.uses) {r}
    (hr : Reach s.heap (· ∈ (s.fr s.n).val v) r) :
    Live s.heap r ∧ g.δ r ≤ s.n ∧ Cov g s.n (tst ck (s.fr s.n)).E (tst ck (s.fr s.n)).H
      ((tst ck (s.fr s.n)).L v) r := x.T.vals v (x.io.uses v hv) r hr

theorem Ctx.e0 (x : Ctx ck s g F i) : mem ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc) 0 := x.io.e0

/-- An operation that only assigns variables, none of which it owns. -/
theorem Ctx.assign (x : Ctx ck s g F i) {m val'} (hm : m ∈ i.succs) (hg : ∀ a, ownGen P i.op a = false)
    (hv : ∀ v, (val' v = (s.fr s.n).val v ∧ v ∉ i.op.defs) ∨ (v ∈ i.op.defs ∧
      ∀ r, Reach s.heap (· ∈ val' v) r → Live s.heap r ∧ g.δ r ≤ s.n ∧
        Cov g s.n (tst ck (s.fr s.n)).E (tst ck (s.fr s.n)).H ((tst ck (s.fr s.n)).L v) r)) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, val'⟩, s.heap, s.known⟩ := by
  refine x.S.stepTop rfl x.S.low (fun _ => ?_)
  refine finish x.ia (x.io.succ m hm) x.T' (fun v => ?_) (fun a => gen_defs)
  rcases hv v with a | ⟨d, c⟩
  · exact .inl a
  · refine .inr (ValOK.plain ?_ (fun _ r hr => ?_))
    · intro o
      rcases (x.io.succ m hm).own v o with q | q
      · rw [hg v] at q; cases q
      · exact q.2.1 d
    · obtain ⟨p, q, t⟩ := c r hr
      exact ⟨p, q, t.mono (fun t ht => (x.io.succ m hm).esc t (escAfter_mono ht)) (fun _ => id)⟩

/-- A value made of parts of the values of some used variables. -/
theorem Ctx.part (x : Ctx ck s g F i) {rs : List Addr} {vs : List Var} {d : Var}
    (hu : ∀ v, v ∈ vs → v ∈ i.op.uses) 
    (hs : ∀ v, v ∈ vs → ∀ t, mem ((certOf P cs (s.fr s.n).fn).L v) t → mem ((certOf P cs (s.fr s.n).fn).L d) t)
    (hr : ∀ r, r ∈ rs → ∃ v, v ∈ vs ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r) :
    ∀ r, Reach s.heap (· ∈ rs) r → Live s.heap r ∧ g.δ r ≤ s.n ∧
        Cov g s.n (tst ck (s.fr s.n)).E (tst ck (s.fr s.n)).H ((tst ck (s.fr s.n)).L d) r := by
  intro r h
  have : ∃ v, v ∈ vs ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r := by
    induction h with
    | base h => exact hr _ h
    | step _ e ih => obtain ⟨v, a, b⟩ := ih; exact ⟨v, a, b.step e⟩
  obtain ⟨v, a, b⟩ := this
  obtain ⟨p, q, c⟩ := x.use (hu v a) b
  exact ⟨p, q, c.mono (fun _ => id) (hs v a)⟩

theorem setVal_cases (val : Vals) (d rs v) :
    (setVal val d rs v = val v ∧ v ≠ d) ∨ (v = d ∧ setVal val d rs v = rs) := by
  by_cases e : v = d
  · exact .inr ⟨e, by simp [setVal, e]⟩
  · exact .inl ⟨by simp [setVal, e], e⟩

/-- Assignment of a single variable. -/
theorem Ctx.assign1 (x : Ctx ck s g F i) {m d rs} (hm : m ∈ i.succs) (hg : ∀ a, ownGen P i.op a = false)
    (hd : i.op.defs = [d])
    (hv : ∀ r, Reach s.heap (· ∈ rs) r → Live s.heap r ∧ g.δ r ≤ s.n ∧
        Cov g s.n (tst ck (s.fr s.n)).E (tst ck (s.fr s.n)).H ((tst ck (s.fr s.n)).L d) r) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d rs⟩, s.heap, s.known⟩ := by
  refine x.assign hm hg (fun v => ?_)
  rcases setVal_cases (s.fr s.n).val d rs v with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, by rw [hd]; simpa using b⟩
  · subst a; rw [b]; exact .inr ⟨by rw [hd]; simp, hv⟩

/-- An operation that changes no variable. -/
theorem Ctx.keep (x : Ctx ck s g F i) {m g' h' k'} (hm : m ∈ i.succs)
    (L : Low g' s.n h' k' (fun j => sst ck (s.fr j)) (fun j => (s.fr j).val))
    (T : FInv g' s.n h' (sst ck (s.fr s.n)) (s.fr s.n).val) (hd : i.op.defs = []) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, (s.fr s.n).val⟩, h', k'⟩ := by
  refine x.S.stepTop rfl L (fun _ => ?_)
  exact finish x.ia (x.io.succ m hm) T (fun v => .inl ⟨rfl, by rw [hd]; simp⟩) (fun a => gen_defs)

theorem step_copy (x : Ctx ck s g F i) {m d srcs rs} (e : i.op = .copy d srcs) (hm : m ∈ i.succs)
    (hr : ∀ r, r ∈ rs → ∃ v, v ∈ srcs ∧ r ∈ (s.fr s.n).val v) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d rs⟩, s.heap, s.known⟩ := by
  have o := x.io.op; rw [e] at o; simp only [checkOp, List.all_eq_true] at o
  refine x.assign1 hm (by rw [e]; intro _; rfl) (by rw [e]; rfl) ?_
  exact x.part (vs := srcs) (by rw [e]; exact fun _ => id) (fun v hv t => sub_mem (o v hv))
    (fun r h => let ⟨v, a, b⟩ := hr r h; ⟨v, a, .base b⟩)

theorem step_load (x : Ctx ck s g F i) {m d w rs} (e : i.op = .load d w) (hm : m ∈ i.succs)
    (hr : ∀ r, r ∈ rs → r ∈ (s.fr s.n).val w ∨ ∃ o, o ∈ (s.fr s.n).val w ∧ Edge s.heap o r) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d rs⟩, s.heap, s.known⟩ := by
  have o := x.io.op; rw [e] at o; simp only [checkOp] at o
  refine x.assign1 hm (by rw [e]; intro _; rfl) (by rw [e]; rfl) ?_
  refine x.part (vs := [w]) (by rw [e]; exact fun _ => id) (fun v hv t => ?_) (fun r h => ?_)
  · simp at hv; subst hv; exact sub_mem o
  · refine ⟨w, by simp, ?_⟩
    rcases hr r h with h | ⟨o, a, b⟩
    · exact .base h
    · exact .step (.base a) b

theorem step_extern (x : Ctx ck s g F i) {m d rs} (e : i.op = .extern d) (hm : m ∈ i.succs)
    (hr : ∀ r, r ∈ rs → KR s.heap s.known r) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d rs⟩, s.heap, s.known⟩ := by
  have o := x.io.op; rw [e] at o
  have G := x.S.low.glob
  refine x.assign1 hm (by rw [e]; intro _; rfl) (by rw [e]; rfl) (fun r h => ?_)
  have k0 : g.K 0 r := Reach.inside (G.closed 0 (Nat.zero_le _)) (fun r h => G.kr (hr r h)) h
  have k := G.k0 s.n (Nat.le_refl _) r k0
  refine ⟨G.live _ (Nat.le_refl _) r k, G.vis _ (Nat.le_refl _) r k, .inr k, fun _ =>
    ⟨0, o, x.e0, .inl ⟨fun j hj _ => G.k0 j (Nat.le_of_lt hj) r k0, fun i hi => ?_⟩⟩⟩
  simp only [topStat, x.fo.h0] at hi; exact not_mem_zero hi

theorem step_phi (x : Ctx ck s g F i) {m ms val'} (e : i.op = .phi ms) (hm : m ∈ i.succs)
    (h1 : ∀ v, (∀ m, m ∈ ms → m.1 ≠ v) → val' v = (s.fr s.n).val v)
    (h2 : ∀ v, (∃ m, m ∈ ms ∧ m.1 = v) →
        ∃ m, m ∈ ms ∧ m.1 = v ∧ ∀ r, r ∈ val' v → ∃ x, x ∈ m.2 ∧ r ∈ (s.fr s.n).val x) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, val'⟩, s.heap, s.known⟩ := by
  have o := x.io.op; rw [e] at o; simp only [checkOp, List.all_eq_true] at o
  refine x.assign hm (by rw [e]; intro _; rfl) (fun v => ?_)
  have hd : v ∈ i.op.defs ↔ ∃ m, m ∈ ms ∧ m.1 = v := by rw [e]; simp [Op.defs]
  by_cases c : ∃ m, m ∈ ms ∧ m.1 = v
  · obtain ⟨m', a, b, c'⟩ := h2 v c
    refine .inr ⟨hd.2 c, ?_⟩
    refine x.part (vs := m'.2) (fun u hu => ?_) (fun u hu t => ?_) 
      (fun r h => let ⟨v, a, b⟩ := c' r h; ⟨v, a, .base b⟩)
    · rw [e]; simp only [Op.uses, List.mem_flatMap]; exact ⟨m', a, hu⟩
    · rw [← b]; exact sub_mem (o m' a u hu)
  · exact .inl ⟨h1 v (fun m a b => c ⟨m, a, b⟩), fun d => c (hd.1 d)⟩

theorem step_use (x : Ctx ck s g F i) {m vs} (e : i.op = .use vs) (hm : m ∈ i.succs) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, (s.fr s.n).val⟩, s.heap, s.known⟩ :=
  x.keep hm x.S.low x.T' (by rw [e]; rfl)

/-! ### Allocation -/

theorem step_allocImmortal (x : Ctx ck s g F i) {m d buf args} (e : i.op = .alloc d buf args)
    (hm : m ∈ i.succs) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d []⟩, s.heap, s.known⟩ := by
  refine x.S.stepTop rfl x.S.low (fun _ => ?_)
  refine finish x.ia (x.io.succ m hm) x.T' (fun v => ?_) (fun a => gen_defs)
  rcases setVal_cases (s.fr s.n).val d [] v with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, by rw [e]; simpa [Op.defs] using b⟩
  · subst a; simp only [b]
    refine .inr ⟨fun _ r h => ?_, fun _ r h => by simp at h, fun _ _ _ _ o h => by simp at h⟩
    exact absurd (Reach.inside (K := fun _ => False) (fun _ _ => False.elim) (fun r h => by simp at h) h) id

theorem step_alloc (x : Ctx ck s g F i) {m d buf args o ob} (e : i.op = .alloc d buf args)
    (hm : m ∈ i.succs) (hu : (s.heap o).st = .unalloc) (hl : ob.st = .live)
    (hr : ∀ f r, r ∈ ob.fields f →
        ∃ v, v ∈ args ∧ r ∈ (s.fr s.n).val v ∧ ((s.heap r).buf = true → mem F.mayBuf v)) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, setVal (s.fr s.n).val d [o]⟩,
      s.heap.new o ob, s.known⟩ := by
  have c := x.io.op; rw [e] at c
  simp only [checkOp, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.or_eq_true,
    Bool.not_eq_true'] at c
  obtain ⟨⟨d0, dd⟩, ca⟩ := c
  have us : ∀ v, v ∈ args → v ∈ i.op.uses := by rw [e]; exact fun _ => id
  have G := x.S.low.glob
  have cl := closedOf ck (s.fr s.n).fn
  have ok : NewOK g s.n s.heap ob False := ⟨hl, fun f r h => by
    obtain ⟨v, a, b, _⟩ := hr f r h
    obtain ⟨p, q, _⟩ := x.use (us v a) (.base b)
    exact ⟨p, q, False.elim⟩⟩
  have L := x.S.low.new (t := d) hu ok
  have T := x.T'.new (ob := ob) (w := False) (t := d) G hu
  have go : ∀ {E H S}, S d → Cov (newGh g s.n o False d) s.n E H S o := by
    intro E H S hS
    refine ⟨.inl ?_, fun k => ?_⟩
    · simp [newGh, d0, hS]
    · rcases k with k | k
      · exact absurd rfl (new_live hu (G.live _ (Nat.le_refl _) o k))
      · exact k.1.elim
  have δo : (newGh g s.n o False d).δ o = s.n := by simp [newGh]
  -- what the new object reaches
  have re : ∀ r, Reach (s.heap.new o ob) (· ∈ [o]) r →
      r = o ∨ ∃ v, v ∈ args ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r := by
    intro r h
    induction h with
    | base h => simp at h; exact .inl h
    | step _ he ih =>
      rcases ih with ih | ⟨v, a, b⟩
      · subst ih
        obtain ⟨f, he⟩ := he
        rw [new_eq] at he
        obtain ⟨v, a, b, _⟩ := hr f _ he
        exact .inr ⟨v, a, .base b⟩
      · exact .inr ⟨v, a, b.step ((new_edge (new_live hu (x.use (us v a) b).1)).1 he)⟩
  refine x.S.stepTop rfl (L.setKnown (fun r k => .inl (G.world r k))) (fun _ => ?_)
  refine finish x.ia (x.io.succ m hm) T (fun v => ?_) (fun a => gen_defs)
  rcases setVal_cases (s.fr s.n).val d [o] v with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨a, by rw [e]; simpa [Op.defs] using b⟩
  · subst a; simp only [b]
    have lo : Live (s.heap.new o ob) o := by unfold Live; rw [new_eq]; exact hl
    have esc : ∀ t, mem ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc) t →
        mem ((certOf P cs (s.fr s.n).fn).E m) t := fun t ht => (x.io.succ m hm).esc t (escAfter_mono ht)
    refine .inr ⟨fun _ r h => ?_, fun _ r h => ?_, fun _ _ _ _ o' h r he hf => ?_⟩
    · rcases re r h with q | ⟨u, a, b⟩
      · subst q; exact ⟨lo, by rw [δo]; exact Nat.le_refl _, go dd⟩
      · obtain ⟨p, q, c⟩ := x.use (us u a) b
        have ne := new_live hu p
        unfold Live; rw [new_ne ne, newGh_δ ne]
        exact ⟨p, q, newGh_cov ne (c.mono esc (fun t ht => cl v v t dd (sub_mem (ca u a).1 ht)))⟩
    · simp at h; subst h
      refine ⟨lo, by rw [δo]; exact Nat.le_refl _, by simp [newGh], d0, fun k => ?_⟩
      exact ((go (S := fun t => t = v) (E := fun _ => False) (H := fun _ _ => False) rfl).2 k).elim
        (fun _ h => h.2.1.elim)
    · simp at h; subst h
      obtain ⟨f, he⟩ := he
      rw [new_eq] at he
      obtain ⟨u, a, b, bb⟩ := hr f _ he
      obtain ⟨p, q, c⟩ := x.use (us u a) (.base b)
      have ne := new_live hu p
      unfold Live; rw [new_ne ne]
      rw [new_ne ne] at hf
      have mb : mem F.mayBuf u := bb hf
      have sb := (ca u a).2.resolve_left (by unfold mem at mb; rw [mb]; simp)
      have c' := newGh_cov (n := s.n) (w := False) (t := v) ne
        (c.mono esc (fun t ht => sub_mem sb ht))
      exact ⟨p, c'.1.imp (fun z => ⟨z.1, .inr z.2⟩) id,
        fun k => let ⟨t, x, y, _⟩ := c'.2 k; ⟨t, .inr x, y⟩⟩

/-! ### Drop -/

theorem freeSet (x : Ctx ck s g F i) {a deep} (e : i.op = .drop a deep) {r}
    (f : FreeSet s.ls a deep r) :
    Live s.heap r ∧ g.δ r = s.n ∧ ¬ g.K s.n r ∧ g.T s.n r ≠ 0 ∧
      mem (freed (certOf P cs (s.fr s.n).fn) i.op) (g.T s.n r) := by
  have c := x.io.op; rw [e] at c
  simp only [checkOp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
  obtain ⟨⟨oa, da⟩, dj⟩ := c
  rw [e]
  have G := x.S.low.glob
  have ma : mem (freed (certOf P cs (s.fr s.n).fn) (.drop a deep)) a := by
    cases deep
    · exact mem_pow.2 rfl
    · exact mem_or.2 (.inl (mem_pow.2 rfl))
  have nea : ¬ mem ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc) a := fun h => disj_mem dj ma h
  rcases f with f | ⟨hd, hb, o, ho, he⟩
  · obtain ⟨p, q, t, t0, k⟩ := x.T.own a oa r f
    have nk : ¬ g.K s.n r := fun h => nea (k h)
    refine ⟨p, ?_, nk, by rw [t]; exact t0, by rw [t]; exact ma⟩
    by_cases l : g.δ r < s.n
    · exact absurd (G.loc s.n x.h0 (Nat.le_refl _) r (by rw [t]; exact t0) l) nk
    · omega
  · subst hd
    have hd := da.resolve_left (by simp)
    have fr : ∀ t, BB (tst ck (s.fr s.n)).B a t →
        mem (freed (certOf P cs (s.fr s.n).fn) (.drop a true)) t := by
      intro t ht
      simp only [freed, if_true, FCert.F]
      exact mem_or.2 (ht.imp (fun h => mem_pow.2 h) id)
    obtain ⟨p, q⟩ := x.T.deep a hd oa nea (fun h => disj_mem dj (fr 0 (.inr h)) x.e0) o ho r he hb
    have nk : ¬ g.K s.n r := fun h => let ⟨t, a, b⟩ := q.2 h; disj_mem dj (fr t a) b
    have t := q.1.resolve_right nk
    refine ⟨p, ?_, nk, t.1, fr _ t.2⟩
    obtain ⟨ol, od, _⟩ := x.T.own a oa o ho
    have := G.bound o r ol he
    by_cases l : g.δ r < s.n
    · exact absurd (G.loc s.n x.h0 (Nat.le_refl _) r t.1 l) nk
    · omega

theorem step_drop (x : Ctx ck s g F i) {m a deep h'} (e : i.op = .drop a deep) (hm : m ∈ i.succs)
    (h1 : ∀ r, FreeSet s.ls a deep r → h' r = { s.heap r with st := .freed })
    (h2 : ∀ r, ¬ FreeSet s.ls a deep r → h' r = s.heap r) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, (s.fr s.n).val⟩, h', s.known⟩ := by
  have fs := fun r => freeSet x e (r := r)
  have d : Freed s.heap h' (FreeSet s.ls a deep) := ⟨h1, h2⟩
  have ok := x.io.succ m hm
  have ng : ∀ b, ¬ ownGen P i.op b = true := by rw [e]; intro b h; cases h
  refine x.S.stepTop rfl (x.S.low.drop d (fun r f => ⟨(fs r f).1, (fs r f).2.1, (fs r f).2.2.1⟩))
    (fun _ => ?_)
  have nd : ∀ v, v ∉ i.op.defs := by rw [e]; simp [Op.defs]
  have J := x.T.drop (V' := mem ((certOf P cs (s.fr s.n).fn).V m))
    (O' := mem ((certOf P cs (s.fr s.n).fn).O m)) (D' := mem ((certOf P cs (s.fr s.n).fn).D m)) d ?_ ?_ ?_
  · have K := J.esc (E' := mem ((certOf P cs (s.fr s.n).fn).E m))
      (fun t ht => ok.esc t (escAfter_mono ht))
    exact ⟨K.vals, K.own, K.deep⟩
  · intro v hv
    refine ⟨(ok.live v hv).1.resolve_right (nd v), fun r hr f => ?_⟩
    obtain ⟨_, _, c⟩ := x.T.vals v ((ok.live v hv).1.resolve_right (nd v)) r hr
    obtain ⟨_, _, nk, _, t⟩ := fs r f
    exact (ok.live v hv).2 _ (c.1.resolve_right nk).2 t
  · intro b hb
    obtain ⟨p, _, q⟩ := (ok.own b hb).resolve_left (ng b)
    refine ⟨p, fun r hr f => q ?_⟩
    have := (fs r f).2.2.2.2
    rw [(x.T.own b p r hr).2.2.1] at this; exact this
  · intro b hd hb he h0
    obtain ⟨p, q⟩ := (ok.deep b hb hd).resolve_left (ng b)
    refine ⟨p, fun o ho r ed hf f => ?_⟩
    obtain ⟨_, _, nk, _, t⟩ := fs r f
    have := (x.T.deep b p ((ok.own b hb).resolve_left (ng b)).1 he h0 o ho r ed hf).2
    exact q _ (mem_or.2 ((this.1.resolve_right nk).2.imp (fun h => mem_pow.2 h) id)) t

/-! ### Calls: static facts -/

theorem escS_at {f : Frame} {i} (h : instrAt P f i) :
    escS P cs f = escAfter P (certOf P cs f.fn) ((certOf P cs f.fn).E f.pc) i.op := by
  unfold Borrowck.escS; rw [instrAt_op h]

structure CallOK (P : Program) (cs : Certificate) (f : Frame) (d : Var) (g : Nat) (args : List Var) : Prop where
  d0 : d ≠ 0
  dd : mem ((certOf P cs f.fn).L d) d
  fn : ∃ G, P[g]? = some G ∧ sigOf P g = G.sig
  len : args.length = (sigOf P g).args.length
  arg : ∀ i v, args[i]? = some v →
    ArgOK (sigOf P f.fn) (certOf P cs f.fn) ((certOf P cs f.fn).X f.pc) (escS P cs f) d v ((sigOf P g).arg i)
  ext : (sigOf P g).retExt = true → mem ((certOf P cs f.fn).L d) 0
  taint : (sigOf P g).retTaint = true → mem ((certOf P cs f.fn).B d) 0

theorem instrAt_fun {f : Frame} {i j : Instr} (a : instrAt P f i) (b : instrAt P f j) : i = j := by
  obtain ⟨F, a1, a2⟩ := a
  obtain ⟨F', b1, b2⟩ := b
  rw [a1] at b1; cases b1
  rw [a2] at b2; cases b2; rfl

theorem instrOK (ck : check P cs = true) {f : Frame} {i} (h : instrAt P f i) :
    ∃ F, P[f.fn]? = some F ∧ sigOf P f.fn = F.sig ∧ FuncOK P F (certOf P cs f.fn) ∧
      InstrOK P F (certOf P cs f.fn) f.pc i := by
  obtain ⟨F, a, b⟩ := h
  have := funcOK (check_func ck a)
  exact ⟨F, a, by simp [sigOf, a], this, this.at b⟩

theorem callOK (ck : check P cs = true) {f : Frame} {d g args succs}
    (h : instrAt P f ⟨.call d g args, succs⟩) : CallOK P cs f d g args := by
  obtain ⟨F, hF, sg, _, io⟩ := instrOK ck h
  have o := io.op
  have ee : escS P cs f = escAfter P (certOf P cs f.fn) ((certOf P cs f.fn).E f.pc) (.call d g args) := by
    unfold Borrowck.escS; rw [instrAt_op h]
  simp only [checkOp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at o
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, dd⟩, e⟩, f'⟩ := o
  have aux : ∀ {x y : Bool}, (x = false ∨ y = true) → x = true → y = true := by
    intro x y h e; subst e; simpa using h
  obtain ⟨l, r⟩ := argsOK dd
  refine ⟨b, c, ?_, l, ?_, aux e, aux f'⟩
  · cases hG : P[g]? with
    | none => rw [hG] at a; cases a
    | some G => exact ⟨G, rfl, by simp [sigOf, hG]⟩
  · rw [sg, ee]; exact r

/-- Argument `i` of the frame may get references that are not fresh, or it no longer matters. -/
def Fl (P : Program) (cs : Certificate) (buf : Prop) (f : Frame) (i : Nat) : Prop :=
  DM P cs f ∨ (((sigOf P f.fn).arg i).ext = true ∧ (buf → ((sigOf P f.fn).arg i).taint = true))

theorem not_call_world {f : Frame} {d g args succs} (a : instrAt P f ⟨.call d g args, succs⟩) :
    ¬ AtWorld P f := by
  rintro ⟨d', s', b⟩
  have := instrAt_fun a b
  simp only [Instr.mk.injEq] at this; exact absurd this.1 (by simp)

theorem argsAt_world {f : Frame} (a : AtWorld P f) : argsAt P f = [] := by
  obtain ⟨d, succs, ia⟩ := a
  unfold argsAt; rw [instrAt_op ia]

/-- `EXT` at a suspended frame. -/
theorem ext0 (ck : check P cs = true) {f : Frame} {i} (ia : instrAt P f i) :
    (sst ck f).E 0 ∧ ∀ i', ¬ (sst ck f).H 0 i' := by
  obtain ⟨_, _, _, fo, io⟩ := instrOK ck ia
  refine ⟨escS_mono io.e0, fun i' h => ?_⟩
  have h : mem ((certOf P cs f.fn).H 0) i' := h
  rw [fo.h0] at h; exact not_mem_zero h

theorem SInv.ext0 (S : SInv (closedOf ck) s g) {j} (h0 : 0 < j) (hj : j < s.n) :
    (sst ck (s.fr j)).E 0 ∧ ∀ i, ¬ (sst ck (s.fr j)).H 0 i := by
  rcases S.calls j h0 hj with ⟨_, _, _, ia⟩ | ⟨_, _, ia⟩ <;> exact Borrowck.ext0 ck ia

/-- What the world is given, or may give, when it calls back above frame `b`. -/
theorem worldP (ck : check P cs = true) {f : Frame} (aw : AtWorld P f) :
    ∀ i t, (sst ck f).P i t → t = 0 ∧ ∀ i', ¬ (sst ck f).H t i' := by
  intro i t p
  have t0 : t = 0 := by
    rcases p with ⟨a, h, _⟩ | h
    · rw [argsAt_world aw] at h; simp at h
    · exact h.1
  subst t0
  obtain ⟨_, _, ia⟩ := aw
  exact ⟨rfl, (Borrowck.ext0 ck ia).2⟩

/-- What a pending call must pass on to the callers of the frame. -/
theorem SInv.flags (S : SInv (closedOf ck) s g) (nt : NT P cs s) (buf : Prop) :
    ∀ j, 0 < j → j < s.n → ∀ i, Fl P cs buf (s.fr (j + 1)) i → ∀ t, (sst ck (s.fr j)).P i t →
      ((sst ck (s.fr j)).E t → ∀ i', (sst ck (s.fr j)).H t i' → Fl P cs buf (s.fr j) i') ∧
      (t ≠ 0 → (sst ck (s.fr j)).C t 0 ∧ (buf → (sst ck (s.fr j)).B t 0)) := by
  intro j h0 hj i fl t p
  by_cases aw : AtWorld P (s.fr j)
  · obtain ⟨t0, h⟩ := worldP ck aw i t p
    exact ⟨fun _ i' h' => absurd h' (h i'), fun n => absurd t0 n⟩
  obtain ⟨v, a, m⟩ := p.resolve_right (fun h => aw h.2)
  have fl := fl.resolve_left (fun d => by
    by_cases e : j + 1 = s.n
    · exact aw (nt j h0 e.symm d)
    · exact aw (S.nd j h0 (by omega) d))
  obtain ⟨d, args, succs, ia⟩ := (S.calls j h0 hj).resolve_right aw
  have co := callOK ck ia
  have : argsAt P (s.fr j) = args := by unfold argsAt; rw [instrAt_op ia]
  rw [this] at a
  have ao := co.arg i v a
  refine ⟨fun e i' h => ?_, fun n => ⟨⟨n, (ao.ext fl.1 t m).1 n⟩, fun b => (ao.taint (fl.2 b) t m).1 n⟩⟩
  by_cases x : DM P cs (s.fr j)
  · exact .inl x
  · have x := Bool.eq_false_iff.2 x
    exact .inr ⟨(ao.ext fl.1 t m).2 x e i' h, fun b => (ao.taint (fl.2 b) t m).2 x e i' h⟩

/-- Below a frame that the world called, everything that the frame can see is external, or was allocated
above. -/
theorem SInv.below (S : SInv (closedOf ck) s g) {b} (hb : b < s.n) (wb : WorldAt P s b)
    {E H S' r} (c : Cov g s.n E H S' r) (d : g.δ r ≤ s.n) : ∀ j, j ≤ b → g.δ r ≤ j → g.K j r :=
  S.low.below' hb (fun h0 => worldP ck (wb.resolve_left (by omega))) c d

/-! ### Escape -/

/-- Let everything reachable from `Y` escape. Parts of the arguments may only escape if the caller is the world. -/
theorem Ctx.escAll (x : Ctx ck s g F i) {Y : Addr → Prop}
    (hY : ∀ r, Y r → ∃ v, v ∈ i.op.uses ∧ r ∈ (s.fr s.n).val v ∧ ∀ t, mem ((certOf P cs (s.fr s.n).fn).L v) t →
      mem (escS P cs (s.fr s.n)) t ∧ (Bot P s ∨ (certOf P cs (s.fr s.n).fn).H t = 0)) :
    ∃ g', Low g' s.n s.heap s.known (fun j => sst ck (s.fr j)) (fun j => (s.fr j).val) ∧
      FInv g' s.n s.heap (sst ck (s.fr s.n)) (s.fr s.n).val ∧
      (∀ j, j ≤ s.n → ∀ r, Reach s.heap Y r → g'.K j r) ∧
      (∀ j, j ≤ s.n → ∀ r, g.K j r → g'.K j r) ∧
      (∀ r, ¬ Reach s.heap Y r → g'.δ r = g.δ r) := by
  have G := x.S.low.glob
  have cov : ∀ r, Reach s.heap Y r → ∃ v, v ∈ i.op.uses ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r ∧
      ∀ t, mem ((certOf P cs (s.fr s.n).fn).L v) t →
      mem (escS P cs (s.fr s.n)) t ∧ (Bot P s ∨ (certOf P cs (s.fr s.n).fn).H t = 0) := by
    intro r h
    induction h with
    | base h => obtain ⟨v, a, b, c⟩ := hY _ h; exact ⟨v, a, .base b, c⟩
    | step _ e ih => obtain ⟨v, a, b, c⟩ := ih; exact ⟨v, a, b.step e, c⟩
  have a : AttOK g s.n s.heap (tst ck (s.fr s.n)).H (mem (escS P cs (s.fr s.n))) (Reach s.heap Y) 0
      (fun _ => True) (fun j _ => j = s.n ∧ Bot P s) := by
    refine ⟨fun r r' h e => h.step e, fun r h => ?_, fun r h => ?_, ?_, Nat.zero_le _, trivial,
      fun _ _ _ => trivial, fun _ => trivial, fun h => absurd trivial h, ?_⟩
    · obtain ⟨v, a, b, _⟩ := cov r h; exact (x.use a b).1
    · obtain ⟨v, a, b, _⟩ := cov r h; exact (x.use a b).2.1
    · intro j hj r h d
      obtain ⟨v, a, b, c⟩ := cov r h
      obtain ⟨_, q, cv⟩ := x.use a b
      by_cases k : g.K s.n r
      · obtain ⟨t, h1, h2, h3⟩ := cv.2 k
        rcases h3 with h3 | ⟨i', h3, h4⟩
        · exact h3.1 j hj d
        · rcases (c t h1).2 with n1 | z
          · have h0 := x.h0
            exact x.S.below (ck := ck) (b := s.n - 1) (by omega) (n1 _ (by omega)) cv q j (by omega) d
          · simp only [topStat] at h3; rw [z] at h3; exact absurd h3 not_mem_zero
      · have := (G.top x.h0 cv q k).2.2; omega
    · intro _ r h k
      obtain ⟨v, a, b, c⟩ := cov r h
      obtain ⟨_, q, cv⟩ := x.use a b
      obtain ⟨t0, m, _⟩ := G.top x.h0 cv q k
      refine ⟨t0, (c _ m).1, ?_⟩
      by_cases z : (certOf P cs (s.fr s.n).fn).H (g.T s.n r) = 0
      · refine .inl ⟨fun i' h' => ?_, fun _ _ _ => trivial⟩
        simp only [topStat] at h'; rw [z] at h'; exact not_mem_zero h'
      · obtain ⟨i', hi'⟩ := exists_mem z
        exact .inr ⟨i', hi', rfl, (c _ m).2.resolve_right z⟩
  refine ⟨attach g (Reach s.heap Y) 0 (fun _ => True) (fun _ => 0) (fun j _ => j = s.n ∧ Bot P s),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact a.low' x.S.low (fun _ _ _ x _ _ => .inr ⟨x, Nat.zero_le _, trivial⟩)
      (fun j h0 hj _ r xr _ ⟨e, bt⟩ => by
        have aw := (bt j e.symm).resolve_left (by omega)
        obtain ⟨_, _, ia⟩ := aw
        obtain ⟨p, q⟩ := Borrowck.ext0 ck ia
        exact ⟨Nat.zero_le _, .inr (.inr ⟨xr, Nat.zero_le _, trivial⟩), fun _ => ⟨0, .inr ⟨rfl, _, _, ia⟩, p,
          .inl ⟨fun _ _ _ => .inr ⟨xr, Nat.zero_le _, trivial⟩, q⟩⟩⟩)
  · exact a.finv_top x.h0 (fun _ => escS_mono) x.T G.bound
  · intro j _ r h; exact .inr ⟨h, Nat.zero_le _, trivial⟩
  · intro j _ r h; exact .inl h
  · intro r h; simp only [attach, h, if_false]

/-- The caller of a doomed frame is the world: other callers have been forgotten. -/
theorem Ctx.bot (x : Ctx ck s g F i) (h : (certOf P cs (s.fr s.n).fn).X (s.fr s.n).pc = true) : Bot P s := by
  intro j e
  rcases Nat.eq_zero_or_pos j with z | z
  · exact .inl z
  · exact .inr (x.nt j z e (by rw [← e]; exact h))

theorem step_escape (x : Ctx ck s g F i) {m v} (e : i.op = .escape v) (hm : m ∈ i.succs) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, (s.fr s.n).val⟩, s.heap,
      fun r => s.known r ∨ r ∈ (s.fr s.n).val v⟩ := by
  have o := x.io.op; rw [e] at o; simp only [checkOp, Bool.or_eq_true] at o
  obtain ⟨g', L, T, k, k', _⟩ := x.escAll (Y := (· ∈ (s.fr s.n).val v)) (fun r h => ⟨v, by rw [e]; simp [Op.uses], h,
    fun t ht => ⟨by rw [x.escS_eq, e]; exact mem_or.2 (.inr ht),
      o.imp x.bot (fun o => by simpa using bitsAll_iff.1 o t ht)⟩⟩)
  refine x.keep hm (L.setKnown (fun r h => ?_)) T (by rw [e]; rfl)
  exact h.elim (fun h => k' 0 (Nat.zero_le _) r (x.S.low.glob.world r h)) (fun h => k 0 (Nat.zero_le _) r (.base h))

/-! ### Store -/

theorem step_store (x : Ctx ck s g F i) {m w y o f rs} (e : i.op = .store w y) (hm : m ∈ i.succs)
    (ho : o ∈ (s.fr s.n).val w)
    (hr : ∀ r, r ∈ rs → r ∈ (s.fr s.n).val y ∧ ((s.heap r).buf = true → mem F.mayBuf y)) :
    SI ck ⟨s.n, setFr s.fr s.n ⟨(s.fr s.n).fn, m, (s.fr s.n).val⟩, s.heap.write o f rs, s.known⟩ := by
  have c := x.io.op; rw [e] at c
  simp only [checkOp, Bool.and_eq_true, Bool.or_eq_true] at c
  obtain ⟨cc, ce⟩ := c
  have G := x.S.low.glob
  have uw : w ∈ i.op.uses := by rw [e]; simp [Op.uses]
  have uy : y ∈ i.op.uses := by rw [e]; simp [Op.uses]
  obtain ⟨ol, od, oc⟩ := x.use uw (.base ho)
  have X := fun r (h : Reach s.heap (· ∈ (s.fr s.n).val y) r) => x.use uy h
  have xc : ∀ r r', Reach s.heap (· ∈ (s.fr s.n).val y) r → Edge s.heap r r' →
    Reach s.heap (· ∈ (s.fr s.n).val y) r' := fun r r' h e => h.step e
  have rx : ∀ r, r ∈ rs → Reach s.heap (· ∈ (s.fr s.n).val y) r := fun r h => .base (hr r h).1
  have sg : sigOf P (s.fr s.n).fn = F.sig := by simp [sigOf, x.hF]
  by_cases k : g.K s.n o
  · obtain ⟨t, h1, h2, h3⟩ := oc.2 k
    have nd := not_disj_of (a := (certOf P cs (s.fr s.n).fn).L w) h1 h2
    have esc : ∀ t, mem ((certOf P cs (s.fr s.n).fn).L y) t → mem (escS P cs (s.fr s.n)) t := by
      intro t ht; rw [x.escS_eq, e]; simp only [escAfter]; rw [nd]; exact mem_or.2 (.inr ht)
    have ce := or_assoc.1 ce |>.resolve_left (by rw [FCert.E] at nd ⊢; rw [nd]; simp)
    by_cases dm : (certOf P cs (s.fr s.n).fn).X (s.fr s.n).pc = true
    · -- no caller will notice: the stored value simply escapes first
      have n1 := x.bot dm
      have h0 := x.h0
      have ko := x.S.below (ck := ck) (b := s.n - 1) (by omega) (n1 _ (by omega)) oc od
      obtain ⟨g1, L1, T1, k1, k2, d1⟩ := x.escAll (Y := (· ∈ (s.fr s.n).val y))
        (fun r h => ⟨y, uy, h, fun t ht => ⟨esc t ht, .inl n1⟩⟩)
      have G1 := L1.glob
      have a : AttOK g1 s.n s.heap (sst ck (s.fr s.n)).H (sst ck (s.fr s.n)).E
          (Reach s.heap (· ∈ (s.fr s.n).val y)) (g1.δ o) (fun j => g1.K j o ∨ True) (fun j i => g1.A j i o) :=
        ⟨xc, fun r h => (X r h).1, fun r h => G1.vis _ (Nat.le_refl _) r (k1 _ (Nat.le_refl _) r h),
          fun j hj r h _ => k1 j (by omega) r h, G1.vis _ (Nat.le_refl _) o (k2 _ (Nat.le_refl _) o k),
          .inr trivial, fun _ _ _ => .inr trivial, fun _ => .inr trivial, fun h => absurd (.inr trivial) h,
          fun _ r h nk => absurd (k1 _ (Nat.le_refl _) r h) nk⟩
      have kk : ∀ j, 0 < j → j < s.n → g1.δ o ≤ j → g1.K j o := by
        intro j _ hj d
        by_cases y : Reach s.heap (· ∈ (s.fr s.n).val y) o
        · exact k1 j (by omega) o y
        · rw [d1 o y] at d; exact k2 j (by omega) o (ko j (by omega) d)
      obtain ⟨g', L, T⟩ := storeK (f := f) L1 (fun _ => T1) (k2 _ (Nat.le_refl _) o k) rx (fun _ => id) a
        (.inl trivial) (fun j h0 hj d => ⟨.inl (kk j h0 hj d)⟩) (fun j h0 hj d _ nk => absurd (kk j h0 hj d) nk)
      exact x.keep hm L (T x.h0) (by rw [e]; rfl)
    have ce := ce.resolve_left dm
    simp only [checkStoreEsc, Bool.or_eq_true, Bool.and_eq_true] at ce
    -- `Q = True`: external; `Q = False`: fresh
    have main : ∃ ext : Prop, (ext ∨ ∀ r, Reach s.heap (· ∈ (s.fr s.n).val y) r → g.δ r = s.n) ∧
        AttOK g s.n s.heap (tst ck (s.fr s.n)).H (mem (escS P cs (s.fr s.n)))
          (Reach s.heap (· ∈ (s.fr s.n).val y)) (g.δ o) (fun j => g.K j o ∨ ext) (fun j i => g.A j i o) ∧
        (∀ j, 0 < j → j < s.n → g.δ o ≤ j → g.K j o ∨ (g.T j o ≠ 0 ∧ g.δ o = j ∧
          (ext → (sst ck (s.fr j)).C (g.T j o) 0 ∧ (mem F.mayBuf y → (sst ck (s.fr j)).B (g.T j o) 0)))) := by
      rcases ce with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hH : ∀ t, mem ((certOf P cs (s.fr s.n).fn).L y) t → (certOf P cs (s.fr s.n).fn).H t = 0 :=
          fun t ht => by simpa using bitsAll_iff.1 ha t ht
        have ch := x.S.low.chain (o := o)
          (Fl := fun j i => Fl P cs (mem F.mayBuf y) (s.fr j) i)
          (Q := fun j t => (sst ck (s.fr j)).C t 0 ∧ (mem F.mayBuf y → (sst ck (s.fr j)).B t 0))
          (x.S.flags (ck := ck) x.nt (mem F.mayBuf y)) (by
            rcases h3 with h3 | ⟨i', p, q⟩
            · exact .inl h3.1
            · refine .inr ⟨i', q, ?_⟩
              have h4 := bitsAll_iff.1 hb t h1
              have h2' : ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc).testBit t = true := h2
              rw [h2'] at h4
              have := bitsAll_iff.1 (by simpa using h4) i' p
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
              refine .inr ⟨by rw [sg]; exact this.1, fun b => ?_⟩
              rw [sg]; refine this.2.resolve_left ?_
              unfold mem at b; rw [b]; simp)
        refine ⟨True, .inl trivial, ⟨xc, fun r h => (X r h).1, fun r h => (X r h).2.1, ?_, od, .inr trivial,
          fun _ _ _ => .inr trivial, fun _ => .inr trivial, fun h => absurd (.inr trivial) h, ?_⟩, ?_⟩
        · intro j hj r h d
          obtain ⟨_, q, cv⟩ := X r h
          by_cases k : g.K s.n r
          · obtain ⟨t, h1, h2, h3⟩ := cv.2 k
            rcases h3 with h3 | ⟨i', h3, _⟩
            · exact h3.1 j hj d
            · simp only [topStat] at h1 h3; rw [hH t h1] at h3; exact absurd h3 not_mem_zero
          · have := (G.top x.h0 cv q k).2.2; omega
        · intro _ r h k
          obtain ⟨_, q, cv⟩ := X r h
          obtain ⟨t0, m, _⟩ := G.top x.h0 cv q k
          refine ⟨t0, esc _ m, .inl ⟨fun i' h' => ?_, fun _ _ _ => .inr trivial⟩⟩
          simp only [topStat] at h'; rw [hH _ m] at h'; exact not_mem_zero h'
        · intro j h0 hj d
          exact (ch.1 j h0 hj d).imp id (fun ⟨a, b, c⟩ => ⟨a, b, fun _ => c⟩)
      · have nk : ∀ r, Reach s.heap (· ∈ (s.fr s.n).val y) r → g.δ r = s.n ∧ ¬ g.K s.n r := by
          intro r h
          obtain ⟨_, q, cv⟩ := X r h
          have nk : ¬ g.K s.n r := fun k => let ⟨t, a, b, _⟩ := cv.2 k; disj_mem ha a b
          exact ⟨(G.top x.h0 cv q nk).2.2, nk⟩
        have h2' : ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc).testBit t = true := h2
        have h4 := bitsAll_iff.1 hb t h1
        rw [h2'] at h4
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at h4
        obtain ⟨i0, p, q⟩ : ∃ i, mem ((certOf P cs (s.fr s.n).fn).H t) i ∧ g.A s.n i o := by
          rcases h3 with h3 | h3
          · obtain ⟨i, hi⟩ := exists_mem h4.1; exact absurd hi (h3.2 i)
          · exact h3
        have ch := x.S.low.chain (o := o) (Fl := fun _ _ => True) (Q := fun _ _ => True)
          (fun _ _ _ _ _ _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩) (.inr ⟨i0, q, trivial⟩)
        have low : ∀ j, j < s.n → g.δ o < j ∨ j = 0 → g.δ o ≤ j → g.K j o := by
          intro j hj d d'
          rcases Nat.eq_zero_or_pos j with z | z
          · subst z; exact ch.2 x.h0 (by omega)
          · exact (ch.1 j z hj d').resolve_right (fun h => by omega)
        refine ⟨False, .inr (fun r h => (nk r h).1), ⟨xc, fun r h => (X r h).1, fun r h => (X r h).2.1, ?_, od,
          .inl k, ?_, ?_, fun _ => nk, ?_⟩, ?_⟩
        · intro j hj r h d; have := (nk r h).1; omega
        · intro j hj d
          by_cases e : j = s.n
          · subst e; exact .inl k
          · exact .inl (low j (by omega) (.inl d) (by omega))
        · intro z; exact .inl (low 0 x.h0 (.inr rfl) (by omega))
        · intro _ r h k
          obtain ⟨_, q', cv⟩ := X r h
          obtain ⟨t0, m, _⟩ := G.top x.h0 cv q' k
          exact ⟨t0, esc _ m, .inr ⟨i0, sub_mem (bitsAll_iff.1 h4.2 _ m) p, q⟩⟩
        · intro j h0 hj d
          exact (ch.1 j h0 hj d).imp id (fun ⟨a, b, _⟩ => ⟨a, b, False.elim⟩)
    obtain ⟨ext, he, a, tg⟩ := main
    have z : ∀ j, 0 < j → j < s.n →
        (sst ck (s.fr j)).E 0 ∧ ∀ i, ¬ (sst ck (s.fr j)).H 0 i := fun j h0 hj => x.S.ext0 (ck := ck) h0 hj
    obtain ⟨g', L, T⟩ := storeK (f := f) x.S.low (fun _ => x.T) k rx (fun _ => escS_mono) a he
      (fun j h0 hj d => ⟨(tg j h0 hj d).imp id (fun ⟨a, b, c⟩ => ⟨a, b, fun e => ⟨(c e).1, z j h0 hj⟩⟩)⟩)
      (fun j h0 hj d e nk r h hb => ((((tg j h0 hj d).resolve_left nk).2.2 e).2 ((hr r h).2 hb)))
    exact x.keep hm L (T x.h0) (by rw [e]; rfl)
  · obtain ⟨t0, tm, od'⟩ := G.top x.h0 oc od k
    have cc := (bitsAll_iff.1 cc _ tm)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at cc
    have cc := cc.resolve_left t0
    have xd : ∀ r, Reach s.heap (· ∈ (s.fr s.n).val y) r → g.δ r ≤ g.δ o := fun r h => by
      rw [od']; exact (X r h).2.1
    refine x.keep hm (x.S.low.write xc (fun r h => (X r h).1) xd rx ?_ ?_)
      (x.T'.write xc (fun r h => (X r h).1) xd rx ⟨?_, ?_⟩) (by rw [e]; rfl)
    · intro j hj kj
      have := G.vis j hj o kj
      have : j = s.n := by omega
      subst this; exact absurd kj k
    · intro j h0 hj
      refine ⟨fun d => by omega, fun a _ ha _ _ h => ?_⟩
      have := ((x.S.low.frame j h0 hj).own a ha o h).2.1
      omega
    · intro _ S hS c r h
      have := (c.1.resolve_right k).2
      exact (X r h).2.2.mono (fun _ => escS_mono) (fun t ht => hS _ _ this ⟨t0, sub_mem cc.1 ht⟩)
    · intro a _ ha _ _ h r h' hb
      have ta := (x.T'.own a ha o h).2.2.1
      have mb := (hr r h').2 hb
      have sb := cc.2.resolve_left (by unfold mem at mb; rw [mb]; simp)
      have c := (X r (rx r h')).2.2.mono (S' := BB (sst ck (s.fr s.n)).B a) (fun _ => escS_mono)
        (fun t ht => .inr (ta ▸ sub_mem sb ht))
      exact ⟨c.1, fun k => let ⟨t, a, b, _⟩ := c.2 k; ⟨t, a, b⟩⟩

/-! ### Entering a function -/

theorem bindArgs_mem {val : Vals} {args : List Var} {v r} (h : r ∈ bindArgs val args v) :
    ∃ (i : Nat) (a : Var), v = i + 1 ∧ args[i]? = some a ∧ r ∈ val a := by
  cases v with
  | zero => simp [bindArgs] at h
  | succ i =>
    simp only [bindArgs] at h
    cases e : args[i]? with
    | none => rw [e] at h; simp at h
    | some a => rw [e] at h; exact ⟨i, a, rfl, e, h⟩

/-- The loans of a parameter account for whatever the caller passes. -/
theorem param_cov {F} (fo : FuncOK P F (certOf P cs n)) {i} (hi : i < F.sig.args.length) {r : Addr} {m : Nat}
    (esc : (F.sig.arg i).esc = true → ∀ j, j ≤ m → g.δ r ≤ j → g.K j r) :
    ∃ t, mem ((certOf P cs n).L (i + 1)) t ∧ mem ((certOf P cs n).E 0) t ∧
      (((∀ i, ¬ mem ((certOf P cs n).H t) i) ∧ ∀ j, j ≤ m → g.δ r ≤ j → g.K j r) ∨
        mem ((certOf P cs n).H t) i) := by
  have p := fo.param i hi
  unfold checkParam at p
  split at p
  · next h => exact ⟨0, p, fo.e0, .inl ⟨fun i h => by rw [fo.h0] at h; exact not_mem_zero h, esc h⟩⟩
  · simp only [Bool.and_eq_true] at p
    exact ⟨i + 1, p.1.1, p.2, .inr p.1.2⟩

theorem step_call (x : Ctx ck s g F i) {d gn args succs} (e : i = ⟨.call d gn args, succs⟩) :
    SI ck { s with n := s.n + 1, fr := setFr s.fr (s.n + 1) ⟨gn, 0, bindArgs (s.fr s.n).val args⟩ } := by
  subst e
  have co := callOK ck x.ia
  obtain ⟨G, hG, sG⟩ := co.fn
  have fo := funcOK (check_func ck hG)
  have ha : argsAt P (s.fr s.n) = args := by unfold argsAt; rw [instrAt_op x.ia]
  have arg_mem : ∀ {i : Nat} {a : Var}, args[i]? = some a → a ∈ args := by
    intro i a h; exact List.mem_of_getElem? h
  -- arguments that may escape do so now
  obtain ⟨g', L, T, k, _, _⟩ := x.escAll (Y := fun r => ∃ (i : Nat) (a : Var), args[i]? = some a ∧
      ((sigOf P gn).arg i).esc = true ∧ r ∈ (s.fr s.n).val a) (by
    rintro r ⟨i, a, h1, h2, h3⟩
    refine ⟨a, arg_mem h1, h3, fun t ht => ⟨?_, ?_⟩⟩
    · rw [x.escS_eq]; exact mem_or.2 (.inr (mem_escArgs h1 h2 ht))
    · by_cases dm : (certOf P cs (s.fr s.n).fn).X (s.fr s.n).pc = true
      · exact .inl (x.bot dm)
      · exact .inr ((co.arg i a h1).esc h2 (Bool.eq_false_iff.2 dm) t ht))
  have us : ∀ {i : Nat} {a : Var} {r}, args[i]? = some a → Reach s.heap (· ∈ (s.fr s.n).val a) r →
      Live s.heap r ∧ g'.δ r ≤ s.n ∧
      Cov g' s.n (sst ck (s.fr s.n)).E (sst ck (s.fr s.n)).H ((sst ck (s.fr s.n)).L a) r :=
    fun h hr => T.vals _ (x.io.uses _ (arg_mem h)) _ hr
  let X : Nat → Addr → Prop := fun i r => ∃ a, args[i]? = some a ∧ Reach s.heap (· ∈ (s.fr s.n).val a) r
  have L2 := L.push (X := X) (fun _ => T) (fun i r r' ⟨a, h, hr⟩ e => ⟨a, h, hr.step e⟩)
    (fun i r ⟨a, h, hr⟩ => (us h hr).1) (fun i r ⟨a, h, hr⟩ => (us h hr).2.1)
    (fun z => by have := x.h0; omega)
    (fun _ i r ⟨a, h, hr⟩ => (us h hr).2.2.mono (fun _ => id) (fun t ht => .inl ⟨a, by rw [ha]; exact h, ht⟩))
  refine ⟨pushGh g' s.n X, L2.congr (fun j _ hj => ?_), fun _ => ?_, fun j h0 hj => ?_, fun j h0 hj => ?_⟩
  · simp [setFr_ne (Nat.ne_of_lt hj)]
  · simp only [setFr_eq]
    refine FInv.enter (n := s.n) (fun i r ⟨a, h, hr⟩ => (us h hr).1)
      (fun i r ⟨a, h, hr⟩ => (us h hr).2.1) (fun a h => ?_) (fun v _ r hr => ?_)
    · have h : mem ((certOf P cs gn).O 0) a := h
      rw [fo.o0] at h; exact not_mem_zero h
    · have : ∃ (i : Nat) (a : Var), v = i + 1 ∧ args[i]? = some a ∧ Reach s.heap (· ∈ (s.fr s.n).val a) r := by
        induction hr with
        | base h => obtain ⟨i, a, p, q, h⟩ := bindArgs_mem h; exact ⟨i, a, p, q, .base h⟩
        | step _ e ih => obtain ⟨i, a, p, q, h⟩ := ih; exact ⟨i, a, p, q, h.step e⟩
      obtain ⟨i, a, p, q, h⟩ := this
      subst p
      have hi : i < G.sig.args.length := by
        rw [← sG, ← co.len]
        exact (List.getElem?_eq_some_iff.1 q).1
      refine ⟨i, ⟨a, q, h⟩, param_cov fo hi (fun es j hj _ => k j hj r ?_)⟩
      refine h.mono (fun r h => .base ⟨i, a, q, by rw [sG]; exact es, h⟩)
  · have hj : j < s.n + 1 := hj
    by_cases e : j = s.n
    · subst e
      exact .inl ⟨d, args, succs, by simp only [setFr_eq, setFr_ne (Nat.ne_of_lt hj)]; exact x.ia⟩
    · have := x.S.calls j h0 (by omega)
      simp only [setFr_ne (Nat.ne_of_lt hj), setFr_ne (show j + 1 ≠ s.n + 1 by omega)]; exact this
  · have hj : j + 1 < s.n + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj), setFr_ne (show j ≠ s.n + 1 by omega)]
    by_cases e : j + 1 = s.n
    · exact x.nt j h0 e.symm
    · exact x.S.nd j h0 (by omega)

/-- While frame `n` is in an unknown call its facts are those of a suspended frame. -/
theorem world_stat (ck : check P cs = true) {f : Frame} (aw : AtWorld P f) : sst ck f = tst ck f := by
  obtain ⟨_, _, ia⟩ := aw
  show (tst ck f).setE (mem (escS P cs f)) = tst ck f
  rw [escS_at ia]; rfl

theorem step_enter (S : SInv (closedOf ck) s g) (nt : NT P cs s) {gn G val} (hw : WorldAt P s s.n)
    (hG : P[gn]? = some G)
    (hv : ∀ v r, r ∈ val v → (0 < v ∧ v ≤ G.sig.args.length) ∧ KR s.heap s.known r) :
    SI ck { s with n := s.n + 1, fr := setFr s.fr (s.n + 1) ⟨gn, 0, val⟩ } := by
  have fo := funcOK (check_func ck hG)
  have L := S.low
  have gl := L.glob
  have k0 : ∀ {j r}, j ≤ s.n → g.K 0 r → g.K j r := fun hj h => gl.k0 _ hj _ h
  have L2 := L.push (X := fun _ r => g.K 0 r)
    (fun h0 => by
      have T := S.top h0
      show FInv g s.n s.heap (sst ck (s.fr s.n)) _
      rw [world_stat ck (hw.resolve_left (by omega))]; exact T)
    (fun _ r r' => gl.closed 0 (Nat.zero_le _) r r')
    (fun _ r => gl.live 0 (Nat.zero_le _) r)
    (fun _ r h => gl.vis _ (Nat.le_refl _) r (k0 (Nat.le_refl _) h)) (fun _ _ _ => id)
    (fun h0 i r h => by
      have aw := hw.resolve_left (by omega)
      obtain ⟨p, q⟩ : (sst ck (s.fr s.n)).E 0 ∧ ∀ i, ¬ (sst ck (s.fr s.n)).H 0 i := by
        obtain ⟨_, _, ia⟩ := aw; exact Borrowck.ext0 ck ia
      exact ⟨.inr (k0 (Nat.le_refl _) h), fun _ => ⟨0, .inr ⟨rfl, aw⟩, p, .inl
        ⟨fun j hj _ => k0 (Nat.le_of_lt hj) h, q⟩⟩⟩)
  refine ⟨pushGh g s.n (fun _ r => g.K 0 r), L2.congr (fun j h0 hj => ?_),
    fun _ => ?_, fun j h0 hj => ?_, fun j h0 hj => ?_⟩
  · simp [setFr_ne (Nat.ne_of_lt hj)]
  · simp only [setFr_eq]
    refine FInv.enter (n := s.n) (fun _ r => gl.live 0 (Nat.zero_le _) r)
      (fun _ r h => gl.vis _ (Nat.le_refl _) r (k0 (Nat.le_refl _) h)) (fun a h => ?_) (fun v _ r hr => ?_)
    · have h : mem ((certOf P cs gn).O 0) a := h
      rw [fo.o0] at h; exact not_mem_zero h
    · have kr : g.K 0 r := Reach.inside (gl.closed 0 (Nat.zero_le _)) (fun r h => gl.kr (hv v r h).2) hr
      have bd : 0 < v ∧ v ≤ G.sig.args.length := by
        clear kr
        induction hr with
        | base h => exact (hv v _ h).1
        | step _ _ ih => exact ih
      obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := by
        cases v with
        | zero => exact absurd bd.1 (Nat.lt_irrefl _)
        | succ i => exact ⟨i, rfl⟩
      have hi : i < G.sig.args.length := Nat.lt_of_succ_le bd.2
      exact ⟨i, kr, param_cov fo hi (fun _ j hj _ => k0 hj kr)⟩
  · have hj : j < s.n + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj)]
    by_cases e : j = s.n
    · subst e; exact .inr (hw.resolve_left (by omega))
    · simp only [setFr_ne (show j + 1 ≠ s.n + 1 by omega)]; exact S.calls j h0 (by omega)
  · have hj : j + 1 < s.n + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj), setFr_ne (show j ≠ s.n + 1 by omega)]
    by_cases e : j + 1 = s.n
    · exact nt j h0 e.symm
    · exact S.nd j h0 (by omega)

/-! ### Leaving -/

theorem step_ret (x : Ctx ck s g F i) {j v succs' d gn args succs m rs} (hn : s.n = j + 1) (h0 : 0 < j)
    (e : i = ⟨.ret v, succs'⟩) (ca : instrAt P (s.fr j) ⟨.call d gn args, succs⟩) (hm : m ∈ succs)
    (hr : ∀ r, r ∈ rs → r ∈ (s.fr s.n).val v) :
    SI ck { s with n := j, fr := setFr s.fr j ⟨(s.fr j).fn, m, setVal (s.fr j).val d rs⟩ } := by
  subst e
  have o := x.io.op
  simp only [checkOp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at o
  obtain ⟨⟨_, o1⟩, o2⟩ := o
  have G := x.S.low.glob
  -- the caller really called this function
  obtain ⟨d', args', succs'', cb⟩ := (x.S.calls j h0 (by omega)).resolve_right (not_call_world ca)
  have ee := instrAt_fun ca cb
  simp only [Instr.mk.injEq, Op.call.injEq] at ee
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := ee
  have co := callOK ck ca
  have sg : sigOf P (s.fr (j + 1)).fn = F.sig := by rw [← hn]; simp [sigOf, x.hF]
  have ha : argsAt P (s.fr j) = args := by unfold argsAt; rw [instrAt_op ca]
  obtain ⟨_, _, _, fo, io⟩ := instrOK ck ca
  have ok := io.succ m hm
  have X : ∀ r, Reach s.heap (· ∈ rs) r → Reach s.heap (· ∈ (s.fr s.n).val v) r :=
    fun r h => h.mono (fun r h => .base (hr r h))
  have U := fun r h => x.use (v := v) (by simp [Op.uses]) (X r h)
  have L := x.S.low
  have L2 := (hn ▸ L : Low g (j + 1) _ _ _ _).adopt (X := Reach s.heap (· ∈ rs)) (d := d)
    (fun r r' h e => h.step e)
  have T := (L.frame j h0 (by omega)).adopt (X := Reach s.heap (· ∈ rs)) (d := d) (k := j) (Nat.le_refl _) G.bound
  have ez : mem ((certOf P cs (s.fr j).fn).E m) 0 := ok.esc 0 (escAfter_mono io.e0)
  -- objects that were private to the callee
  have hid : ∀ {E H S r}, Reach s.heap (· ∈ rs) r → g.δ r = s.n → S d →
      (adopt g j (Reach s.heap (· ∈ rs)) d).T j r = d ∧ ¬ g.K j r ∧
      Cov (adopt g j (Reach s.heap (· ∈ rs)) d) j E H S r := by
    intro E H S r h hd hS
    have ht : (adopt g j (Reach s.heap (· ∈ rs)) d).T j r = d := by
      simp only [adopt]; rw [if_pos ⟨h, by omega, trivial⟩]
    have nk : ¬ g.K j r := fun k => by have := G.vis j (by omega) r k; omega
    exact ⟨ht, nk, .inl ⟨by rw [ht]; exact co.d0, by rw [ht]; exact hS⟩, fun k => absurd k nk⟩
  have hδ : ∀ {r}, Reach s.heap (· ∈ rs) r → (adopt g j (Reach s.heap (· ∈ rs)) d).δ r ≤ j := by
    intro r h
    have := (U r h).2.1
    simp only [adopt, h, true_and]; split <;> omega
  -- a private object of the callee is visible to it only
  have pr : ∀ {r}, Reach s.heap (· ∈ rs) r → ¬ g.K s.n r → g.δ r = s.n :=
    fun h nk => (G.top x.h0 (U _ h).2.2 (U _ h).2.1 nk).2.2
  have fresh : ownGen P (.call d (s.fr (j + 1)).fn args) d = true →
      ∀ r, r ∈ rs → g.δ r = s.n := by
    intro og r h
    simp only [ownGen, Bool.and_eq_true, sg] at og
    rcases o2 with (o2 | o2) | ⟨⟨ov, nev⟩, _⟩
    · rw [og.2] at o2; cases o2
    · refine pr (.base h) (fun k => ?_)
      obtain ⟨t, a, b, _⟩ := (U r (.base h)).2.2.2 k
      exact disj_mem o2 a b
    · refine pr (.base h) (fun k => ?_)
      have := (x.T.own v ov r (hr r h)).2.2.2.2 k
      unfold tst topStat at this; simp only [mem] at this; rw [nev] at this; cases this
  refine ⟨adopt g j (Reach s.heap (· ∈ rs)) d, L2.congr (fun k _ hk => ?_), fun _ => ?_, fun k k0 hk => ?_,
    fun k k0 hk => ?_⟩
  · have hk : k < j := hk
    simp [setFr_ne (Nat.ne_of_lt hk)]
  · simp only [setFr_eq]
    refine finish (ck := ck) ca ok T (fun u => ?_) (fun a => gen_defs)
    rcases setVal_cases (s.fr j).val d rs u with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨a, by simpa [Op.defs] using b⟩
    · subst a; simp only [b]
      refine .inr ⟨fun _ r h => ?_, fun ou r h => ?_, fun du ou _ tu o ho r he hf => ?_⟩
      · obtain ⟨p, q, c⟩ := U r h
        refine ⟨p, hδ h, ?_⟩
        by_cases hd : g.δ r = s.n
        · exact (hid h hd co.dd).2.2
        · have k : g.K s.n r := Classical.byContradiction (fun nk => hd (pr h nk))
          have lt : g.δ r ≤ j := by omega
          obtain ⟨t, h1, h2, h3⟩ := c.2 k
          have h2' : ((certOf P cs (s.fr s.n).fn).E (s.fr s.n).pc).testBit t = true := h2
          have o1 := bitsAll_iff.1 o1 t h1
          rw [h2'] at o1
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at o1
          rcases h3 with ⟨w, h3⟩ | ⟨i', h3, h4⟩
          · -- external
            have rx := o1.1.resolve_left (fun n => let ⟨i, h⟩ := exists_mem n; h3 i h)
            have m0 := co.ext (by rw [sg]; exact rx)
            refine ⟨.inr (w j (by omega) lt), fun _ => ⟨0, m0, ez, .inl ⟨fun j' hj' hd' => ?_, fun i' h => ?_⟩⟩⟩
            · rw [adopt_δ lt] at hd'; exact w j' (by omega) hd'
            · have h : mem ((certOf P cs (s.fr j).fn).H 0) i' := h
              rw [fo.h0] at h; exact not_mem_zero h
          · -- part of an argument
            have ra := bitsAll_iff.1 o1.2 i' h3
            rw [hn] at h4
            obtain ⟨_, _, cv⟩ := L.link j h0 (by omega) i' r h4
            refine (adopt_cov lt cv).mono (fun t ht => ok.esc t ?_) ?_
            · have ht : mem (escS P cs (s.fr j)) t := ht
              rw [escS_at ca] at ht; exact ht
            · intro t ht
              obtain ⟨a, ga, ma⟩ := ht.resolve_right (fun h => not_call_world ca h.2)
              rw [ha] at ga
              exact (co.arg i' a ga).ret (by rw [sg]; exact ra) t ma
      · rcases ok.own u ou with og | og
        · have hd := fresh og r h
          have := hid (E := fun _ => True) (H := fun _ _ => True) (S := fun t => t = u) (.base h) hd rfl
          exact ⟨(U r (.base h)).1, hδ (.base h), this.1, co.d0, fun k => absurd k this.2.1⟩
        · exact absurd (by simp [Op.defs]) og.2.1
      · rcases ok.own u ou with og | og
        · have hrr : Reach s.heap (· ∈ rs) r := .step (.base ho) he
          have hd : g.δ r = s.n := by
            refine pr hrr (fun k => ?_)
            obtain ⟨t, h1, h2, _⟩ := (U r hrr).2.2.2 k
            have og' := og
            simp only [ownGen, Bool.and_eq_true, sg] at og'
            rcases o2 with (o2 | o2) | ⟨⟨ov, nev⟩, o3 | ⟨dv, o3⟩⟩
            · rw [og'.2] at o2; cases o2
            · exact disj_mem o2 h1 h2
            · exact tu (co.taint (by rw [sg]; exact o3))
            · have bv : ∀ t, BB (tst ck (s.fr s.n)).B v t → mem ((certOf P cs (s.fr s.n).fn).F v) t :=
                fun t ht => mem_or.2 (ht.imp (fun h => mem_pow.2 h) id)
              have := (x.T.deep v dv ov (fun h => disj_mem o3 (bv v (.inl rfl)) h)
                (fun h => disj_mem o3 (bv 0 (.inr h)) x.e0) o (hr o ho) r he hf).2.2 k
              obtain ⟨t, a, b⟩ := this
              exact disj_mem o3 (bv t a) b
          have := hid (E := fun _ => True) (H := fun _ _ => True) (S := fun t => t = u) hrr hd rfl
          exact ⟨(U r hrr).1, .inl ⟨by rw [this.1]; exact co.d0, .inl this.1⟩, fun k => absurd k this.2.1⟩
        · exact absurd (by simp [Op.defs]) og.2.1
  · have hk : k < j := hk
    refine (x.S.calls k k0 (by omega)).imp (fun ⟨d1, a1, s1, c⟩ => ⟨d1, a1, s1, ?_⟩)
      (fun h => by simp only [setFr_ne (Nat.ne_of_lt hk)]; exact h)
    simp only [setFr_ne (Nat.ne_of_lt hk)]
    by_cases e : k + 1 = j
    · rw [e, setFr_eq, ← e]; exact c
    · rw [setFr_ne e]; exact c
  · have hk : k + 1 < j := hk
    simp only [setFr_ne (Nat.ne_of_lt hk), setFr_ne (show k ≠ j by omega)]; exact x.S.nd k k0 (by omega)

/-- Return to the world, or an exception that the world catches: the frames above `b` are gone. -/
theorem step_leave (x : Ctx ck s g F i) {b} (hb : b < s.n) (wb : WorldAt P s b) {Y : Addr → Prop}
    (hY : ∀ r, Y r → ∃ v, v ∈ i.op.uses ∧ r ∈ (s.fr s.n).val v) :
    SI ck { s with n := b, known := fun r => s.known r ∨ Y r } := by
  have us : ∀ r, Reach s.heap Y r → ∃ v, v ∈ i.op.uses ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r := by
    intro r h
    induction h with
    | base h => obtain ⟨v, a, b⟩ := hY _ h; exact ⟨v, a, .base b⟩
    | step _ e ih => obtain ⟨v, a, b⟩ := ih; exact ⟨v, a, b.step e⟩
  have L := x.S.low.reb (X := Reach s.heap Y) (known' := fun r => s.known r ∨ Y r) hb
    (fun r h => let ⟨v, a, b⟩ := us r h; let ⟨_, p, q⟩ := x.use a b; x.S.below (ck := ck) hb wb q p)
    (fun r r' h e => h.step e) (fun r h => let ⟨v, a, b⟩ := us r h; (x.use a b).1)
    (fun r h => h.imp id .base) (fun h0 i => by
      have aw := wb.resolve_left (by omega)
      obtain ⟨p, q⟩ := x.S.ext0 (ck := ck) h0 hb
      exact ⟨.inr ⟨rfl, aw⟩, p, q⟩)
  refine ⟨_, L.trunc (Nat.le_succ b), fun h0 => ?_, fun j h0 hj => ?_, fun j h0 hj => ?_⟩
  · have T := L.frame b h0 (Nat.lt_succ_self _)
    simp only at T
    show FInv _ b s.heap (tst ck (s.fr b)) (s.fr b).val
    rw [← world_stat ck (wb.resolve_left (by have h0 : 0 < b := h0; omega))]; exact T
  · have hj : j < b := hj
    exact x.S.calls j h0 (by omega)
  · have hj : j + 1 < b := hj
    exact x.S.nd j h0 (by omega)

/-! ### The world -/

theorem step_env (S : SInv (closedOf ck) s g) {h' k'} (e : Env s.heap s.known h' k') :
    SI ck { s with heap := h', known := k' } := by
  have G := S.low.glob
  cases e with
  | @write o f rs ho hr =>
    have o0 := G.kr ho
    have kX : ∀ r, Reach s.heap (· ∈ rs) r → g.K 0 r := fun r h =>
      Reach.inside (G.closed 0 (Nat.zero_le _)) (fun r h => G.kr (hr r h)) h
    have δo : g.δ o ≤ 0 := G.vis 0 (Nat.zero_le _) o o0
    have a : AttOK g s.n s.heap (tst ck (s.fr s.n)).H (tst ck (s.fr s.n)).E (Reach s.heap (· ∈ rs)) (g.δ o)
        (fun j => g.K j o ∨ True) (fun j i => g.A j i o) :=
      ⟨fun r r' h e => h.step e, fun r h => G.live 0 (Nat.zero_le _) r (kX r h),
        fun r h => G.vis _ (Nat.le_refl _) r (G.k0 _ (Nat.le_refl _) r (kX r h)),
        fun j hj r h _ => G.k0 j (by omega) r (kX r h), by omega, .inr trivial, fun _ _ _ => .inr trivial,
        fun _ => .inr trivial, fun h => absurd (.inr trivial) h,
        fun _ r h k => absurd (G.k0 _ (Nat.le_refl _) r (kX r h)) k⟩
    obtain ⟨g', L, T⟩ := storeK (f := f) S.low S.top (G.k0 _ (Nat.le_refl _) o o0) (fun r h => .base h)
      (fun _ => id) a (.inl trivial) (fun j _ hj _ => ⟨.inl (G.k0 j (by omega) o o0)⟩)
      (fun j _ hj _ _ nk => absurd (G.k0 j (by omega) o o0) nk)
    exact ⟨g', L, T, S.calls, S.nd⟩
  | @alloc o ob hu hl hr =>
    refine ⟨newGh g s.n o True 0, (S.low.new hu ⟨hl, fun f r h => ?_⟩).setKnown (fun r h => ?_),
      fun h0 => (S.top h0).new G hu, S.calls, S.nd⟩
    · have k := G.kr (hr f r h)
      exact ⟨G.live 0 (Nat.zero_le _) r k, Nat.le_trans (G.vis 0 (Nat.zero_le _) r k) (Nat.zero_le _), fun _ => k⟩
    · exact h.imp (G.world r) (fun h => ⟨trivial, h⟩)

/-! ## Main theorems -/

/-- The invariant is preserved, but the running frame may have become doomed. -/
theorem SInv.step {c} (S : SInv (closedOf ck) s g) (nt : NT P cs s)
    (st : Step P (.ok s) c) : ∃ s', c = .ok s' ∧ SI ck s' := by
  cases st with
  | @op _ F i l' m h0 hF hi ex hm =>
    refine ⟨_, rfl, ?_⟩
    have x : Ctx ck s g F i := ⟨S, h0, hF, hi, nt⟩
    generalize e : i.op = op at ex
    cases ex with
    | alloc h1 h2 h3 h4 => exact step_alloc x e hm h1 h2 h4
    | allocImmortal => exact step_allocImmortal x e hm
    | copy h1 => exact step_copy x e hm h1
    | load h1 => exact step_load x e hm h1
    | store h1 h2 => exact step_store x e hm h1 h2
    | storeNone h1 => exact x.keep hm S.low x.T' (by rw [e]; rfl)
    | extern h1 => exact step_extern x e hm h1
    | use => exact step_use x e hm
    | escape => exact step_escape x e hm
    | drop h1 h2 => exact step_drop x e hm h1 h2
    | phi h1 h2 => exact step_phi x e hm h1 h2
  | @opErr _ i h0 ia er =>
    obtain ⟨F, hF, hi⟩ := ia
    have x : Ctx ck s g F i := ⟨S, h0, hF, hi, nt⟩
    exfalso
    generalize e : i.op = op at er
    cases er with
    | load h1 h2 => exact h2 (x.use (by rw [e]; simp [Op.uses]) (.base h1)).1
    | store h1 h2 => exact h2 (x.use (by rw [e]; simp [Op.uses]) (.base h1)).1
    | use h1 h2 h3 => exact h3 (x.use (by rw [e]; exact h1) (.base h2)).1
    | call h1 h2 h3 => exact h3 (x.use (by rw [e]; exact h1) (.base h2)).1
    | drop h1 h2 => exact h2 (freeSet x e h1).1
  | call h0 ia =>
    obtain ⟨F, hF, hi⟩ := ia
    exact ⟨_, rfl, step_call (g := g) ⟨S, h0, hF, hi, nt⟩ rfl⟩
  | ret hn h0 ia ca hm hr =>
    obtain ⟨F, hF, hi⟩ := ia
    exact ⟨_, rfl, step_ret (g := g) ⟨S, by omega, hF, hi, nt⟩ hn h0 rfl ca hm hr⟩
  | @retWorld _ j v succs' hn wj ia =>
    obtain ⟨F, hF, hi⟩ := ia
    refine ⟨_, rfl, step_leave (g := g) (i := ⟨.ret v, succs'⟩) ⟨S, by omega, hF, hi, nt⟩ (by omega) wj (fun r h => ⟨v, ?_, h⟩)⟩
    simp [Op.uses]
  | throw hj wj ia =>
    obtain ⟨F, hF, hi⟩ := ia
    exact ⟨_, rfl, step_leave (g := g) ⟨S, by omega, hF, hi, nt⟩ hj wj (fun r h => h)⟩
  | enter h0 hG hv => exact ⟨_, rfl, step_enter S nt h0 hG hv⟩
  | env e => exact ⟨_, rfl, step_env S e⟩
  | envErr h1 h2 => exact absurd (S.low.glob.live 0 (Nat.zero_le _) _ (S.low.glob.kr h1)) h2

/-! ### Frames that will not be resumed

When a frame becomes doomed, the frames below it, down to the last one that called the world, will never run
again. The invariant is only maintained for a machine `t` without them. -/

/-- `t` is `s` without some frames: frame `j` of `t` is frame `φ j` of `s`. Frames are missing only directly
below a doomed one, and no frame is missing that called the world (it may catch an exception). -/
structure Trim (P : Program) (cs : Certificate) (s t : St) (φ : Nat → Nat) : Prop where
  heap : t.heap = s.heap
  known : t.known = s.known
  zero : φ 0 = 0
  top : φ t.n = s.n
  fr : ∀ j, 0 < j → j ≤ t.n → t.fr j = s.fr (φ j)
  lt : ∀ j, j < t.n → φ j < φ (j + 1)
  gap : ∀ j, j < t.n → φ (j + 1) = φ j + 1 ∨ (DM P cs (t.fr (j + 1)) ∧ WorldAt P t j)
  keep : ∀ k, k ≤ s.n → WorldAt P s k → ∃ j, j ≤ t.n ∧ φ j = k

section trim
variable {t : St} {φ : Nat → Nat}

theorem Trim.mono (T : Trim P cs s t φ) {i j} (h : i < j) (hj : j ≤ t.n) : φ i < φ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := T.lt j (by omega)
    by_cases e : i = j
    · subst e; exact this
    · have := ih (by omega) (by omega); omega

theorem Trim.inj (T : Trim P cs s t φ) {i j} (hi : i ≤ t.n) (h : φ i ≤ φ j) : i ≤ j := by
  apply Classical.byContradiction
  intro n
  have := T.mono (i := j) (j := i) (by omega) hi
  omega

theorem Trim.pos (T : Trim P cs s t φ) : 0 < t.n ↔ 0 < s.n := by
  constructor
  · intro h; have := T.mono h (Nat.le_refl _); rw [T.top] at this; omega
  · intro h
    apply Classical.byContradiction
    intro n
    have z : t.n = 0 := by omega
    have := T.top; rw [z, T.zero] at this; omega

theorem Trim.world (T : Trim P cs s t φ) {j} (hj : j ≤ t.n) : WorldAt P t j ↔ WorldAt P s (φ j) := by
  unfold WorldAt
  rcases Nat.eq_zero_or_pos j with z | z
  · subst z; simp [T.zero]
  · have := T.mono z hj
    rw [T.fr j z hj]
    constructor <;> exact fun h => .inr (h.resolve_left (by omega))

theorem Trim.frTop (T : Trim P cs s t φ) (h : 0 < t.n) : t.fr t.n = s.fr s.n := by
  rw [T.fr _ h (Nat.le_refl _), T.top]

theorem Trim.ls (T : Trim P cs s t φ) (h : 0 < t.n) : t.ls = s.ls := by
  unfold St.ls; rw [T.frTop h, T.heap, T.known]

/-- The frames above `j` leave. -/
theorem Trim.trunc (T : Trim P cs s t φ) {j k} (hj : j ≤ t.n) :
    Trim P cs { s with n := φ j, known := k } { t with n := j, known := k } φ where
  heap := T.heap
  known := rfl
  zero := T.zero
  top := rfl
  fr i h0 hi := T.fr i h0 (Nat.le_trans hi hj)
  lt i hi := T.lt i (Nat.lt_of_lt_of_le hi hj)
  gap i hi := T.gap i (Nat.lt_of_lt_of_le hi hj)
  keep k hk w := by
    have hk : k ≤ φ j := hk
    have := T.top ▸ (show φ j ≤ φ t.n by
      by_cases e : j = t.n
      · subst e; exact Nat.le_refl _
      · exact Nat.le_of_lt (T.mono (by omega) (Nat.le_refl _)))
    obtain ⟨i, a, b⟩ := T.keep k (by omega) w
    exact ⟨i, T.inj a (by rw [b]; exact hk), b⟩

/-- The running frame changes. -/
theorem Trim.setTop (T : Trim P cs s t φ) (h0 : 0 < t.n) {f h' k'}
    (d : DM P cs (s.fr s.n) → DM P cs f) :
    Trim P cs ⟨s.n, setFr s.fr s.n f, h', k'⟩ ⟨t.n, setFr t.fr t.n f, h', k'⟩ φ where
  heap := rfl
  known := rfl
  zero := T.zero
  top := T.top
  fr j h1 hj := by
    by_cases e : j = t.n
    · subst e; simp only [T.top, setFr_eq]
    · have := T.mono (show j < t.n by have : j ≤ t.n := hj; omega) (Nat.le_refl _)
      rw [T.top] at this
      simp only [setFr_ne e, setFr_ne (Nat.ne_of_lt this)]; exact T.fr j h1 hj
  lt := T.lt
  gap j hj := by
    have hj : j < t.n := hj
    refine (T.gap j hj).imp id (fun ⟨a, b⟩ => ⟨?_, ?_⟩)
    · by_cases e : j + 1 = t.n
      · simp only [e, setFr_eq]; rw [e, T.frTop h0] at a; exact d a
      · simp only [setFr_ne e]; exact a
    · unfold WorldAt; simp only [setFr_ne (Nat.ne_of_lt hj)]; exact b
  keep k hk w := by
    by_cases e : k = s.n
    · exact ⟨t.n, Nat.le_refl _, by rw [e]; exact T.top⟩
    · unfold WorldAt at w; simp only [setFr_ne e] at w; exact T.keep k hk w

/-- A new frame. -/
theorem Trim.push (T : Trim P cs s t φ) {f} :
    Trim P cs { s with n := s.n + 1, fr := setFr s.fr (s.n + 1) f }
      { t with n := t.n + 1, fr := setFr t.fr (t.n + 1) f } (fun j => if j = t.n + 1 then s.n + 1 else φ j) where
  heap := T.heap
  known := T.known
  zero := by rw [if_neg (by omega)]; exact T.zero
  top := by simp
  fr j h1 hj := by
    by_cases e : j = t.n + 1
    · subst e; simp only [if_true, setFr_eq]
    · have hj : j ≤ t.n := by have : j ≤ t.n + 1 := hj; omega
      have : φ j ≤ s.n := by
        rw [← T.top]
        by_cases e : j = t.n
        · subst e; exact Nat.le_refl _
        · exact Nat.le_of_lt (T.mono (by omega) (Nat.le_refl _))
      simp only [e, if_false, setFr_ne e, setFr_ne (show φ j ≠ s.n + 1 by omega)]; exact T.fr j h1 hj
  lt j hj := by
    have hj : j < t.n + 1 := hj
    rw [if_neg (show j ≠ t.n + 1 by omega)]
    by_cases e : j = t.n
    · subst e; rw [if_pos rfl, T.top]; omega
    · rw [if_neg (by omega)]; exact T.lt j (by omega)
  gap j hj := by
    have hj : j < t.n + 1 := hj
    rw [if_neg (show j ≠ t.n + 1 by omega)]
    by_cases e : j = t.n
    · subst e; rw [if_pos rfl, T.top]; exact .inl rfl
    · rw [if_neg (show j + 1 ≠ t.n + 1 by omega)]
      unfold WorldAt
      simp only [setFr_ne (show j ≠ t.n + 1 by omega), setFr_ne (show j + 1 ≠ t.n + 1 by omega)]
      exact T.gap j (by omega)
  keep k hk w := by
    have hk : k ≤ s.n + 1 := hk
    by_cases e : k = s.n + 1
    · exact ⟨t.n + 1, Nat.le_refl _, by simp [e]⟩
    · unfold WorldAt at w; simp only [setFr_ne e] at w
      obtain ⟨j, a, b⟩ := T.keep k (by omega) w
      exact ⟨j, Nat.le_succ_of_le a, by rw [if_neg (by omega)]; exact b⟩

/-- The missing frames have no part in a step. -/
theorem Trim.step {c} (T : Trim P cs s t φ) (ck : check P cs = true) (st : Step P (.ok s) c) :
    (c = .err ∧ Step P (.ok t) .err) ∨
    ∃ s' t' φ', c = .ok s' ∧ Step P (.ok t) (.ok t') ∧ Trim P cs s' t' φ' := by
  -- a doomed frame stays doomed
  have dd : ∀ {f : Frame} {i m} (_ : instrAt P f i) (_ : m ∈ i.succs) (v : Vals), DM P cs f →
      DM P cs ⟨f.fn, m, v⟩ := by
    intro f i m ia hm v d
    obtain ⟨_, _, _, _, io⟩ := instrOK ck ia
    exact (io.succ m hm).doom d
  -- the caller of a frame that returns is there
  have rr : ∀ {j v succs}, s.n = j + 1 → instrAt P (s.fr s.n) ⟨.ret v, succs⟩ →
      ∃ j', t.n = j' + 1 ∧ φ j' = j := by
    intro j v succs hn ia
    have p := T.pos.2 (by omega)
    obtain ⟨j', e⟩ : ∃ j', t.n = j' + 1 := ⟨t.n - 1, by omega⟩
    refine ⟨j', e, ?_⟩
    have tp := T.top
    rcases T.gap j' (by omega) with q | ⟨q, _⟩
    · rw [← e] at q; omega
    · rw [← e, T.frTop p] at q
      obtain ⟨_, _, _, _, io⟩ := instrOK ck ia
      have o := io.op
      simp only [checkOp, Bool.and_eq_true, Bool.not_eq_true'] at o
      have q : (certOf P cs (s.fr s.n).fn).X (s.fr s.n).pc = true := q
      rw [q] at o; exact absurd o.1.1 (by simp)
  cases st with
  | @op _ F i l' m h0 hF hi ex hm =>
    have p := T.pos.2 h0
    have tp := T.frTop p
    have := Step.op (s := t) p (by rw [tp]; exact hF) (by rw [tp]; exact hi) (by rw [T.ls p]; exact ex) hm
    rw [tp] at this
    exact .inr ⟨_, _, φ, rfl, this, T.setTop p (dd ⟨F, hF, hi⟩ hm _)⟩
  | opErr h0 ia er =>
    have p := T.pos.2 h0
    exact .inl ⟨rfl, .opErr p (by rw [T.frTop p]; exact ia) (by rw [T.ls p]; exact er)⟩
  | call h0 ia =>
    have p := T.pos.2 h0
    have := Step.call (s := t) p (by rw [T.frTop p]; exact ia)
    rw [T.frTop p] at this
    exact .inr ⟨_, _, _, rfl, this, T.push⟩
  | @ret _ j v succs' d gn args succs m rs hn hj ia ca hm hr =>
    obtain ⟨j', e, ej⟩ := rr hn ia
    have p : 0 < t.n := by omega
    have j0 : 0 < j' := by
      apply Classical.byContradiction
      intro n
      have : j' = 0 := by omega
      rw [this, T.zero] at ej; omega
    have fj : t.fr j' = s.fr j := by rw [T.fr j' j0 (by omega), ej]
    have := Step.ret (s := t) e j0 (by rw [T.frTop p]; exact ia) (by rw [fj]; exact ca) hm
      (by rw [T.frTop p]; exact hr)
    rw [fj] at this
    refine .inr ⟨_, _, φ, rfl, this, ?_⟩
    have T1 := (T.trunc (j := j') (k := s.known) (by omega)).setTop j0 (h' := s.heap) (k' := s.known)
      (f := ⟨(s.fr j).fn, m, setVal (s.fr j).val d rs⟩) (by simp only [ej]; exact dd ca hm _)
    simp only [ej] at T1
    have hh := T.heap
    have hk := T.known
    rw [show ({ t with n := j', fr := setFr t.fr j' ⟨(s.fr j).fn, m, setVal (s.fr j).val d rs⟩ } : St) =
      ⟨j', setFr t.fr j' ⟨(s.fr j).fn, m, setVal (s.fr j).val d rs⟩, s.heap, s.known⟩ by rw [← hh, ← hk]]
    exact T1
  | @retWorld _ j v succs' hn wj ia =>
    obtain ⟨j', e, ej⟩ := rr hn ia
    have p : 0 < t.n := by omega
    have := Step.retWorld (s := t) e ((T.world (by omega)).2 (by rw [ej]; exact wj)) (by rw [T.frTop p]; exact ia)
    rw [T.frTop p, T.known] at this
    refine .inr ⟨_, _, φ, rfl, this, ?_⟩
    have T1 := T.trunc (j := j') (k := fun r => s.known r ∨ r ∈ (s.fr s.n).val v) (by omega)
    rw [ej] at T1; exact T1
  | @throw _ i j hj wj ia =>
    obtain ⟨j', a, ej⟩ := T.keep j (by omega) wj
    have lt : j' < t.n := by
      apply Classical.byContradiction
      intro n
      have : j' = t.n := by omega
      rw [this, T.top] at ej; omega
    have p : 0 < t.n := by omega
    have := Step.throw (s := t) lt ((T.world (by omega)).2 (by rw [ej]; exact wj)) (by rw [T.frTop p]; exact ia)
    rw [T.frTop p, T.known] at this
    refine .inr ⟨_, _, φ, rfl, this, ?_⟩
    have T1 := T.trunc (j := j') (k := fun r => s.known r ∨ ∃ v, v ∈ i.op.uses ∧ r ∈ (s.fr s.n).val v) (by omega)
    rw [ej] at T1; exact T1
  | enter hw hG hv =>
    have := Step.enter (s := t) ((T.world (Nat.le_refl _)).2 (by rw [T.top]; exact hw)) hG
      (by rw [T.heap, T.known]; exact hv)
    exact .inr ⟨_, _, _, rfl, this, T.push⟩
  | @env _ h' k' e =>
    exact .inr ⟨_, _, φ, rfl, .env (s := t) (by rw [T.heap, T.known]; exact e),
      ⟨rfl, rfl, T.zero, T.top, T.fr, T.lt, T.gap, T.keep⟩⟩
  | envErr h1 h2 =>
    exact .inl ⟨rfl, .envErr (s := t) (by rw [T.heap, T.known]; exact h1) (by rw [T.heap]; exact h2)⟩

/-- When the running frame has become doomed, the frames between it and the world, `b`, can be forgotten. What
it got from them now simply belongs to the world. -/
theorem SInv.rebase (S : SInv (closedOf ck) s g) {b} (hb : b < s.n) (wb : WorldAt P s b) :
    SI ck { s with n := b + 1, fr := setFr s.fr (b + 1) (s.fr s.n) } := by
  have G := S.low.glob
  have T := S.top (by omega)
  let X : Addr → Prop := fun r => g.K s.n r ∧
    ∃ v, (tst ck (s.fr s.n)).V v ∧ Reach s.heap (· ∈ (s.fr s.n).val v) r
  have L := S.low.reb (X := X) (known' := s.known) hb
    (fun r ⟨_, v, a, b⟩ => let ⟨_, p, q⟩ := T.vals v a r b; S.below (ck := ck) hb wb q p)
    (fun r r' ⟨k, v, a, b⟩ e => ⟨G.closed _ (Nat.le_refl _) r r' k e, v, a, b.step e⟩)
    (fun r h => G.live _ (Nat.le_refl _) r h.1) (fun _ => .inl)
    (fun h0 i => by
      have aw := wb.resolve_left (by omega)
      obtain ⟨p, q⟩ := S.ext0 (ck := ck) h0 hb
      exact ⟨.inr ⟨rfl, aw⟩, p, q⟩)
  refine ⟨_, L.congr (fun j _ hj => ?_), fun _ => ?_, fun j h0 hj => ?_, fun j h0 hj => ?_⟩
  · have hj : j < b + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj), and_self]
  · simp only [setFr_eq]
    exact T.rebTop (fun _ h => h.1) (fun v hv r hr k => ⟨k, v, hv, hr⟩)
  · have hj : j < b + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj)]
    by_cases e : j = b
    · subst e; exact .inr (wb.resolve_left (by omega))
    · simp only [setFr_ne (show j + 1 ≠ b + 1 by omega)]; exact S.calls j h0 (by omega)
  · have hj : j + 1 < b + 1 := hj
    simp only [setFr_ne (Nat.ne_of_lt hj), setFr_ne (show j ≠ b + 1 by omega)]
    exact S.nd j h0 (by omega)

theorem Trim.rebase (T : Trim P cs s t φ) {b} (hb : b < t.n) (wb : WorldAt P t b)
    (nw : ∀ k, b < k → k < t.n → ¬ WorldAt P t k) (d : DM P cs (t.fr t.n)) :
    Trim P cs s { t with n := b + 1, fr := setFr t.fr (b + 1) (t.fr t.n) }
      (fun j => if j = b + 1 then s.n else φ j) where
  heap := T.heap
  known := T.known
  zero := by rw [if_neg (by omega)]; exact T.zero
  top := by simp
  fr j h1 hj := by
    have hj : j ≤ b + 1 := hj
    by_cases e : j = b + 1
    · subst e; simp only [if_true, setFr_eq]; exact T.frTop (by omega)
    · simp only [e, if_false, setFr_ne e]; exact T.fr j h1 (by omega)
  lt j hj := by
    have hj : j < b + 1 := hj
    rw [if_neg (show j ≠ b + 1 by omega)]
    by_cases e : j = b
    · subst e; rw [if_pos rfl, ← T.top]; exact T.mono hb (Nat.le_refl _)
    · rw [if_neg (by omega)]; exact T.lt j (by omega)
  gap j hj := by
    have hj : j < b + 1 := hj
    rw [if_neg (show j ≠ b + 1 by omega)]
    unfold WorldAt
    simp only [setFr_ne (show j ≠ b + 1 by omega)]
    by_cases e : j = b
    · subst e; simp only [setFr_eq]; exact .inr ⟨d, wb⟩
    · rw [if_neg (show j + 1 ≠ b + 1 by omega)]
      simp only [setFr_ne (show j + 1 ≠ b + 1 by omega)]; exact T.gap j (by omega)
  keep k hk w := by
    obtain ⟨j, a, e⟩ := T.keep k hk w
    by_cases c : j = t.n
    · refine ⟨b + 1, Nat.le_refl _, ?_⟩
      simp only [if_true]; rw [← e, c, T.top]
    · have : ¬ b < j := fun l => nw j l (by omega) ((T.world a).2 (by rw [e]; exact w))
      refine ⟨j, by show j ≤ b + 1; omega, ?_⟩
      rw [if_neg (by omega)]; exact e

end trim

/-- The invariant of the whole machine. -/
def WI (ck : check P cs = true) (s : St) : Prop :=
  ∃ t φ g, Trim P cs s t φ ∧ SInv (closedOf ck) t g ∧ NT P cs t

theorem last_world (P : Program) (s : St) : ∀ n, 0 < n →
    ∃ b, b < n ∧ WorldAt P s b ∧ ∀ k, b < k → k < n → ¬ WorldAt P s k := by
  intro n h
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases w : WorldAt P s n
    · exact ⟨n, Nat.lt_succ_self _, w, fun k _ _ => by omega⟩
    · obtain ⟨b, p, q, r⟩ := ih (by
        rcases Nat.eq_zero_or_pos n with z | z
        · exact absurd (.inl z) w
        · exact z)
      refine ⟨b, by omega, q, fun k h1 h2 => ?_⟩
      by_cases e : k = n
      · subst e; exact w
      · exact r k h1 (by omega)

/-- From the weak invariant after a step to the strong one. -/
theorem SI.strong {t : St} {φ} (T : Trim P cs s t φ) (I : SI ck t) : WI ck s := by
  obtain ⟨g, S⟩ := I
  by_cases c : 0 < t.n ∧ DM P cs (t.fr t.n)
  · obtain ⟨b, hb, wb, nw⟩ := last_world P t t.n c.1
    obtain ⟨g', S'⟩ := S.rebase (ck := ck) hb wb
    refine ⟨_, _, g', T.rebase hb wb nw c.2, S', fun j h0 e _ => ?_⟩
    have e : b = j := by simpa using e
    subst e
    simp only [setFr_ne (show b ≠ b + 1 by omega)]; exact wb.resolve_left (by omega)
  · exact ⟨t, φ, g, T, S, fun j _ e d => absurd ⟨by omega, by rw [e]; exact d⟩ c⟩

/-- The invariant is preserved, and no step leads to an error. -/
theorem WI.step {c} (I : WI ck s) (st : Step P (.ok s) c) : ∃ s', c = .ok s' ∧ WI ck s' := by
  obtain ⟨t, φ, g, T, S, nt⟩ := I
  rcases T.step ck st with ⟨_, st'⟩ | ⟨s', t', φ', e, st', T'⟩
  · obtain ⟨_, e, _⟩ := S.step (ck := ck) nt st'; cases e
  · obtain ⟨_, e', J⟩ := S.step (ck := ck) nt st'
    cases e'
    exact ⟨s', e, J.strong T'⟩

theorem WI.init (I : Init s) : WI ck s := by
  have n0 := I.n
  refine ⟨s, id, ⟨fun _ => s.known, fun _ _ => 0, fun _ _ _ => False, fun _ => 0⟩,
    ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => Nat.lt_succ_self _, fun _ _ => .inl rfl,
      fun k hk _ => ⟨k, hk, rfl⟩⟩, ?_, fun j _ e => by omega⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun r r' a e => ?_, fun _ => id, fun _ _ _ => id, fun _ _ => I.edge, fun _ _ => I.live,
      fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ h => absurd rfl h⟩
    exact ⟨(I.live _ (I.edge r r' (I.known r a) e)).alloc, Nat.le_refl _⟩
  all_goals (intros; omega)

theorem WI.steps {c} (I : Init s) (st : Steps P (.ok s) c) : ∃ s', c = .ok s' ∧ WI ck s' := by
  induction st with
  | refl => exact ⟨s, rfl, WI.init I⟩
  | tail _ b ih => obtain ⟨s', rfl, J⟩ := ih; exact J.step b

end main

/-- **Soundness.** If every function body checks against its own signature, assuming the signatures of
the others, then no reachable state of the whole program is an error. -/
theorem check_sound {P : Program} {cs : Certificate} (ck : check P cs = true) : Safe P := by
  intro s I st
  obtain ⟨_, e, _⟩ := WI.steps (ck := ck) I st
  cases e

end Borrowck

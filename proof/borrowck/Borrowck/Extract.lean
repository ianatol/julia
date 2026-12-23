import Borrowck.Calls
import Borrowck.Bits
/-! # What a successful check says, as propositions -/
namespace Borrowck

def certOf (P : Program) (cs : Certificate) (g : Nat) : FCert := match P[g]? with
  | some _ => cs.getD g default
  | none => default

def Closed (c : FCert) : Prop := ∀ v a b, mem (c.L v) a → mem (c.C a) b → mem (c.L v) b

theorem default_L (v) : (default : FCert).L v = 0 := by
  show (#[] : Array BitSet).getD v 0 = 0
  rw [Array.getD_eq_get?, array_none (Nat.zero_le _)]; rfl

variable {P : Program} {cs : Certificate}

theorem check_func (h : check P cs = true) {g F} (hF : P[g]? = some F) :
    checkFunc P F (certOf P cs g) = true := by
  unfold check at h
  rw [List.all_eq_true] at h
  have lt : g < P.size := by
    apply Classical.byContradiction
    intro h; rw [array_none (by omega)] at hF; cases hF
  have := h g (List.mem_range.2 lt)
  rw [hF] at this
  unfold certOf; rw [hF]; exact this

structure FuncOK (P : Program) (F : Func) (c : FCert) : Prop where
  h0 : c.H 0 = 0
  e0 : mem (c.E 0) 0
  o0 : c.O 0 = 0
  closed : Closed c
  param : ∀ i, i < F.sig.args.length → checkParam F c i = true
  instr : ∀ n i, F.code[n]? = some i → checkInstr P F c n i = true

theorem funcOK {F c} (h : checkFunc P F c = true) : FuncOK P F c := by
  simp only [checkFunc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c'⟩, d⟩, e⟩, f⟩ := h
  refine ⟨a, b, c', ?_, e, ?_⟩
  · intro v x y hx hy
    exact sub_mem (bitsAll_iff.1 (d v (getD_ne hx)) x hx) hy
  · intro n i hi
    have lt : n < F.code.size := by
      apply Classical.byContradiction
      intro h; rw [array_none (by omega)] at hi; cases hi
    have := f n lt
    rw [hi] at this; exact this

theorem closedOf (h : check P cs = true) (g) : Closed (certOf P cs g) := by
  cases hF : P[g]? with
  | some F => exact (funcOK (check_func h hF)).closed
  | none =>
    intro v a b m; unfold certOf at m; rw [hF, default_L] at m; exact absurd m not_mem_zero

theorem contains_iff {l : List Nat} {a} : l.contains a = true ↔ a ∈ l := by simp

structure SuccOK (P : Program) (c : FCert) (n : Nat) (op : Op) (m : Nat) : Prop where
  doom : c.X n = true → c.X m = true
  esc : ∀ t, mem (escAfter P c (c.E n) op) t → mem (c.E m) t
  live : ∀ v, mem (c.V m) v → (mem (c.V n) v ∨ v ∈ op.defs) ∧ ∀ t, mem (c.L v) t → ¬ mem (freed c op) t
  own : ∀ a, mem (c.O m) a → ownGen P op a = true ∨
    (mem (c.O n) a ∧ a ∉ op.defs ∧ ¬ mem (freed c op) a)
  deep : ∀ a, mem (c.O m) a → mem (c.D m) a → ownGen P op a = true ∨
    (mem (c.D n) a ∧ ∀ t, mem (c.F a) t → ¬ mem (freed c op) t)

structure InstrOK (P : Program) (F : Func) (c : FCert) (n : Nat) (i : Instr) : Prop where
  e0 : mem (c.E n) 0
  uses : ∀ v, v ∈ i.op.uses → mem (c.V n) v
  op : checkOp P F c n i.op = true
  succ : ∀ m, m ∈ i.succs → SuccOK P c n i.op m

theorem succOK {c n op m} (h : checkSucc P c n op m = true) : SuccOK P c n op m := by
  simp only [checkSucc, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, x⟩, b⟩, c'⟩, d⟩ := h
  refine ⟨fun h => by simpa [h] using x, fun t => sub_mem a, ?_, ?_, ?_⟩
  · intro v hv
    have := bitsAll_iff.1 b v hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, contains_iff] at this
    exact ⟨this.1, fun t x y => disj_mem this.2 x y⟩
  · intro a ha
    have := bitsAll_iff.1 c' a ha
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    refine this.imp id (fun x => ⟨x.1.1, fun m => ?_, fun m => ?_⟩)
    · rw [contains_iff.2 m] at x; cases x.1.2
    · unfold mem at m; rw [x.2] at m; cases m
  · intro a ha hd
    have := bitsAll_iff.1 d a (mem_and.2 ⟨ha, hd⟩)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    exact this.imp id (fun x => ⟨x.1, fun t p q => disj_mem x.2 p q⟩)

theorem FuncOK.at {F c} (h : FuncOK P F c) {n i} (hi : F.code[n]? = some i) : InstrOK P F c n i := by
  have := h.instr n i hi
  simp only [checkInstr, Bool.and_eq_true, List.all_eq_true] at this
  obtain ⟨⟨⟨a, b⟩, c'⟩, d⟩ := this
  exact ⟨a, b, c', fun m hm => succOK (d m hm)⟩

structure ArgOK (sig : Sig) (c : FCert) (x : Bool) (e' : BitSet) (d v : Var) (s : ArgSig) : Prop where
  esc : s.esc = true → x = false → ∀ t, mem (c.L v) t → c.H t = 0
  ret : s.ret = true → ∀ t, mem (c.L v) t → mem (c.L d) t
  ext : s.ext = true → ∀ t, mem (c.L v) t → (t ≠ 0 → mem (c.C t) 0) ∧
    (x = false → mem e' t → ∀ i, mem (c.H t) i → (sig.arg i).ext = true)
  taint : s.taint = true → ∀ t, mem (c.L v) t → (t ≠ 0 → mem (c.B t) 0) ∧
    (x = false → mem e' t → ∀ i, mem (c.H t) i → (sig.arg i).taint = true)

theorem argOK {sig c x e' d v s} (h : checkArg sig c x e' d v s = true) : ArgOK sig c x e' d v s := by
  simp only [checkArg, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', or_assoc] at h
  obtain ⟨⟨⟨a, b⟩, c'⟩, d⟩ := h
  have aux : ∀ {x y : Bool}, (x = false ∨ y = true) → x = true → y = true := by
    intro x y h e; subst e; simpa using h
  refine ⟨fun e hx t m => ?_, fun e t m => sub_mem (aux b e) m, fun e t m => ?_, fun e t m => ?_⟩
  · have := bitsAll_iff.1 ((a.resolve_left (by simp [e])).resolve_left (by simp [hx])) t m
    simpa using this
  · have := bitsAll_iff.1 (aux c' e) t m
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', or_assoc] at this
    exact ⟨fun n => this.1.resolve_left n, fun hx m => bitsAll_iff.1 (aux (this.2.resolve_left (by simp [hx])) m)⟩
  · have := bitsAll_iff.1 (aux d e) t m
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', or_assoc] at this
    exact ⟨fun n => this.1.resolve_left n, fun hx m => bitsAll_iff.1 (aux (this.2.resolve_left (by simp [hx])) m)⟩

theorem argsOK {sig c x e' d} : ∀ {vs : List Var} {ss : List ArgSig}, checkArgs sig c x e' d vs ss = true → vs.length = ss.length ∧
    ∀ (i : Nat) v, vs[i]? = some v → ArgOK sig c x e' d v (ss[i]?.getD ({} : ArgSig))
  | [], [], _ => ⟨rfl, fun i v h => by simp at h⟩
  | [], _ :: _, h => by simp [checkArgs] at h
  | _ :: _, [], h => by simp [checkArgs] at h
  | v :: vs, s :: ss, h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    obtain ⟨l, r⟩ := argsOK h.2
    refine ⟨by simp [l], fun i v' hv => ?_⟩
    cases i with
    | zero => simp at hv; subst hv; simpa using argOK h.1
    | succ i => simp at hv; simpa using r i v' hv

theorem mem_escArgs {c : FCert} : ∀ {vs : List Var} {ss : List ArgSig} {i : Nat} {v t}, vs[i]? = some v →
    (ss[i]?.getD ({} : ArgSig)).esc = true → mem (c.L v) t → mem (escArgs c vs ss) t
  | [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | v :: vs, s :: ss, i, v', t, h, e, m => by
    unfold escArgs; rw [mem_or]
    cases i with
    | zero => simp at h e; subst h; rw [e]; exact .inl m
    | succ i => simp at h e; exact .inr (mem_escArgs h (by simpa using e) m)

theorem escAfter_mono {c : FCert} {e op t} (m : mem e t) : mem (escAfter P c e op) t := by
  unfold escAfter; split
  · exact mem_or.2 (.inl m)
  · split
    · exact m
    · exact mem_or.2 (.inl m)
  · exact mem_or.2 (.inl m)
  · exact m

end Borrowck

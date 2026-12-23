import Borrowck.Heap
/-! # What the checks say about code: live variables are usable -/
namespace Borrowck

variable {P : Program} {F : Func}

theorem useObj_iff {U v} : useObj F U v = true ↔ mem U v ∧ F.kind v = .obj := by
  unfold useObj mem; simp

theorem dstObj_iff {d} : dstObj F d = true ↔ F.kind d = .obj ∧ ¬ F.inFin d = true := by
  unfold dstObj; simp

theorem fits_iff {v d} : fits F v d = true ↔ F.reg v = F.reg d ∨ F.reg v = 0 := by
  unfold fits; simp

theorem mem_pairs {ps as : List (Option Var)} {p a} (h : (p, a) ∈ pairs ps as) : some p ∈ ps ∧ some a ∈ as := by
  unfold pairs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨x, y⟩, m, e⟩ := h
  cases x <;> cases y <;> simp at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨(List.of_mem_zip m).1, (List.of_mem_zip m).2⟩

theorem shape_pair {ps as : List (Option Var)} (h : shapeOk F ps as = true) {a} (m : some a ∈ as) : ∃ p, (p, a) ∈ pairs ps as := by
  induction ps generalizing as with
  | nil => cases as with
    | nil => cases m
    | cons _ _ => simp [shapeOk] at h
  | cons p ps ih =>
    cases as with
    | nil => cases m
    | cons x as =>
      have lift : ∀ {q}, (q, a) ∈ pairs ps as → (q, a) ∈ pairs (p :: ps) (x :: as) := by
        intro q i; unfold pairs at *
        rw [List.zip_cons_cons, List.filterMap_cons]; split
        · exact i
        · exact .tail _ i
      rcases List.mem_cons.1 m with e | m
      · subst e
        cases p with
        | none => simp [shapeOk] at h
        | some p => exact ⟨p, by unfold pairs; simp⟩
      · have : shapeOk F ps as = true := by
          cases p <;> cases x <;> simp [shapeOk] at h
          · exact h
          · exact h.2
          · exact h
        obtain ⟨q, i⟩ := ih this m
        exact ⟨q, lift i⟩

theorem uses_mem {U op v} (h : opOk P F U op = true) (m : v ∈ op.uses) : mem U v := by
  have args : ∀ {G : Func} {as : List (Option Var)}, argsOk F G U as = true → v ∈ as.filterMap id → mem U v := by
    intro G as h m
    unfold argsOk at h; simp only [Bool.and_eq_true] at h
    simp only [List.mem_filterMap, id] at m
    obtain ⟨_, m, rfl⟩ := m
    obtain ⟨p, i⟩ := shape_pair h.1.1 m
    have := List.all_eq_true.1 h.1.2 _ i
    unfold argOk at this; simp only [Bool.and_eq_true] at this
    exact this.1.1
  cases op with
  | alloc d vs =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at h
    exact (useObj_iff.1 (h.2 v m).1).1
  | copy d vs =>
    simp only [opOk] at h
    split at h
    · simp only [List.all_eq_true, Bool.and_eq_true] at h
      exact (useObj_iff.1 (h v m).1).1
    · simp only [List.all_eq_true, Bool.and_eq_true] at h
      exact (h.2 v m).1.1
    · cases h
  | load d w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.2).1
  | store w x =>
    simp only [opOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact (useObj_iff.1 h.1.1).1
    · cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.2).1
  | read w => cases List.mem_singleton.1 m; exact (useObj_iff.1 h).1
  | write w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1).1
  | global d g => cases m
  | call d f as =>
    simp only [opOk] at h; split at h
    · simp only [Bool.and_eq_true] at h; exact args h.1 m
    · cases h
  | spawn d f as =>
    simp only [opOk] at h; split at h
    · simp only [Bool.and_eq_true] at h; exact args h.1.1.1 m
    · cases h
  | join d w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.1.1.1).1
  | send w x =>
    simp only [opOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact (useObj_iff.1 h.1.1.1).1
    · cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.1.2).1
  | recv d w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.1).1
  | pres k w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.1.2).1
  | ptr d k => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact h.1.1.1.1.2
  | pacc p o l w => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact h.1.1
  | unpres k => cases m
  | fin w f => simp only [opOk, Bool.and_eq_true] at h; cases List.mem_singleton.1 m; exact (useObj_iff.1 h.1.1).1
  | release i vs =>
    simp only [opOk, List.all_eq_true, Bool.and_eq_true] at h
    exact (useObj_iff.1 (h v m).1).1

/-- The variables that are usable after an operation. -/
def after (P : Program) (F : Func) (U : VarSet) (op : Op) : VarSet := insertOpt (remove U (opKill P F op)) op.dst

theorem mem_after {U op v} : mem (after P F U op) v ↔ (mem U v ∧ opKill P F op v = false) ∨ op.dst = some v := by
  unfold after; rw [mem_insertOpt, mem_remove]

theorem checkOps_cons {h U op ops t} : checkOps P F h U (op :: ops) t = true ↔
    opOk P F U op = true ∧ handlerOk F h (remove U (opKill P F op)) = true ∧ checkOps P F h (after P F U op) ops t = true := by
  simp only [checkOps, Bool.and_eq_true, after, and_assoc]

/-- All blocks were checked, also those that do not exist. -/
def BlocksOk (P : Program) (F : Func) : Prop := ∀ b, checkBlock P F (F.block b) = true

theorem live_mem (bo : BlocksOk P F) {h ops t v} (l : LiveAt F h ops t v) : ∀ U, checkOps P F h U ops t = true → mem U v := by
  have blk : ∀ b, checkOps P F (F.block b).handler (F.block b).inn (F.block b).ops (F.block b).term = true := by
    intro b; have := bo b; unfold checkBlock at this; simp only [Bool.and_eq_true] at this; exact this.2
  induction l with
  | use m => intro U c; exact uses_mem (checkOps_cons.1 c).1 m
  | skip n _ ih =>
    intro U c
    rcases mem_after.1 (ih _ (checkOps_cons.1 c).2.2) with x | x
    · exact x.1
    · exact absurd x n
  | opThrows _ ih =>
    intro U c
    have x := (checkOps_cons.1 c).2.1
    exact (mem_remove.1 (mem_sub x (ih _ (blk _)))).1
  | goto m _ ih =>
    intro U c
    simp only [checkOps, termOk, Bool.and_eq_true, List.all_eq_true] at c
    exact mem_sub (c.1 _ m) (ih _ (blk _))
  | ret =>
    intro U c
    simp only [checkOps, termOk, Bool.and_eq_true] at c
    exact (useObj_iff.1 c.1.1.1).1
  | throw _ ih =>
    intro U c
    simp only [checkOps, handlerOk, Bool.and_eq_true] at c
    exact mem_sub c.2 (ih _ (blk _))

theorem live_block (bo : BlocksOk P F) {b v} (l : LiveB F b v) : mem (F.block b).inn v := by
  have := bo b; unfold checkBlock at this; simp only [Bool.and_eq_true] at this
  exact live_mem bo l _ this.2

theorem checkBlock_default : checkBlock P F {} = true := by
  simp [checkBlock, handlerVars, checkOps, termOk, handlerOk]

/-- What `check` gives for each function. -/
structure FuncOk (P : Program) (F : Func) : Prop where
  blocks : BlocksOk P F
  entry : ∀ v, mem (F.block 0).inn v → some v ∈ F.params

theorem arr_all {α} {p : α → Bool} {xs : Array α} (h : xs.all p = true) {i : Nat} {x} (e : xs[i]? = some x) : p x = true := by
  obtain ⟨l, e⟩ := Array.getElem?_eq_some_iff.1 e
  subst e
  exact (Array.all_eq_true ..).1 h ⟨i, l⟩

theorem checkFunc_ok (h : checkFunc P F = true) : FuncOk P F := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun b => ?_, fun v m => ?_⟩
  · unfold Func.block
    cases e : F.blocks[b]? with
    | none => exact checkBlock_default
    | some B => exact arr_all h.2 e
  · have := mem_ofList.1 (mem_sub h.1.2 m)
    simp only [List.mem_filterMap, id] at this
    obtain ⟨_, m, rfl⟩ := this; exact m

/-- What `check` gives. -/
structure ProgOk (P : Program) : Prop where
  funcs : ∀ (f : Nat) F, P.funcs[f]? = some F → FuncOk P F
  quiet : ∀ (f : Nat) F, P.funcs[f]? = some F → isQuiet P f = true → ∀ b op, op ∈ (F.block b).ops → quietOp P F op = true
  entry : ∃ F, P.funcs[P.entry]? = some F ∧ ∀ p, some p ∈ F.params → F.kind p = .obj ∧ ¬ F.inFin p = true

theorem check_ok (h : check P = true) : ProgOk P := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun f F e => checkFunc_ok (arr_all h.1.1 e), fun f F e q b op m => ?_, ?_⟩
  · have := h.1.2
    unfold checkQuiet at this
    rw [List.all_eq_true] at this
    have lt := (Array.getElem?_eq_some_iff.1 e).1
    have := this f (List.mem_range.2 lt)
    rw [q, e] at this
    simp only [Bool.not_true, Bool.false_or] at this
    unfold Func.block at m
    cases e : F.blocks[b]? with
    | none => rw [e] at m; cases m
    | some B => rw [e] at m; exact List.all_eq_true.1 (arr_all this e) op m
  · have := h.2
    unfold entryOk at this
    split at this
    · refine ⟨_, by assumption, fun p m => ?_⟩
      have := List.all_eq_true.1 this _ m
      simpa using this
    · cases this

end Borrowck

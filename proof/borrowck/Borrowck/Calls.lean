import Borrowck.Exec
/-! # Calls, tasks, returns and exceptions preserve the invariant -/
namespace Borrowck

variable {P : Program} {A : AS}

/-! ## Arguments -/

theorem bind_mem {ps as : List (Option Var)} {val : Vals} {p x} (h : x ∈ bind ps as val p) :
    ∃ a, (p, a) ∈ pairs ps as ∧ x ∈ val a := by
  induction ps generalizing as with
  | nil => cases as <;> simp [bind] at h
  | cons q ps ih =>
    cases as with
    | nil => cases q <;> simp [bind] at h
    | cons a as =>
      have lift : ∀ {r}, r ∈ pairs ps as → r ∈ pairs (q :: ps) (a :: as) := by
        intro r i; unfold pairs at *
        rw [List.zip_cons_cons, List.filterMap_cons]; split
        · exact i
        · exact .tail _ i
      cases q with
      | none => obtain ⟨b, i, m⟩ := ih (by simpa [bind] using h); exact ⟨b, lift i, m⟩
      | some q =>
        cases a with
        | none => obtain ⟨b, i, m⟩ := ih (by simpa [bind] using h); exact ⟨b, lift i, m⟩
        | some a =>
          simp only [bind] at h
          by_cases e : p = q
          · subst e; rw [upd_same] at h; exact ⟨a, by unfold pairs; simp, h⟩
          · rw [upd_ne e] at h; obtain ⟨b, i, m⟩ := ih h; exact ⟨b, lift i, m⟩

theorem shape_param {G : Func} {ps as : List (Option Var)} (h : shapeOk G ps as = true) {p} (m : some p ∈ ps) :
    G.kind p = .obj ∨ ∃ a, (p, a) ∈ pairs ps as := by
  induction ps generalizing as with
  | nil => cases m
  | cons q ps ih =>
    cases as with
    | nil => cases q <;> simp [shapeOk] at h
    | cons a as =>
      have lift : ∀ {r}, r ∈ pairs ps as → r ∈ pairs (q :: ps) (a :: as) := by
        intro r i; unfold pairs at *
        rw [List.zip_cons_cons, List.filterMap_cons]; split
        · exact i
        · exact .tail _ i
      have tl : shapeOk G ps as = true := by
        cases q <;> cases a <;> simp [shapeOk] at h
        · exact h
        · exact h.2
        · exact h
      rcases List.mem_cons.1 m with e | m
      · subst e
        cases a with
        | none => simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at h; exact .inl h.1
        | some a => exact .inr ⟨a, by unfold pairs; simp⟩
      · rcases ih tl m with k | ⟨b, i⟩
        · exact .inl k
        · exact .inr ⟨b, lift i⟩

/-- What `argOk` says. -/
structure ArgOk (F G : Func) (U : VarSet) (ps : List (Var × Var)) (p a : Var) : Prop where
  use : mem U a
  kind : (G.kind p = .obj ∧ F.kind a = .obj) ∨ ∃ n K m, G.kind p = .ptr 0 n ∧ F.kind a = .ptr K m ∧ n ≤ m ∧
    ¬ F.inFin a = true ∧ ¬ G.inFin p = true ∧ (G.reg p = 0 ∨ F.reg a ≠ 0 ∨ G.mode (G.reg p) = .borrow)
  zero : G.reg p = 0 → F.reg a = 0
  nz : G.reg p ≠ 0 → (F.reg a = 0 ∧ G.mode (G.reg p) ≠ .fin) ∨ (sigma F G ps (G.reg p) = some (F.reg a) ∧
    ((G.mode (G.reg p) = .borrow ∧ F.mode (F.reg a) ≠ .fin) ∨ (G.mode (G.reg p) = .mut ∧ F.writable (F.reg a) = true) ∨
      (G.mode (G.reg p) = .move ∧ F.owned (F.reg a) = true)))

theorem argOk_iff {F G : Func} {U ps p a} (h : argOk F G U ps (p, a) = true) : ArgOk F G U ps p a := by
  unfold argOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨u, k⟩, r⟩ := h
  refine ⟨u, ?_, fun z => ?_, fun z => ?_⟩
  · split at k
    · next e e' => exact .inl ⟨e, e'⟩
    · next e e' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at k
      obtain ⟨⟨⟨⟨rfl, le⟩, n1⟩, n2⟩, c⟩ := k
      refine .inr ⟨_, _, _, e, e', le, ?_, ?_, ?_⟩
      · rw [n1]; exact Bool.false_ne_true
      · rw [n2]; exact Bool.false_ne_true
      · rcases c with (c | c) | c
        · exact .inl c
        · exact .inr (.inl c)
        · exact .inr (.inr c)
    · cases k
  · simpa [z] using r
  · simp only [beq_iff_eq, z, if_false, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at r
    rcases r with r | ⟨s, r⟩
    · exact .inl r
    · refine .inr ⟨s, ?_⟩
      split at r
      · next e => exact .inl ⟨e, by simpa using r⟩
      · next e => exact .inr (.inl ⟨e, r⟩)
      · next e => exact .inr (.inr ⟨e, r⟩)
      · cases r

theorem ArgOk.notFin {F G : Func} {U ps p a} (h : ArgOk F G U ps p a) : ¬ F.inFin a = true := by
  by_cases z : G.reg p = 0
  · exact notFin_of_zero (h.zero z)
  · rcases h.nz z with x | ⟨_, x⟩
    · exact notFin_of_zero x.1
    · rcases x with x | x | x
      · unfold Func.inFin; simp [x.2]
      · exact notFin_of_writable x.2
      · exact notFin_of_owned x.2

theorem ArgOk.notFinP {F G : Func} {U ps p a} (h : ArgOk F G U ps p a) : ¬ G.inFin p = true := by
  by_cases z : G.reg p = 0
  · exact notFin_of_zero z
  · unfold Func.inFin
    rcases h.nz z with x | ⟨_, x⟩
    · simp [x.2]
    · rcases x with x | x | x <;> simp [x.1]

theorem sigma_some {F G : Func} {ps g r} (h : sigma F G ps g = some r) :
    ∃ p a, (p, a) ∈ ps ∧ G.reg p = g ∧ F.reg a = r ∧ r ≠ 0 := by
  unfold sigma at h
  rw [Option.map_eq_some'] at h
  obtain ⟨⟨p, a⟩, f, rfl⟩ := h
  have := List.find?_some f
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
  exact ⟨p, a, List.mem_of_find?_eq_some f, this.1, rfl, this.2⟩

structure ArgsOk (F G : Func) (U : VarSet) (as : List (Option Var)) : Prop where
  shape : shapeOk G G.params as = true
  arg : ∀ p a, (p, a) ∈ pairs G.params as → ArgOk F G U (pairs G.params as) p a
  alias : ∀ p a p' a', (p, a) ∈ pairs G.params as → (p', a') ∈ pairs G.params as → F.reg a ≠ 0 → F.reg a = F.reg a' →
    G.reg p = G.reg p' ∨ (G.mode (G.reg p) = .borrow ∧ G.mode (G.reg p') = .borrow)

theorem argsOk_iff {F G : Func} {U as} (h : argsOk F G U as = true) : ArgsOk F G U as := by
  unfold argsOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.1, fun p a m => argOk_iff (h.1.2 _ m), fun p a p' a' m m' n e => ?_⟩
  have := h.2 _ m _ m'
  unfold aliasOk at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at this
  rcases this with ((x | x) | x) | x
  · exact .inl x
  · exact absurd x n
  · exact absurd e x
  · exact .inr x

/-- What the call lends or gives for region `g`. -/
theorem ArgsOk.region {F G : Func} {U as} (h : ArgsOk F G U as) {g r} (s : sigma F G (pairs G.params as) g = some r) :
    g ≠ 0 ∧ r ≠ 0 ∧ ((G.mode g = .borrow ∧ F.mode r ≠ .fin) ∨ (G.mode g = .mut ∧ F.writable r = true) ∨
      (G.mode g = .move ∧ F.owned r = true)) := by
  obtain ⟨p, a, m, rfl, rfl, n⟩ := sigma_some s
  have x := h.arg p a m
  have z : G.reg p ≠ 0 := fun z => n (x.zero z)
  refine ⟨z, n, ?_⟩
  rcases x.nz z with y | y
  · exact absurd y.1 n
  · exact y.2

theorem ArgsOk.regions {F G : Func} {U as} (h : ArgsOk F G U as) {g g' r} (s : sigma F G (pairs G.params as) g = some r)
    (s' : sigma F G (pairs G.params as) g' = some r) : g = g' ∨ (G.mode g = .borrow ∧ G.mode g' = .borrow) := by
  obtain ⟨p, a, m, rfl, e, n⟩ := sigma_some s
  obtain ⟨p', a', m', rfl, e', _⟩ := sigma_some s'
  exact h.alias p a p' a' m m' (e ▸ n) (e.trans e'.symm)

/-- The caller gives region `r` away. -/
def moved (F G : Func) (as : List (Option Var)) (r : Reg) : Bool :=
  (pairs G.params as).any fun (p, a) => G.reg p != 0 && r != 0 && F.reg a == r && G.mode (G.reg p) == .move

theorem moved_iff {F G : Func} {as r} : moved F G as r = true ↔
    ∃ p a, (p, a) ∈ pairs G.params as ∧ G.reg p ≠ 0 ∧ r ≠ 0 ∧ F.reg a = r ∧ G.mode (G.reg p) = .move := by
  unfold moved
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, a⟩, m, e⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
    exact ⟨p, a, m, e.1.1.1, e.1.1.2, e.1.2, e.2⟩
  · rintro ⟨p, a, m, a1, a2, a3, a4⟩
    exact ⟨(p, a), m, by simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩⟩

theorem ArgsOk.moved_owned {F G : Func} {U as} (h : ArgsOk F G U as) {r} (m : moved F G as r = true) : F.owned r = true := by
  obtain ⟨p, a, i, n, n', rfl, e⟩ := moved_iff.1 m
  rcases (h.arg p a i).nz n with x | ⟨_, x | x | x⟩
  · exact absurd x.1 n'
  · rw [e] at x; cases x.1
  · rw [e] at x; cases x.1
  · exact x.2

/-- Regions with a `move` parameter are moved, the others are not. -/
theorem ArgsOk.moved_sigma {F G : Func} {U as} (h : ArgsOk F G U as) {g r} (s : sigma F G (pairs G.params as) g = some r) :
    moved F G as r = true ↔ G.mode g = .move := by
  obtain ⟨p, a, i, rfl, rfl, n⟩ := sigma_some s
  constructor
  · intro m
    obtain ⟨p', a', i', n', _, e, e'⟩ := moved_iff.1 m
    rcases h.alias p a p' a' i i' n e.symm with x | x
    · rw [x]; exact e'
    · rw [e'] at x; cases x.2
  · intro m
    exact moved_iff.2 ⟨p, a, i, (h.region s).1, n, rfl, m⟩

theorem callKill_false {F G : Func} {as v} (h : callKill F G as v = false) :
    moved F G as (F.reg v) = false ∧ ∀ p a, (p, a) ∈ pairs G.params as → G.reg p ≠ 0 → F.reg a = F.reg v → F.reg v ≠ 0 →
      F.isPtr v = true → G.mode (G.reg p) ≠ .mut := by
  unfold callKill at h
  rw [List.any_eq_false] at h
  constructor
  · apply Bool.eq_false_iff.2
    intro m
    obtain ⟨p, a, i, a1, a2, a3, a4⟩ := moved_iff.1 m
    exact h _ i (by simp [a1, a2, a3, a4])
  · intro p a i a1 a2 a3 a4 a5
    exact h _ i (by simp [a1, a2, a3, a4, a5])

/-! ## New frames -/

/-- A frame at the start of `G`. -/
def AF.start (G : Func) (val : Vals) (I : Reg → Inst) : AF :=
  { F := G, val, opn := fun _ => false, U := mem (G.block 0).inn, L := LiveB G 0, I, dst := none }

/-- `A` with other tasks and a later time. -/
def AS.later (A : AS) (τ : Nat → AT) (n nx : Nat) : AS := { A with tasks := τ, tn := n, next := nx }

/-- The instances of the regions of a new frame. -/
def callI (F G : Func) (as : List (Option Var)) (I : Reg → Inst) (nx : Nat) (g : Reg) : Inst :=
  match sigma F G (pairs G.params as) g with
  | some r => I r
  | none => (nx, g)

theorem callI_some {F G : Func} {as I nx g r} (h : sigma F G (pairs G.params as) g = some r) : callI F G as I nx g = I r := by
  unfold callI; rw [h]
theorem callI_none {F G : Func} {as I nx g} (h : sigma F G (pairs G.params as) g = none) : callI F G as I nx g = (nx, g) := by
  unfold callI; rw [h]

theorem start_ok {G : Func} (fo : FuncOk P G) {slf bl af U as} (f : FrameOk A slf bl af) (ao : ArgsOk af.F G U as)
    (lk : ∀ a, some a ∈ as → ∀ x, x ∈ af.val a → Look A slf bl af a x) {τ n nx nx0 slf' bl'}
    (nx1 : A.next ≤ nx0) (nx2 : nx0 < nx) (es : slf'.isSome = slf.isSome)
    (low : (∀ p, some p ∈ G.params → G.kind p = .obj) ∨
      ∀ lo, lo = af ∨ lo ∈ bl → ∃ lo', lo' ∈ bl' ∧ lo'.val = lo.val ∧ lo'.opn = lo.opn) :
    FrameOk (A.later τ n nx) slf' bl' (AF.start G (bind G.params as af.val) (callI af.F G as af.I nx0)) := by
  have par : ∀ {v x}, x ∈ bind G.params as af.val v → ∃ a, (v, a) ∈ pairs G.params as ∧ Look A slf bl af a x ∧
      ArgOk af.F G U (pairs G.params as) v a := by
    intro v x i
    obtain ⟨a, m, i⟩ := bind_mem i
    exact ⟨a, m, lk a (mem_pairs m).2 x i, ao.arg v a m⟩
  constructor
  · intro v x i; obtain ⟨a, _, l, _⟩ := par i; exact l.lt
  · intro v l; exact live_block fo.blocks l
  · intro v x _ i
    obtain ⟨a, m, l, o⟩ := par i
    refine ⟨fun z => l.ty.zero (o.zero z), fun f => absurd f o.notFinP, fun z _ => ?_, fun p => ⟨o.notFinP, fun w => ?_⟩⟩
    · rcases o.nz z with y | ⟨s, _⟩
      · exact .inl (l.ty.zero y.1)
      · show _ ∨ A.inst x = callI af.F G as af.I nx0 (G.reg v)
        rw [callI_some s]
        exact l.ty.inst (sigma_some s).choose_spec.choose_spec.2.2.2 o.notFin
    · have w : G.writable (G.reg v) = true := w
      have p : (G.kind v).isPtr = true := p
      rcases o.kind with ⟨k, _⟩ | ⟨n, K, m', k, k', _, nf, _, c⟩
      · rw [k] at p; cases p
      · have ip : af.isPtr a := by simp [AF.isPtr, Func.isPtr, k', Kind.isPtr]
        have wm := writable_modes w
        refine (l.ty.ptr ip).2 ?_
        rcases o.nz wm.1 with y | ⟨_, y | y | y⟩
        · rcases c with c | c | c
          · exact absurd c wm.1
          · exact absurd y.1 c
          · exact absurd c wm.2.1
        · exact absurd y.1 wm.2.1
        · exact y.2
        · exact owned_writable y.2
  · intro v x _ i K n' e
    have e : G.kind v = .ptr K n' := e
    obtain ⟨a, m, l, o⟩ := par i
    rcases o.kind with ⟨k, _⟩ | ⟨n1, K1, m1, k, k', le, _⟩
    · rw [k] at e; cases e
    · rw [k] at e; cases e
      obtain ⟨sz, p⟩ := l.pt _ _ k'
      refine ⟨Nat.le_trans le sz, .inr ?_⟩
      rcases low with low | low
      · have := low v (mem_pairs m).1; rw [k] at this; cases this
      · have key : ∀ lo K, lo = af ∨ lo ∈ bl → Prot A lo K x → ∃ lo', lo' ∈ bl' ∧ ∃ K', Prot (A.later τ n nx) lo' K' x := by
          rintro lo K i ⟨o, q⟩
          obtain ⟨lo', i', ev, eo⟩ := low lo i
          exact ⟨lo', i', K, by rw [eo]; exact o, by rw [ev]; exact q⟩
        rcases p with ⟨_, p⟩ | ⟨lo, i, K', p⟩
        · exact key af _ (.inl rfl) p
        · exact key lo _ (.inr i) p
  · intro k o; cases o
  · intro k u e
    have e : G.kind k = .tok := e
    rcases shape_param ao.shape (fo.entry k u) with x | ⟨a, i⟩
    · rw [x] at e; cases e
    · rcases (ao.arg k a i).kind with ⟨x, _⟩ | ⟨_, _, _, x, _⟩ <;> rw [x] at e <;> cases e
  · intro g g' ne e
    have e : callI af.F G as af.I nx0 g = callI af.F G as af.I nx0 g' := e
    show G.mode g = .borrow ∧ G.mode g' = .borrow
    have old : ∀ r g, af.I r ≠ (nx0, g) := by
      intro r g e; have := f.st r; rw [e] at this; exact absurd nx1 (Nat.not_le.2 this)
    cases s : sigma af.F G (pairs G.params as) g with
    | none =>
      rw [callI_none s] at e
      cases s' : sigma af.F G (pairs G.params as) g' with
      | none => rw [callI_none s'] at e; exact absurd (congrArg Prod.snd e) ne
      | some r' => rw [callI_some s'] at e; exact absurd e.symm (old _ _)
    | some r =>
      rw [callI_some s] at e
      cases s' : sigma af.F G (pairs G.params as) g' with
      | none => rw [callI_none s'] at e; exact absurd e (old _ _)
      | some r' =>
        rw [callI_some s'] at e
        by_cases er : r = r'
        · subst er; exact (ao.regions s s').resolve_left ne
        · have b := f.inj r r' er e
          have key : ∀ {g r}, sigma af.F G (pairs G.params as) g = some r → af.F.mode r = .borrow → G.mode g = .borrow := by
            intro g r s b
            rcases (ao.region s).2.2 with x | x | x
            · exact x.1
            · exact absurd b (writable_modes x.2).2.1
            · exact absurd b (owned_modes x.2).2.1
          exact ⟨key s b.1, key s' b.2⟩
  · intro g
    show (callI af.F G as af.I nx0 g).1 < nx
    cases s : sigma af.F G (pairs G.params as) g with
    | none => rw [callI_none s]; exact nx2
    | some r => rw [callI_some s]; exact Nat.lt_trans (Nat.lt_of_lt_of_le (f.st r) nx1) nx2
  · intro v x _ _ i; obtain ⟨a, _, l, _⟩ := par i; exact l.m
  · intro k a o; cases o
  · intro v x _ _ i; obtain ⟨a, _, l, o⟩ := par i
    rw [es]; exact l.n (fun f => absurd f o.notFin)

/-! ## Call -/

/-- `af` waits for a call. -/
def AF.wait (af : AF) (U : VarSet) (L : Var → Prop) (I : Reg → Inst) (d : Option Var) : AF :=
  { af with U := mem U, L := L, I := I, dst := some d }

theorem call_ok (h : Inv P A) {t af bl U d f as G} {L : Var → Prop} (st : (A.tasks t).stack = af :: bl) (eU : af.U = mem U)
    (eG : P.funcs[f]? = some G) (fo : FuncOk P G) (ao : argsOk af.F G U as = true) (dk : callDstOk af.F G as d = true)
    (ul : ∀ v, v ∈ as.filterMap id → af.L v) (hL : ∀ v, L v → af.L v)
    (lu : ∀ v, L v → mem (remove U (opKill P af.F (.call d f as))) v) :
    ∃ nx I I', Inv P { A with
      next := nx
      tasks := upd A.tasks t { A.tasks t with
        stack := AF.start G (bind G.params as af.val) I :: af.wait (remove U (opKill P af.F (.call d f as))) L I' d :: bl } } := by
  have k := h.tk t; rw [st] at k
  have ao := argsOk_iff ao
  have lt : t < A.tn := by
    apply Classical.byContradiction; intro c
    have := h.emp t (Nat.le_of_not_lt c); rw [this] at st; cases st
  have ek : ∀ v, opKill P af.F (.call d f as) v = callKill af.F G as v := by intro v; simp only [opKill, eG]
  have hU : ∀ v, mem (remove U (opKill P af.F (.call d f as))) v → af.U v ∧ callKill af.F G as v = false := by
    intro v m; have := mem_remove.1 m; rw [eU, ← ek]; exact this
  -- the moved regions
  obtain ⟨h1, fr1⟩ := h.kill st (moved af.F G as) (fun r m => ao.moved_owned m) _ L
    (fun v m => ⟨(hU v m).1, (callKill_false (hU v m).2).1⟩) hL lu (some d)
  let af1 : AF := af.wait (remove U (opKill P af.F (.call d f as))) L (fun r => if moved af.F G as r then (A.next, r) else af.I r) d
  obtain ⟨h3, fr3⟩ := h1.bump
  change Inv P { A with next := A.next + 1 + 1, tasks := upd A.tasks t { A.tasks t with stack := af1 :: bl } } at h3
  have k3 := h3.tk t
  simp only [upd_same] at k3
  -- instances of the new frame
  have I1 : ∀ r, moved af.F G as r = false → af1.I r = af.I r := by intro r m; simp [af1, AF.wait, m]
  have inst : ∀ g, (∃ r, sigma af.F G (pairs G.params as) g = some r ∧ moved af.F G as r = false ∧
        callI af.F G as af.I (A.next + 1) g = af1.I r) ∨
      Free { A with next := A.next + 1 + 1, tasks := upd A.tasks t { A.tasks t with stack := af1 :: bl } } (callI af.F G as af.I (A.next + 1) g) := by
    intro g
    cases s : sigma af.F G (pairs G.params as) g with
    | none => rw [callI_none s]; exact .inr (fr3 g)
    | some r =>
      rw [callI_some s]
      by_cases m : moved af.F G as r = true
      · refine .inr ((fr1 r m).tasks (n := A.tn) (Nat.le_succ _) (fun t' x i => ?_))
        by_cases e : t' = t
        · subst e; rw [upd_same] at i
          rcases List.mem_cons.1 i with rfl | i
          · exact ⟨t', _, by simp only [upd_same]; exact .head _, rfl⟩
          · exact ⟨t', x, by simp only [upd_same]; exact .tail _ i, rfl⟩
        · rw [upd_ne e] at i; exact ⟨t', x, by simp only [upd_ne e]; exact i, rfl⟩
      · have m : moved af.F G as r = false := by simpa using m
        exact .inl ⟨r, rfl, m, (I1 r m).symm⟩
  have nf := start_ok (τ := upd A.tasks t { A.tasks t with stack := af1 :: bl }) (n := A.tn) (nx := A.next + 1 + 1) (nx0 := A.next + 1)
    (slf' := (A.tasks t).self) (bl' := af1 :: bl) fo k.1 ao
    (fun a m x i => h.look st (ul a (List.mem_filterMap.2 ⟨_, m, rfl⟩)) i) (Nat.le_succ _) (Nat.lt_succ_self _) rfl
    (.inr (fun lo i => by
      rcases i with rfl | i
      · exact ⟨af1, .head _, rfl, rfl⟩
      · exact ⟨lo, .tail _ i, rfl, rfl⟩))
  have h4 := h3.push (t := t) lt (AF.start G (bind G.params as af.val) (callI af.F G as af.I (A.next + 1))) ?_ (fun g => ?_)
  · simp only [upd_upd, upd_same] at h4; exact ⟨_, _, _, h4⟩
  · simp only [upd_same]
    refine ⟨nf, ?_, ?_, k3⟩
    · -- what the caller lends
      intro lo i g r e
      have e : callI af.F G as af.I (A.next + 1) g = lo.I r := e
      show G.mode g = .borrow ∨ (G.mode g = .mut ∧ _)
      rcases inst g with ⟨r0, s, nm, e'⟩ | f'
      · rw [e'] at e
        obtain ⟨_, r0n, x⟩ := ao.region s
        rcases x with x | x | x
        · exact .inl x.1
        · refine .inr ⟨x.1, fun p u ip er => ?_⟩
          have wm := writable_modes x.2
          rcases List.mem_cons.1 i with rfl | i
          · have r0r : r0 = r := by
              apply Classical.byContradiction; intro n
              exact wm.2.1 (k3.1.inj r0 r n e).1
            subst r0r
            obtain ⟨p', a, m, eg, er', _⟩ := sigma_some s
            have er : af.F.reg p = r0 := er
            exact (callKill_false (hU p u).2).2 p' a m (by rw [eg]; exact (ao.region s).1) (er'.trans er.symm) (by rw [er]; exact r0n) ip (by rw [eg]; exact x.1)
          · rcases k3.2.1 lo i r0 r e with b | b
            · exact wm.2.1 b
            · exact b.2 p u ip er
        · have := (ao.moved_sigma s).2 x.1; rw [nm] at this; cases this
      · exact absurd e.symm (f'.fr t lo r (by simp only [upd_same]; exact i))
    · -- the result
      refine ⟨d, rfl, fun v ev => ?_⟩
      subst ev
      unfold callDstOk at dk
      simp only [Bool.and_eq_true] at dk
      refine ⟨dk.1, ?_⟩
      show (af.F.reg v = 0 ∧ G.ret ≠ .none) ∨ RetLink _ _ (af1.I (af.F.reg v))
      have dk := dk.2
      unfold RetLink
      show _ ∨ (match G.ret with
        | .none => False
        | .new | .shared => True
        | .reg R => G.owned R = true ∨ callI af.F G as af.I (A.next + 1) R = _ ∨
            ∀ lo, lo ∈ af1 :: bl → ∀ r, callI af.F G as af.I (A.next + 1) R ≠ lo.I r)
      cases er : G.ret with
      | none => rw [er] at dk; cases dk
      | new => exact .inr trivial
      | shared => exact .inr trivial
      | reg R =>
        rw [er] at dk
        simp only [Bool.or_eq_true, beq_iff_eq] at dk
        rcases dk with z | dk
        · exact .inl ⟨z, Ret.noConfusion⟩
        · refine .inr ?_
          rcases inst R with ⟨r0, s, nm, e'⟩ | f'
          · rw [s] at dk; simp only [beq_iff_eq] at dk
            refine .inr (.inl ?_); rw [e', dk]
          · refine .inr (.inr fun lo i r e => ?_)
            exact f'.fr t lo r (by simp only [upd_same]; exact i) e.symm
  · rcases inst g with ⟨r, s, nm, e⟩ | f'
    · exact .inr ⟨af1, r, by simp only [upd_same]; exact .head _, e⟩
    · exact .inl f'

/-! ## Spawn -/

theorem spawn_ok (h0 : Inv P A) {t af bl U d f as G} {L : Var → Prop} (st : (A.tasks t).stack = af :: bl) (eU : af.U = mem U)
    (eG : P.funcs[f]? = some G) (fo : FuncOk P G) (ok : opOk P af.F U (.spawn d f as) = true)
    (ns : (A.tasks t).self = none)
    (ul : ∀ v, v ∈ as.filterMap id → af.L v) (hL : ∀ v, L v → d ≠ v → af.L v)
    (lu : ∀ v, L v → mem (after P af.F U (.spawn d f as)) v) :
    ∃ A' I af', Inv P A' ∧ A'.heap = upd A.heap A.hn {} ∧ A'.hn = A.hn + 1 ∧ A'.glob = A.glob ∧ A'.tn = A.tn + 1 ∧
      A'.tasks = upd (upd A.tasks t { A.tasks t with stack := af' :: bl }) A.tn
        { stack := [AF.start G (bind G.params as af.val) I], handle := some A.hn } ∧
      af'.F = af.F ∧ af'.val = upd af.val d [A.hn] ∧ af'.opn = af.opn ∧ af'.U = mem (after P af.F U (.spawn d f as)) ∧ af'.L = L ∧
      af'.dst = af.dst := by
  obtain ⟨N', h, nb⟩ := h0.refine
  have k := h.tk t; simp only at k; rw [st] at k
  simp only [opOk, eG, Bool.and_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨ao, od⟩, rd⟩, pm⟩ := ok
  have ao := argsOk_iff ao
  obtain ⟨kd, nfd⟩ := dstObj_iff.1 od
  have lt : t < A.tn := by
    apply Classical.byContradiction; intro c
    have := h0.emp t (Nat.le_of_not_lt c); rw [this] at st; cases st
  have pm : ∀ p, some p ∈ G.params → G.kind p = .obj ∧ (G.reg p = 0 ∨ G.mode (G.reg p) = .move) := by
    intro p m; have := List.all_eq_true.1 pm _ m
    simpa using this
  have ek : ∀ v, opKill P af.F (.spawn d f as) v = callKill af.F G as v := by intro v; simp only [opKill, eG]
  have hU : ∀ v, mem (remove U (opKill P af.F (.spawn d f as))) v → af.U v ∧ callKill af.F G as v = false := by
    intro v m; have := mem_remove.1 m; rw [eU, ← ek]; exact this
  -- the moved regions
  obtain ⟨h1, fr1⟩ := h.kill (t := t) (af := af) (bl := bl) st (moved af.F G as) (fun r m => ao.moved_owned m)
    (mem (remove U (opKill P af.F (.spawn d f as)))) (fun v => L v ∧ d ≠ v)
    (fun v m => ⟨(hU v m).1, (callKill_false (hU v m).2).1⟩) (fun v l => hL v l.1 l.2)
    (fun v l => by
      rcases mem_after.1 (lu v l.1) with x | x
      · exact mem_remove.2 x
      · exact absurd (Option.some.inj x) l.2) af.dst
  let af1 : AF := { af with U := mem (remove U (opKill P af.F (.spawn d f as))), L := fun v => L v ∧ d ≠ v, I := fun r => if moved af.F G as r then (A.next, r) else af.I r }
  obtain ⟨h2, fr2⟩ := h1.bump
  -- a new task
  have h3 := h2.newTask {} rfl (fun a e => by cases e) rfl (fun f m => by cases m)
  change Inv P { A with next := A.next + 1 + 1, tn := A.tn + 1, N := N', tasks := upd (upd A.tasks t { A.tasks t with stack := af1 :: bl }) A.tn {} } at h3
  have fI : ∀ t' x, x ∈ (upd (upd A.tasks t { A.tasks t with stack := af1 :: bl }) A.tn {} t').stack →
      x ∈ (upd A.tasks t { A.tasks t with stack := af1 :: bl } t').stack := by
    intro t' x m; by_cases e : t' = A.tn
    · subst e; rw [upd_same] at m; cases m
    · rw [upd_ne e] at m; exact m
  have fr : ∀ g, Free { A with next := A.next + 1 + 1, tn := A.tn + 1, N := N', tasks := upd (upd A.tasks t { A.tasks t with stack := af1 :: bl }) A.tn {} }
      (callI af.F G as af.I (A.next + 1) g) := by
    intro g
    cases s : sigma af.F G (pairs G.params as) g with
    | none => rw [callI_none s]; exact (fr2 g).tasks (n := A.tn + 1) (Nat.le_refl _) (fun t' x m => ⟨t', x, fI t' x m, rfl⟩)
    | some r =>
      rw [callI_some s]
      have m : moved af.F G as r = true := by
        refine (ao.moved_sigma s).2 ?_
        obtain ⟨p, a, i, rfl, _, _⟩ := sigma_some s
        exact (pm p (mem_pairs i).1).2.resolve_left (ao.region s).1
      exact (fr1 r m).tasks (n := A.tn + 1) (Nat.le_succ _) (fun t' x m => ⟨t', x, fI t' x m, rfl⟩)
  have nf := start_ok (τ := upd (upd A.tasks t { A.tasks t with stack := af1 :: bl }) A.tn {}) (n := A.tn + 1) (nx := A.next + 1 + 1) (nx0 := A.next + 1)
    (slf' := none) (bl' := []) fo k.1 ao (fun a m x i => h.look st (ul a (List.mem_filterMap.2 ⟨_, m, rfl⟩)) i)
    (Nat.le_succ _) (Nat.lt_succ_self _) (by simp only [ns]) (.inl (fun p m => (pm p m).1))
  have h4 := h3.push (t := A.tn) (Nat.lt_succ_self _) (AF.start G (bind G.params as af.val) (callI af.F G as af.I (A.next + 1)))
    (by simp only [upd_same]; exact ⟨nf, List.forall_mem_nil _, trivial, trivial⟩) (fun g => .inl (fr g))
  simp only [upd_upd, upd_same] at h4
  -- the handle
  have h5 := h4.alloc {} (af1.I (af.F.reg d)) false (fun k a n => (nb k a n).1) (by
      have := (h1.tk t); simp only [upd_same] at this; exact Nat.lt_succ_of_lt (this.1.st (af.F.reg d))) rfl rfl rfl rfl rfl
    (fun l b m => absurd m (List.not_mem_nil _))
  have tne : t ≠ A.tn := Nat.ne_of_lt lt
  have h6 := h5.setHandle A.tn A.hn (Nat.lt_succ_self _) (by simp only [upd_same]) ⟨(by
      rintro (x | ⟨_, x | x⟩)
      · exact absurd (nb _ _ x).1 (Nat.lt_irrefl _)
      · cases x
      · cases x.2), (by unfold AS.sh; simp only [upd_same]; exact Bool.false_ne_true), Nat.lt_succ_self _⟩
  simp only [upd_upd, upd_same] at h6
  have h7 := h6.assign (t := t) (af := af1) (bl := bl) (by simp only [upd_ne tne, upd_same]) (some d) [A.hn]
    (mem (after P af.F U (.spawn d f as))) L (fun d' e => by cases e; show af.F.kind d ≠ _; rw [kd]; exact Kind.noConfusion)
    (fun v m n => mem_remove.2 ((mem_after.1 m).resolve_right n)) (fun v l n => ⟨l, fun e => n (by rw [e])⟩) lu (fun d' e a i => by
      cases e; cases List.mem_singleton.1 i
      refine ⟨Nat.lt_succ_self _, ⟨fun z => absurd z rd, fun f => absurd f nfd, fun _ _ => .inr (by simp only [upd_same]), fun p => ?_⟩, fun K n e => ?_, .inr rfl, fun _ => .inr ⟨rfl, .inl ?_⟩⟩
      · have p : (af.F.kind d).isPtr = true := p
        rw [kd] at p; cases p
      · have e : af.F.kind d = _ := e
        rw [kd] at e; cases e
      · simp only [upd_ne tne, upd_same, ns]; rfl)
  refine ⟨_, callI af.F G as af.I (A.next + 1), af1.assign (some d) [A.hn] (mem (after P af.F U (.spawn d f as))) L, h7, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  funext t'
  by_cases e : t' = A.tn
  · subst e; simp only [upd_same, upd_ne (Ne.symm tne)]
  · by_cases e' : t' = t
    · subst e'; simp only [upd_same, upd_ne tne]
    · simp only [upd_ne e, upd_ne e']

/-! ## Return -/

/-- The returned values, seen from the frame that returns. -/
theorem ret_vals (h : Inv P A) {t af bl U v} {rs : List Addr} (st : (A.tasks t).stack = af :: bl)
    (ok : termOk af.F U (.ret v) = true) (ul : ∀ w, v = some w → af.L w) (sub : ∀ a, a ∈ rs → a ∈ optVal af.val v) :
    (∀ a, a ∈ rs → a < A.hn ∧ A.M a ∧ A.N (A.tasks t).self.isSome a) ∧ ((∀ a, a ∈ rs → A.sh a) ∨
      ∃ r, ((af.F.ret = .new ∧ af.F.owned r = true) ∨ af.F.ret = .reg r) ∧ ∀ a, a ∈ rs → A.sh a ∨ A.inst a = af.I r) := by
  cases v with
  | none => exact ⟨fun a i => absurd (sub a i) (List.not_mem_nil _), .inl fun a i => absurd (sub a i) (List.not_mem_nil _)⟩
  | some w =>
    simp only [termOk, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨_, nf⟩, c⟩ := ok
    have nf : ¬ af.fin w := by unfold AF.fin; rw [nf]; exact Bool.false_ne_true
    have x := fun a i => h.look st (ul w rfl) (sub a i)
    refine ⟨fun a i => ⟨(x a i).lt, (x a i).m, (x a i).n (fun f => absurd f nf)⟩, ?_⟩
    by_cases z : af.F.reg w = 0
    · exact .inl fun a i => (x a i).ty.zero z
    · refine .inr ⟨af.F.reg w, ?_, fun a i => (x a i).ty.inst z nf⟩
      cases er : af.F.ret with
      | none => rw [er] at c; cases c
      | new => rw [er] at c; simp only [Bool.or_eq_true, beq_iff_eq] at c; exact .inl ⟨rfl, c.resolve_left z⟩
      | shared => rw [er] at c; simp only [beq_iff_eq] at c; exact absurd c z
      | reg R => rw [er] at c; simp only [Bool.or_eq_true, beq_iff_eq] at c; rw [c.resolve_left z]; exact .inr rfl

/-- After the running frame has returned, an instance of it that no frame below has is free. -/
theorem Inv.pop_free (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) {r} (n : ∀ lo, lo ∈ bl → ∀ r', af.I r ≠ lo.I r') :
    Free { A with tasks := upd A.tasks t { A.tasks t with stack := bl } } (af.I r) := by
  have m : af ∈ (A.tasks t).stack := by rw [st]; exact .head _
  have k := h.tk t; rw [st] at k
  refine ⟨⟨fun t' x r' i => ?_, fun c i f e => h.x2 t af r c i m f e.symm⟩, fun a ra => (h.rl a ra).2.1 t af r m, k.1.st r⟩
  by_cases e : t' = t
  · subst e; simp only [upd_same] at i; exact (n x i r').symm
  · simp only [upd_ne e] at i; exact h.x1 _ _ _ _ _ _ e i m

theorem ret_ok (h : Inv P A) {t af lo bl U v d rs} {U' : Var → Prop} {L : Var → Prop} (st : (A.tasks t).stack = af :: lo :: bl)
    (ok : termOk af.F U (.ret v) = true) (ul : ∀ w, v = some w → af.L w) (sub : ∀ a, a ∈ rs → a ∈ optVal af.val v)
    (ed : lo.dst = some d) (fil : ∀ d', d = some d' → Fil lo.F d' A.heap rs)
    (hU : ∀ v, U' v → d ≠ some v → lo.U v) (hL : ∀ v, L v → d ≠ some v → lo.L v) (lu : ∀ v, L v → U' v) :
    ∃ inst, Inv P { A with inst := inst, tasks := upd A.tasks t { A.tasks t with stack := { lo.assign d rs U' L with dst := none } :: bl } } := by
  obtain ⟨rv, own0⟩ := ret_vals h st ok ul sub
  have k := h.tk t; rw [st] at k
  have hp := h.pop st
  have stp : ({ A with tasks := upd A.tasks t { A.tasks t with stack := lo :: bl } } : AS).tasks t = { A.tasks t with stack := lo :: bl } := upd_same
  -- `J` is where the result goes
  have main : ∀ (inst : Addr → Inst), Inv P { A with inst := inst, tasks := upd A.tasks t { A.tasks t with stack := lo :: bl } } →
      (∀ d', d = some d' → lo.F.kind d' = .obj ∧ ¬ lo.F.inFin d' = true ∧ (lo.F.reg d' = 0 ∨ ∀ a, a ∈ rs → A.sh a ∨ inst a = lo.I (lo.F.reg d'))) →
      ∃ inst, Inv P { A with inst := inst, tasks := upd A.tasks t { A.tasks t with stack := { lo.assign d rs U' L with dst := none } :: bl } } := by
    intro inst hi c
    have h1 := hi.assign (t := t) (af := lo) (bl := bl) (by simp only [upd_same]) d rs U' L
      (fun d' e => by rw [(c d' e).1]; exact Kind.noConfusion) hU hL lu (fun d' e a i => by
        obtain ⟨kd, nf, c⟩ := c d' e
        have x := rv a i
        refine ⟨x.1, ⟨fun z => fil d' e z a i, fun f => absurd f nf, fun z _ => (c.resolve_left z) a i, fun p => ?_⟩, fun K n e => ?_, x.2.1, fun _ => ?_⟩
        · unfold AF.isPtr Func.isPtr at p; rw [kd] at p; cases p
        · rw [kd] at e; cases e
        · simp only [upd_same]; exact x.2.2)
    simp only [upd_upd, upd_same] at h1
    have k1 := h1.tk t
    simp only [upd_same] at k1
    have h2 := h1.setTop (t := t) (af := lo.assign d rs U' L) (bl := bl) (by simp only [upd_same])
      { lo.assign d rs U' L with dst := none } rfl rfl (by
        simp only [upd_same]
        exact { k1.1 with ty := fun v a u i => (k1.1.ty v a u i).congr rfl rfl Iff.rfl id })
    simp only [upd_upd, upd_same] at h2
    exact ⟨inst, h2⟩
  obtain ⟨d0, e0, lk⟩ := k.2.2.1
  rw [ed] at e0; cases e0
  -- does the result change its owner?
  by_cases c : ∀ d', d = some d' → lo.F.reg d' = 0 ∨ ∀ a, a ∈ rs → A.sh a ∨ A.inst a = lo.I (lo.F.reg d')
  · refine main A.inst hp (fun d' e => ?_)
    have := dstObj_iff.1 (lk d' e).1
    exact ⟨this.1, this.2, c d' e⟩
  · simp only [Classical.not_forall, not_or] at c
    obtain ⟨d', e, z, a, i, s, ni⟩ := c
    obtain ⟨r, cr, all⟩ := own0.resolve_left (fun x => s (x a i))
    have ea := (all a i).resolve_left s
    have own : af.F.owned r = true ∨ ∀ lo', lo' ∈ lo :: bl → ∀ r', af.I r ≠ lo'.I r' := by
      rcases cr with ⟨_, o⟩ | er
      · exact .inl o
      · have x := (lk d' e).2.resolve_left (fun y => z y.1)
        unfold RetLink at x; rw [er] at x
        rcases x with x | x | x
        · exact .inl x
        · exact absurd (ea.trans x) ni
        · exact .inr x
    have own : ∀ lo', lo' ∈ lo :: bl → ∀ r', af.I r ≠ lo'.I r' := by
      rcases own with o | o
      · intro lo' m r' e
        have om := owned_modes o
        rcases k.2.1 lo' m r r' e with x | x
        · exact om.2.1 x
        · exact om.2.2.1 x.1
      · exact o
    have kl := k.2.2.2.1
    have hm := hp.merge (h.pop_free st own) (J' := lo.I (lo.F.reg d')) (kl.st _)
    refine main _ hm (fun d'' e' => ?_)
    rw [e] at e'; cases e'
    have := dstObj_iff.1 (lk d' e).1
    refine ⟨this.1, this.2, .inr (fun b i' => ?_)⟩
    exact (all b i').imp id (fun eb => by rw [if_pos eb])

/-- The last frame of an ordinary task returns, and its values become the result of the handle. -/
theorem finish_ok (h : Inv P A) {t af U v hd} {rs : List Addr} (st : (A.tasks t).stack = [af])
    (ok : termOk af.F U (.ret v) = true) (ul : ∀ w, v = some w → af.L w) (sub : ∀ a, a ∈ rs → a ∈ optVal af.val v)
    (eh : (A.tasks t).handle = some hd) :
    ∃ inst, Inv P { A with
      inst := inst
      heap := upd A.heap hd { A.heap hd with res := rs, done := true }
      tasks := upd A.tasks t { A.tasks t with stack := [] } } := by
  obtain ⟨rv, own⟩ := ret_vals h st ok ul sub
  have hp := h.pop st
  have n5 := h.n5 t hd eh
  have main : ∀ (inst : Addr → Inst), Inv P { A with inst := inst, tasks := upd A.tasks t { A.tasks t with stack := [] } } →
      (∀ a, a ∈ rs → A.sh a ∨ inst a = inst hd) →
      ∃ inst, Inv P { A with
        inst := inst
        heap := upd A.heap hd { A.heap hd with res := rs, done := true }
        tasks := upd A.tasks t { A.tasks t with stack := [] } } := by
    intro inst hi c
    refine ⟨inst, hi.edges hd { A.heap hd with res := rs, done := true } n5.2.2 rfl rfl rfl rfl rfl rfl (fun b e => ?_) (.inl rfl)⟩
    rcases e with e | e
    · exact .inl (.inl e)
    · have x := rv b e
      refine .inr ⟨x.1, fun _ => x.2.1, fun k n => ?_, fun s => absurd s n5.2.1, fun _ => c b e⟩
      cases k with
      | true => exact absurd n n5.1
      | false => have := x.2.2; rw [h.hs t hd eh] at this; exact this
  rcases own with s | ⟨r, _, all⟩
  · exact main A.inst hp (fun a i => .inl (s a i))
  · have hm := hp.merge (h.pop_free st (r := r) (List.forall_mem_nil _)) (J' := A.inst hd) (h.s1 hd)
    refine main _ hm (fun a i => (all a i).imp id (fun e => ?_))
    rw [if_pos e]
    split
    · rfl
    · rfl

/-! ## Exceptions -/

theorem handlerVars_ok {F : Func} {H : Nat} (h : handlerVars F (some H) = true) {v} (m : mem (F.block H).inn v) :
    F.kind v ≠ .tok ∧ ∀ K n, F.kind v = .ptr K n → K = 0 := by
  unfold handlerVars at h
  have x := (mem_remove.1 (mem_sub h m)).2
  constructor
  · intro e; rw [e] at x; cases x
  · intro K n e; rw [e] at x; simpa using x

/-- The frame continues in handler `H`. -/
def AF.catch (af : AF) (H : Nat) : AF :=
  { af with U := mem (af.F.block H).inn, L := LiveB af.F H, opn := fun _ => false, dst := none }

theorem catch_ok {slf bl af H} (bo : BlocksOk P af.F) (f : FrameOk A slf bl af) (hv : handlerVars af.F (some H) = true)
    (hU : ∀ v, mem (af.F.block H).inn v → af.U v) (hL : ∀ v, LiveB af.F H v → af.L v) : FrameOk A slf bl (af.catch H) where
  al := f.al
  lu v l := live_block bo l
  ty v a u i := (f.ty v a (hU v u) i).congr rfl rfl Iff.rfl id
  pt v a u i K n e := by
    have x := f.pt v a (hU v u) i K n e
    exact ⟨x.1, .inr (x.2.resolve_left (fun y => y.1 ((handlerVars_ok hv u).2 K n e)))⟩
  tok k o := by cases o
  ot k u e := absurd e (handlerVars_ok hv u).1
  inj := f.inj
  st := f.st
  lm v a l := f.lm v a (hL v l)
  om k a o := by cases o
  ln v a l := f.ln v a (hL v l)

end Borrowck

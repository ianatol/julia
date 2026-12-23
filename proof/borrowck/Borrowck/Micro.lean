import Borrowck.Ghost
/-! # Small changes that preserve the invariant: tasks and instances -/
namespace Borrowck

variable {P : Program} {A A' : AS} {slf : Option Addr}

theorem upd_same {α} {f : Nat → α} {i x} : upd f i x i = x := by simp [upd]
theorem upd_ne {α} {f : Nat → α} {i x j} (h : j ≠ i) : upd f i x j = f j := by simp [upd, h]

theorem owned_modes {F : Func} {r} (h : F.owned r = true) : r ≠ 0 ∧ F.mode r ≠ .borrow ∧ F.mode r ≠ .mut ∧ F.mode r ≠ .fin := by
  unfold Func.owned at h
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨a, h | h⟩ <;> simp [h, a]

theorem writable_modes {F : Func} {r} (h : F.writable r = true) : r ≠ 0 ∧ F.mode r ≠ .borrow ∧ F.mode r ≠ .fin := by
  unfold Func.writable at h
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨a, (h | h) | h⟩ <;> simp [h, a]

theorem owned_writable {F : Func} {r} (h : F.owned r = true) : F.writable r = true := by
  unfold Func.owned at h; unfold Func.writable
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, .inl h.2⟩

theorem notFin_of_owned {F : Func} {v} (h : F.owned (F.reg v) = true) : ¬ F.inFin v = true := by
  have := owned_modes h; unfold Func.inFin; simp [this]

theorem notFin_of_writable {F : Func} {v} (h : F.writable (F.reg v) = true) : ¬ F.inFin v = true := by
  have := writable_modes h; unfold Func.inFin; simp [this]

theorem notFin_of_zero {F : Func} {v} (h : F.reg v = 0) : ¬ F.inFin v = true := by
  unfold Func.inFin; simp [h]

theorem StackOk.frame : ∀ {stk : List AF}, StackOk A slf stk → ∀ af, af ∈ stk →
    ∃ bl, FrameOk A slf bl af ∧ (∀ x, x ∈ bl → x ∈ stk)
  | af :: bl, h, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨bl, h.1, fun y m => .tail _ m⟩
    · obtain ⟨b, a, c⟩ := StackOk.frame h.2.2.2 x m
      exact ⟨b, a, fun y m => .tail _ (c y m)⟩

/-- The changes from `A` to `A'` that the frames `stk` do not notice. -/
structure Mono (A A' : AS) (slf : Option Addr) (stk : List AF) : Prop where
  hn : A.hn ≤ A'.hn
  nx : A.next ≤ A'.next
  sh : ∀ a, a < A.hn → (A'.sh a ↔ A.sh a)
  sz : ∀ a, a < A.hn → (A'.heap a).size = (A.heap a).size
  ins : ∀ af r a, af ∈ stk → a < A.hn → ¬ A.sh a → A.inst a = af.I r → A'.inst a = af.I r
  fl : ∀ af v k a, af ∈ stk → af.U v → af.isPtr v → ¬ A.sh k → ¬ A.sh a → A.inst k = af.I (af.F.reg v) →
    Field A.heap k a → Field A'.heap k a
  m : ∀ a, A.M a → A'.M a
  n : ∀ a, A.N slf.isSome a → A'.N slf.isSome a
  e3 : ∀ a b, ¬ A.sh a → Edge1 A.heap a b → A.sh b ∨ A.inst b = A.inst a

theorem FrameOk.mono {bl af stk} (m : Mono A A' slf stk) (mem : af ∈ stk)
    (al : ∀ lo, lo ∈ bl → ∀ v a, a ∈ lo.val v → a < A.hn) (h : FrameOk A slf bl af) : FrameOk A' slf bl af where
  al v a i := Nat.lt_of_lt_of_le (h.al v a i) m.hn
  lu := h.lu
  ty v a u i := by
    have t := h.ty v a u i
    have lt := h.al v a i
    refine ⟨fun e => (m.sh a lt).2 (t.zero e), fun e => (t.self e).imp (m.sh a lt).2 id, fun e e' => ?_,
      fun e => ⟨(t.ptr e).1, fun w s => (t.ptr e).2 w ((m.sh a lt).1 s)⟩⟩
    by_cases s : A.sh a
    · exact .inl ((m.sh a lt).2 s)
    · exact .inr (m.ins af _ a mem lt s ((t.inst e e').resolve_left s))
  pt v a u i K n e := by
    have lt := h.al v a i
    obtain ⟨sz, p⟩ := h.pt v a u i K n e
    have ip : af.isPtr v := by simp [AF.isPtr, Func.isPtr, e, Kind.isPtr]
    have key : ∀ lo, (∀ v a, a ∈ lo.val v → a < A.hn) → ∀ K, Prot A lo K a → Prot A' lo K a := by
      rintro lo al K ⟨o, k, km, c⟩
      refine ⟨o, k, km, c.imp id ?_⟩
      rintro ⟨sk, sa, f⟩
      refine ⟨fun s => sk ((m.sh k (al _ _ km)).1 s), fun s => sa ((m.sh a lt).1 s), ?_⟩
      have t := h.ty v a u i
      have r0 : af.F.reg v ≠ 0 := fun e => sa (t.zero e)
      have i1 := (t.inst r0 (t.ptr ip).1).resolve_left sa
      have i2 := (m.e3 k a sk (.inl f)).resolve_left sa
      exact m.fl af v k a mem u ip sk sa (i2.symm.trans i1) f
    refine ⟨by rw [m.sz a lt]; exact sz, ?_⟩
    rcases p with ⟨k0, p⟩ | ⟨lo, l, K', p⟩
    · exact .inl ⟨k0, key af h.al K p⟩
    · exact .inr ⟨lo, l, K', key lo (al lo l) K' p⟩
  tok := h.tok
  ot := h.ot
  inj := h.inj
  st r := Nat.lt_of_lt_of_le (h.st r) m.nx
  lm v a l p i := m.m a (h.lm v a l p i)
  om k a o i := m.m a (h.om k a o i)
  ln v a l p i := m.n a (h.ln v a l (fun f => (m.sh a (h.al v a i)).1 (p f)) i)

theorem StackOk.al {stk} (h : StackOk A slf stk) : ∀ lo, lo ∈ stk → ∀ v a, a ∈ lo.val v → a < A.hn := by
  intro lo m; obtain ⟨_, a, _⟩ := h.frame lo m; exact a.al

theorem StackOk.mono' {all} (m : Mono A A' slf all) : ∀ {stk : List AF}, (∀ x, x ∈ stk → x ∈ all) → StackOk A slf stk →
    StackOk A' slf stk
  | [], _, _ => trivial
  | af :: _, s, h =>
    ⟨h.1.mono m (s af (.head _)) (StackOk.al h.2.2.2), h.2.1, h.2.2.1,
      StackOk.mono' m (fun x i => s x (.tail _ i)) h.2.2.2⟩

theorem StackOk.mono {stk} (h : StackOk A slf stk) (m : Mono A A' slf stk) : StackOk A' slf stk :=
  StackOk.mono' m (fun _ i => i) h

/-- If only `tasks`, `tn`, `next` change, then no frame notices. -/
theorem Mono.tasks (h : Inv P A) {τ n nx stk} (l : A.next ≤ nx) :
    Mono A { A with tasks := τ, tn := n, next := nx } slf stk where
  hn := Nat.le_refl _
  nx := l
  sh _ _ := Iff.rfl
  sz _ _ := rfl
  ins _ _ _ _ _ _ e := e
  fl _ _ _ _ _ _ _ _ _ _ f := f
  m _ x := x
  n _ x := x
  e3 := h.e3

/-- Change frames, but not their instances; drop frames. -/
theorem Inv.setTasks (h : Inv P A) (τ : Nat → AT)
    (tk : ∀ t, StackOk A (τ t).self (τ t).stack)
    (fr : ∀ t af, af ∈ (τ t).stack → ∃ af0, af0 ∈ (A.tasks t).stack ∧ af0.I = af.I)
    (sf : ∀ t, (τ t).self = (A.tasks t).self) (hd : ∀ t, (τ t).handle = (A.tasks t).handle)
    (mo : ∀ t f, f ∈ (τ t).more → f ∈ (A.tasks t).more) : Inv P { A with tasks := τ } where
  tk t := (tk t).mono (Mono.tasks h (n := A.tn) (Nat.le_refl _))
  emp t le := by
    have e := h.emp t le
    have a := sf t; have b := hd t
    cases x : τ t with | mk s se m ha =>
    rw [x, e] at a b
    have c : s = [] := by
      apply List.eq_nil_iff_forall_not_mem.2; intro af m'
      obtain ⟨y, z, _⟩ := fr t af (by rw [x]; exact m'); rw [e] at z; cases z
    have d : m = [] := by
      apply List.eq_nil_iff_forall_not_mem.2; intro f m'
      have z := mo t f (by rw [x]; exact m'); rw [e] at z; cases z
    simp only at a b
    subst a b c d; exact x
  x1 t t' af af' r r' n m m' := by
    obtain ⟨a, b, c⟩ := fr t af m; obtain ⟨a', b', c'⟩ := fr t' af' m'
    rw [← c, ← c']; exact h.x1 t t' a a' r r' n b b'
  x2 t af r c i m f := by
    obtain ⟨a, b, e⟩ := fr t af m; rw [← e]; exact h.x2 t a r c i b f
  x3 := h.x3
  e1 := h.e1
  e2 := h.e2
  e3 := h.e3
  e4 := h.e4
  s1 := h.s1
  s2 := h.s2
  un := h.un
  rl a r := by
    obtain ⟨x, y, z⟩ := h.rl a r
    refine ⟨x, fun t af r m => ?_, z⟩
    obtain ⟨a', b, e⟩ := fr t af m; rw [← e]; exact y t a' r b
  fn := h.fn
  fm t f m := h.fm t f (mo t f m)
  gl := h.gl
  m1 := h.m1
  m2 := h.m2
  m3 t a s n := by
    refine h.m3 t a ((sf t).symm.trans s) (fun e => n ?_)
    apply List.eq_nil_iff_forall_not_mem.2; intro f m'
    have z := mo t f m'; rw [e] at z; cases z
  m4 := h.m4
  n1 := h.n1
  n2 := h.n2
  n3 := h.n3
  n4 t a k s := h.n4 t a k ((sf t).symm.trans s)
  n5 t a s := h.n5 t a ((hd t).symm.trans s)
  hs t a s := (sf t).trans (h.hs t a ((hd t).symm.trans s))
  sf t a s := h.sf t a ((sf t).symm.trans s)
  su t t' a s s' := h.su t t' a ((sf t).symm.trans s) ((sf t').symm.trans s')

/-- Replace the frames of one task. -/
theorem Inv.setStack (h : Inv P A) (t : Nat) (stk : List AF) (ok : StackOk A (A.tasks t).self stk)
    (fr : ∀ af, af ∈ stk → ∃ af0, af0 ∈ (A.tasks t).stack ∧ af0.I = af.I) :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with stack := stk } } := by
  apply h.setTasks
  · intro t'; by_cases e : t' = t
    · subst e; rw [upd_same]; exact ok
    · rw [upd_ne e]; exact h.tk t'
  · intro t' af m; by_cases e : t' = t
    · subst e; rw [upd_same] at m; exact fr af m
    · rw [upd_ne e] at m; exact ⟨af, m, rfl⟩
  · intro t'; by_cases e : t' = t
    · subst e; rw [upd_same]
    · rw [upd_ne e]
  · intro t'; by_cases e : t' = t
    · subst e; rw [upd_same]
    · rw [upd_ne e]
  · intro t' f m; by_cases e : t' = t
    · subst e; rw [upd_same] at m; exact m
    · rw [upd_ne e] at m; exact m

/-- Change the running frame, but not its instances. -/
theorem Inv.setTop (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) (af' : AF) (eF : af'.F = af.F) (eI : af'.I = af.I)
    (ok : FrameOk A (A.tasks t).self bl af') :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with stack := af' :: bl } } := by
  have k := h.tk t
  rw [st] at k
  refine h.setStack t _ ⟨ok, ?_, ?_, k.2.2.2⟩ ?_
  · intro lo m r r' e; rw [eF]; exact k.2.1 lo m r r' (by rw [← eI]; exact e)
  · have l := k.2.2.1
    cases bl with
    | nil => trivial
    | cons lo bl => unfold Link RetLink at *; rw [eF, eI]; exact l
  · intro x m; rw [st]
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨af, .head _, eI.symm⟩
    · exact ⟨x, .tail _ m, rfl⟩

/-- Remove the running frame. -/
theorem Inv.pop (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with stack := bl } } := by
  have k := h.tk t
  rw [st] at k
  exact h.setStack t bl k.2.2.2 (fun x m => ⟨x, by rw [st]; exact .tail _ m, rfl⟩)

theorem Inv.bump (h : Inv P A) : Inv P { A with next := A.next + 1 } ∧ ∀ r, Free { A with next := A.next + 1 } (A.next, r) := by
  refine ⟨{ h with
    tk := fun t => (h.tk t).mono (Mono.tasks (τ := A.tasks) (n := A.tn) h (Nat.le_succ _))
    s1 := fun a => Nat.lt_succ_of_lt (h.s1 a)
    s2 := fun c i => Nat.lt_succ_of_lt (h.s2 c i) }, fun r => ?_⟩
  refine ⟨⟨fun t af r' m e => ?_, fun c i _ e => ?_⟩, fun a _ e => ?_, Nat.lt_succ_self _⟩
  · obtain ⟨_, f, _⟩ := (h.tk t).frame af m
    have := f.st r'; rw [e] at this; exact Nat.lt_irrefl _ this
  · have := h.s2 c i; simp only at e; rw [e] at this; exact Nat.lt_irrefl _ this
  · have := h.s1 a; simp only at e; rw [e] at this; exact Nat.lt_irrefl _ this

/-- The running frame gives away the regions `K`. -/
theorem Inv.kill (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) (K : Reg → Bool)
    (own : ∀ r, K r = true → af.F.owned r = true) (U' L' : Var → Prop)
    (hU : ∀ v, U' v → af.U v ∧ K (af.F.reg v) = false) (hL : ∀ v, L' v → af.L v) (lu : ∀ v, L' v → U' v)
    (D : Option (Option Var)) :
    let af' : AF := { af with U := U', L := L', I := fun r => if K r then (A.next, r) else af.I r, dst := D }
    let A' := { A with next := A.next + 1, tasks := upd A.tasks t { A.tasks t with stack := af' :: bl } }
    Inv P A' ∧ ∀ r, K r = true → Free A' (af.I r) := by
  intro af' A'
  have k := h.tk t
  rw [st] at k
  have amem : af ∈ (A.tasks t).stack := by rw [st]; exact .head _
  have lmem : ∀ lo, lo ∈ bl → lo ∈ (A.tasks t).stack := fun lo m => by rw [st]; exact .tail _ m
  have mono : ∀ slf stk, Mono A A' slf stk := fun slf stk => Mono.tasks (n := A.tn) h (Nat.le_succ _)
  have stamp : ∀ t af r r', af ∈ (A.tasks t).stack → af.I r ≠ (A.next, r') := by
    intro t af r r' m e
    obtain ⟨_, f, _⟩ := (h.tk t).frame af m
    have := f.st r; rw [e] at this; exact Nat.lt_irrefl _ this
  have fr : ∀ t' x, x ∈ (A'.tasks t').stack → (x = af' ∧ t' = t) ∨ (x ∈ (A.tasks t').stack ∧ (t' = t → x ∈ bl)) := by
    intro t' x m
    by_cases e : t' = t
    · subst e
      have m : x ∈ af' :: bl := by simpa [A', upd] using m
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨lmem x m, fun _ => m⟩
    · have m : x ∈ (A.tasks t').stack := by simpa [A', upd, e] using m
      exact .inr ⟨m, fun e' => absurd e' e⟩
  have fk : FrameOk A' (A.tasks t).self bl af' := by
    have f : FrameOk A' (A.tasks t).self bl af := k.1.mono (mono _ [af]) (.head _) (StackOk.al k.2.2.2)
    exact {
      al := f.al
      lu := lu
      ty := fun v a u i => by
        have ⟨u, ku⟩ := hU v u
        have t := f.ty v a u i
        refine ⟨t.zero, t.self, fun e e' => ?_, t.ptr⟩
        have : af'.I (af.F.reg v) = af.I (af.F.reg v) := by simp [af', ku]
        rw [show af'.F = af.F from rfl, this]; exact t.inst e e'
      pt := fun v a u i => f.pt v a (hU v u).1 i
      tok := f.tok
      ot := fun k u => f.ot k (hU k u).1
      inj := fun r r' n e => by
        simp only [af'] at e
        by_cases c : K r = true <;> by_cases c' : K r' = true <;> simp only [c, c', if_true, if_false] at e
        · exact absurd (congrArg Prod.snd e) n
        · exact absurd e.symm (stamp t af r' r amem)
        · exact absurd e (stamp t af r r' amem)
        · exact f.inj r r' n e
      st := fun r => by
        simp only [af']; split
        · exact Nat.lt_succ_self _
        · exact f.st r
      lm := fun v a l => f.lm v a (hL v l)
      om := f.om
      ln := fun v a l => f.ln v a (hL v l) }
  have Ia : ∀ r, af'.I r = (A.next, r) ∨ (af'.I r = af.I r ∧ K r = false) := by
    intro r; by_cases c : K r = true
    · exact .inl (by simp [af', c])
    · exact .inr ⟨by simp [af', c], by simpa using c⟩
  constructor
  · refine { h with
      tk := ?_, emp := ?_, x1 := ?_, x2 := ?_, s1 := fun a => Nat.lt_succ_of_lt (h.s1 a),
      s2 := fun c i => Nat.lt_succ_of_lt (h.s2 c i), rl := ?_, fm := ?_, m3 := ?_, n4 := ?_, n5 := ?_, hs := ?_, sf := ?_, su := ?_ }
    · intro t'
      by_cases e : t' = t
      · subst e
        simp only [A', upd_same]
        refine ⟨fk, ?_, ?_, k.2.2.2.mono (mono _ _)⟩
        · intro lo m r' r e
          rcases Ia r' with c | ⟨c, _⟩
          · rw [c] at e; exact absurd e.symm (stamp _ lo r r' (lmem lo m))
          · rw [c] at e; exact k.2.1 lo m r' r e
        · have l := k.2.2.1
          cases bl with
          | nil => trivial
          | cons lo bl =>
            obtain ⟨d, a, b⟩ := l
            refine ⟨d, a, fun v e => ⟨(b v e).1, (b v e).2.imp id ?_⟩⟩
            unfold RetLink
            show _ → (match af.F.ret with
              | .none => False
              | .new | .shared => True
              | .reg R => af.F.owned R = true ∨ af'.I R = _ ∨ ∀ lo', lo' ∈ lo :: bl → ∀ r, af'.I R ≠ lo'.I r)
            cases af.F.ret with
            | none => exact id
            | new => exact id
            | shared => exact id
            | reg R =>
              intro c
              rcases Ia R with c' | ⟨c', _⟩
              · refine .inr (.inr fun lo' m r e => ?_)
                rw [c'] at e; exact stamp _ lo' r R (lmem lo' m) e.symm
              · show _ ∨ af'.I R = _ ∨ ∀ lo', lo' ∈ lo :: bl → ∀ r, af'.I R ≠ lo'.I r
                rw [c']; exact c
      · simp only [A', upd_ne e]; exact (h.tk t').mono (mono _ _)
    · intro t' le
      have e : t' ≠ t := by rintro rfl; have := h.emp _ le; rw [this] at st; cases st
      simp only [A', upd_ne e]; exact h.emp t' le
    · intro t1 t2 x y r r' n m m'
      rcases fr t1 x m with ⟨rfl, rfl⟩ | ⟨p, _⟩ <;> rcases fr t2 y m' with ⟨rfl, rfl⟩ | ⟨p', _⟩
      · exact absurd rfl n
      · rcases Ia r with c | ⟨c, _⟩ <;> rw [c]
        · exact (stamp _ y r' r p').symm
        · exact h.x1 _ _ _ _ r r' n amem p'
      · rcases Ia r' with c | ⟨c, _⟩ <;> rw [c]
        · exact stamp _ x r r' p
        · exact h.x1 _ _ _ _ r r' n p amem
      · exact h.x1 _ _ _ _ r r' n p p'
    · intro t1 x r c i m f
      rcases fr t1 x m with ⟨rfl, rfl⟩ | ⟨m, _⟩
      · rcases Ia r with c' | ⟨c', _⟩ <;> rw [c']
        · intro e; have := h.s2 c i; simp only [A'] at e; rw [← e] at this; exact Nat.lt_irrefl _ this
        · exact h.x2 _ _ r c i amem f
      · exact h.x2 _ _ r c i m f
    · intro a ra
      obtain ⟨x, y, z⟩ := h.rl a ra
      refine ⟨x, fun t1 f r m => ?_, z⟩
      rcases fr t1 f m with ⟨rfl, rfl⟩ | ⟨m, _⟩
      · rcases Ia r with c | ⟨c, _⟩ <;> rw [c]
        · intro e; have := h.s1 a; simp only [A'] at e; rw [e] at this; exact Nat.lt_irrefl _ this
        · exact y _ _ r amem
      · exact y _ _ r m
    all_goals
      first
      | (intro t' a; by_cases e : t' = t
         · subst e; simp only [A', upd_same]; first | exact h.fm _ a | exact h.m3 _ a | exact h.n4 _ a | exact h.n5 _ a | exact h.hs _ a | exact h.sf _ a
         · simp only [A', upd_ne e]; first | exact h.fm _ a | exact h.m3 _ a | exact h.n4 _ a | exact h.n5 _ a | exact h.hs _ a | exact h.sf _ a)
      | skip
    intro t1 t2 a
    have : ∀ t', (A'.tasks t').self = (A.tasks t').self := by
      intro t'; by_cases e : t' = t
      · subst e; simp only [A', upd_same]
      · simp only [A', upd_ne e]
    rw [this, this]; exact h.su t1 t2 a
  · intro r kr
    have o := owned_modes (own r kr)
    refine ⟨⟨fun t1 x r' m => ?_, fun c i f e => h.x2 _ _ r c i amem f e.symm⟩, fun a ra => (h.rl a ra).2.1 _ _ r amem,
      Nat.lt_succ_of_lt (k.1.st r)⟩
    rcases fr t1 x m with ⟨rfl, rfl⟩ | ⟨m, b⟩
    · rcases Ia r' with c | ⟨c, d⟩ <;> rw [c]
      · exact (stamp _ af r r' amem).symm
      · intro e
        by_cases q : r' = r
        · subst q; rw [d] at kr; cases kr
        · exact o.2.1 (k.1.inj r' r q e).2
    · by_cases q : t1 = t
      · intro e
        rcases k.2.1 x (b q) r r' e.symm with c | ⟨c, _⟩
        · exact o.2.1 c
        · exact o.2.2.1 c
      · exact h.x1 _ _ _ _ r' r q m amem

/-- A new running frame. Its instances are free, or those of the frame that waits for it. -/
theorem Inv.push (h : Inv P A) {t} (lt : t < A.tn) (nf : AF) (ok : StackOk A (A.tasks t).self (nf :: (A.tasks t).stack))
    (fi : ∀ r, Free A (nf.I r) ∨ ∃ af r0, af ∈ (A.tasks t).stack ∧ nf.I r = af.I r0) :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with stack := nf :: (A.tasks t).stack } } := by
  have fr : ∀ t' x, x ∈ (upd A.tasks t { A.tasks t with stack := nf :: (A.tasks t).stack } t').stack →
      (x = nf ∧ t' = t) ∨ x ∈ (A.tasks t').stack := by
    intro t' x m
    by_cases e : t' = t
    · subst e; rw [upd_same] at m
      rcases List.mem_cons.1 m with rfl | m
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr m
    · rw [upd_ne e] at m; exact .inr m
  have others : ∀ t', (upd A.tasks t { A.tasks t with stack := nf :: (A.tasks t).stack } t').self = (A.tasks t').self ∧
      (upd A.tasks t { A.tasks t with stack := nf :: (A.tasks t).stack } t').more = (A.tasks t').more ∧
      (upd A.tasks t { A.tasks t with stack := nf :: (A.tasks t).stack } t').handle = (A.tasks t').handle := by
    intro t'; by_cases e : t' = t
    · subst e; rw [upd_same]; exact ⟨rfl, rfl, rfl⟩
    · rw [upd_ne e]; exact ⟨rfl, rfl, rfl⟩
  refine { h with
    tk := ?_, emp := ?_, x1 := ?_, x2 := ?_, rl := ?_, fm := ?_, m3 := ?_, n4 := ?_, n5 := ?_, hs := ?_, sf := ?_, su := ?_ }
  · intro t'
    by_cases e : t' = t
    · subst e; simp only [upd_same]; exact ok.mono (Mono.tasks (n := A.tn) h (Nat.le_refl _))
    · simp only [upd_ne e]; exact (h.tk t').mono (Mono.tasks (n := A.tn) h (Nat.le_refl _))
  · intro t' le
    have e : t' ≠ t := by rintro rfl; exact absurd lt (Nat.not_lt.2 le)
    simp only [upd_ne e]; exact h.emp t' le
  · intro t1 t2 x y r r' n m m'
    rcases fr t1 x m with ⟨rfl, rfl⟩ | p <;> rcases fr t2 y m' with ⟨rfl, rfl⟩ | p'
    · exact absurd rfl n
    · rcases fi r with f | ⟨z, r0, a, b⟩
      · exact (f.fr _ _ _ p').symm
      · rw [b]; exact h.x1 _ _ _ _ _ _ n a p'
    · rcases fi r' with f | ⟨z, r0, a, b⟩
      · exact f.fr _ _ _ p
      · rw [b]; exact h.x1 _ _ _ _ _ _ n p a
    · exact h.x1 _ _ _ _ _ _ n p p'
  · intro t1 x r c i m f
    rcases fr t1 x m with ⟨rfl, rfl⟩ | m
    · rcases fi r with f' | ⟨z, r0, a, b⟩
      · exact (f'.sl _ _ f).symm
      · rw [b]; exact h.x2 _ _ _ _ _ a f
    · exact h.x2 _ _ _ _ _ m f
  · intro a ra
    obtain ⟨x, y, z⟩ := h.rl a ra
    refine ⟨x, fun t1 f r m => ?_, z⟩
    rcases fr t1 f m with ⟨rfl, rfl⟩ | m
    · rcases fi r with f' | ⟨z, r0, a', b⟩
      · exact f'.rl a ra
      · rw [b]; exact y _ _ _ a'
    · exact y _ _ _ m
  · intro t' f; rw [(others t').2.1]; exact h.fm t' f
  · intro t' a; simp only [(others t').1, (others t').2.1]; exact h.m3 t' a
  · intro t' a; simp only [(others t').1]; exact h.n4 t' a
  · intro t' a; simp only [(others t').2.2]; exact h.n5 t' a
  · intro t' a; simp only [(others t').1, (others t').2.2]; exact h.hs t' a
  · intro t' a; simp only [(others t').1]; exact h.sf t' a
  · intro t1 t2 a; simp only [(others t1).1, (others t2).1]; exact h.su t1 t2 a

/-- A new task without frames. -/
theorem Inv.newTask (h : Inv P A) (T : AT) (st : T.stack = [])
    (hs : ∀ a, T.self = some a → ¬ A.sh a ∧ (A.heap a).fins = [] ∧ a < A.hn ∧ (∀ k, ¬ A.N k a) ∧ A.M a ∧
      ∀ t, (A.tasks t).self ≠ some a)
    (hh : T.handle = none)
    (hf : ∀ f, f ∈ T.more → isFinalizer P f = true) :
    Inv P { A with tn := A.tn + 1, tasks := upd A.tasks A.tn T } := by
  have fr : ∀ t' x, x ∈ (upd A.tasks A.tn T t').stack → x ∈ (A.tasks t').stack := by
    intro t' x m; by_cases e : t' = A.tn
    · subst e; rw [upd_same, st] at m; cases m
    · rw [upd_ne e] at m; exact m
  refine { h with
    tk := ?_, emp := ?_, x1 := ?_, x2 := ?_, rl := ?_, fm := ?_, m3 := ?_, n4 := ?_, n5 := ?_, hs := ?_, sf := ?_, su := ?_ }
  · intro t'
    by_cases e : t' = A.tn
    · subst e; simp only [upd_same, st]; trivial
    · simp only [upd_ne e]; exact (h.tk t').mono (Mono.tasks h (Nat.le_refl _))
  · intro t' le
    have e : t' ≠ A.tn := Nat.ne_of_gt le
    simp only [upd_ne e]; exact h.emp t' (Nat.le_of_succ_le le)
  · intro t1 t2 x y r r' n m m'; exact h.x1 _ _ _ _ _ _ n (fr _ _ m) (fr _ _ m')
  · intro t1 x r c i m; exact h.x2 _ _ _ _ _ (fr _ _ m)
  · intro a ra
    obtain ⟨x, y, z⟩ := h.rl a ra
    exact ⟨x, fun t1 f r m => y _ _ _ (fr _ _ m), z⟩
  · intro t' f; by_cases e : t' = A.tn
    · subst e; simp only [upd_same]; exact hf f
    · simp only [upd_ne e]; exact h.fm t' f
  · intro t' a; by_cases e : t' = A.tn
    · subst e; simp only [upd_same]; exact fun s _ => (hs a s).2.2.2.2.1
    · simp only [upd_ne e]; exact h.m3 t' a
  · intro t' a k; by_cases e : t' = A.tn
    · subst e; simp only [upd_same]; exact fun s => (hs a s).2.2.2.1 k
    · simp only [upd_ne e]; exact h.n4 t' a k
  · intro t' a; by_cases e : t' = A.tn
    · subst e; simp only [upd_same, hh]; intro s; cases s
    · simp only [upd_ne e]; exact h.n5 t' a
  · intro t' a; by_cases e : t' = A.tn
    · subst e; simp only [upd_same, hh]; intro s; cases s
    · simp only [upd_ne e]; exact h.hs t' a
  · intro t' a; by_cases e : t' = A.tn
    · subst e; simp only [upd_same]; exact fun s => ⟨(hs a s).1, (hs a s).2.1, (hs a s).2.2.1⟩
    · simp only [upd_ne e]; exact h.sf t' a
  · intro t1 t2 a
    by_cases e : t1 = A.tn <;> by_cases e' : t2 = A.tn
    · subst e e'; intros; rfl
    · subst e; simp only [upd_same, upd_ne e']; exact fun s s' => absurd s' ((hs a s).2.2.2.2.2 t2)
    · subst e'; simp only [upd_same, upd_ne e]; exact fun s s' => absurd s ((hs a s').2.2.2.2.2 t1)
    · simp only [upd_ne e, upd_ne e']; exact h.su t1 t2 a

/-- An ordinary task gets a handle. -/
theorem Inv.setHandle (h : Inv P A) (t : Nat) (a : Addr) (lt : t < A.tn) (sn : (A.tasks t).self = none)
    (ha : ¬ A.N true a ∧ ¬ A.sh a ∧ a < A.hn) :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with handle := some a } } := by
  have o : ∀ t', (upd A.tasks t { A.tasks t with handle := some a } t').stack = (A.tasks t').stack ∧
      (upd A.tasks t { A.tasks t with handle := some a } t').self = (A.tasks t').self ∧
      (upd A.tasks t { A.tasks t with handle := some a } t').more = (A.tasks t').more := by
    intro t'; by_cases e : t' = t
    · subst e; rw [upd_same]; exact ⟨rfl, rfl, rfl⟩
    · rw [upd_ne e]; exact ⟨rfl, rfl, rfl⟩
  refine { h with
    tk := fun t' => ?_, emp := fun t' le => ?_, x1 := fun t1 t2 x y r r' => ?_, x2 := fun t1 => ?_, rl := fun b r => ?_, fm := fun t' => ?_
    m3 := fun t' => ?_, n4 := fun t' => ?_, n5 := fun t' b s => ?_, hs := fun t' b s => ?_, sf := fun t' => ?_, su := fun t1 t2 => ?_ }
  all_goals simp only [o]
  · exact (h.tk t').mono (Mono.tasks h (n := A.tn) (Nat.le_refl _))
  · have e : t' ≠ t := by rintro rfl; exact absurd lt (Nat.not_lt.2 le)
    simp only [upd_ne e]; exact h.emp t' le
  · exact h.x1 t1 t2 x y r r'
  · exact h.x2 t1
  · exact h.rl b r
  · exact h.fm t'
  · exact h.m3 t'
  · exact h.n4 t'
  · by_cases e : t' = t
    · subst e; simp only [upd_same] at s; cases s; exact ha
    · simp only [upd_ne e] at s; exact h.n5 t' b s
  · by_cases e : t' = t
    · subst e; exact sn
    · simp only [upd_ne e] at s; exact h.hs t' b s
  · exact h.sf t'
  · exact h.su t1 t2

/-- An instance stays free if the frames do not get new ones. -/
theorem Free.tasks {J} (f : Free A J) {τ : Nat → AT} {n nx} (l : A.next ≤ nx)
    (fr : ∀ t af, af ∈ (τ t).stack → ∃ t0 af0, af0 ∈ (A.tasks t0).stack ∧ af0.I = af.I) :
    Free { A with tasks := τ, tn := n, next := nx } J where
  fr t af r m := by obtain ⟨t0, a, m, e⟩ := fr t af m; rw [← e]; exact f.fr t0 a r m
  sl := f.sl
  rl := f.rl
  st := Nat.lt_of_lt_of_le f.st l

end Borrowck

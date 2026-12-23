import Borrowck.Micro
/-! # Small changes that preserve the invariant: the heap -/
namespace Borrowck

variable {P : Program} {A : AS}

theorem Edge1.edge {h : Heap} {a b} (e : Edge1 h a b) : Edge h a b := .inl e

theorem Inv.lt_hn (h : Inv P A) {a} (n : A.heap a ≠ {}) : a < A.hn := by
  apply Classical.byContradiction; intro c; exact n (h.un a (Nat.le_of_not_lt c))

theorem Inv.sh_lt (h : Inv P A) {a} (s : A.sh a) : a < A.hn :=
  h.lt_hn (fun e => by unfold AS.sh at s; rw [e] at s; cases s)

/-! ## `N` only needs to contain what somebody holds -/

def Held (A : AS) (k : Bool) (a : Addr) : Prop :=
  A.sh a ∨ (∃ t af r, af ∈ (A.tasks t).stack ∧ (A.tasks t).self.isSome = k ∧ A.inst a = af.I r) ∨
    (k = false ∧ ∃ c i, A.Full c i ∧ A.inst a = A.Q c i)

theorem Inv.refine (h : Inv P A) : ∃ N', Inv P { A with N := N' } ∧ ∀ k a, N' k a → a < A.hn ∧ Held A k a := by
  refine ⟨fun k a => A.N k a ∧ a < A.hn ∧ Held A k a, ?_, fun k a x => x.2⟩
  have step : ∀ k a b, Held A k a → Edge1 A.heap a b → Held A k b := by
    intro k a b x e
    by_cases s : A.sh a
    · exact .inl (h.e2 a b s e)
    · rcases h.e3 a b s e with s' | i
      · exact .inl s'
      · unfold Held; rw [i]; exact x.elim (fun x => absurd x s) .inr
  refine { h with
    tk := fun t => ?_, gl := fun l a m m' => ?_, n1 := fun k a b x e => ?_, n2 := fun c i S b x s m => ?_, n3 := fun a s => ?_,
    n4 := fun t a k s x => h.n4 t a k s x.1, n5 := fun t a s => ?_ }
  · have key : ∀ stk, (∀ x, x ∈ stk → x ∈ (A.tasks t).stack) → StackOk A (A.tasks t).self stk →
        StackOk { A with N := fun k a => A.N k a ∧ a < A.hn ∧ Held A k a } (A.tasks t).self stk := by
      intro stk
      induction stk with
      | nil => intro _ _; trivial
      | cons af bl ih =>
        intro sub ok
        refine ⟨{ ok.1 with ty := fun v a u i => ?_, ln := fun v a l nf i => ?_ }, ok.2.1, ok.2.2.1, ih (fun x m => sub x (.tail _ m)) ok.2.2.2⟩
        · have t := ok.1.ty v a u i; exact ⟨t.1, t.2, t.3, t.4⟩
        · refine ⟨ok.1.ln v a l nf i, ok.1.al v a i, ?_⟩
          have ty := ok.1.ty v a (ok.1.lu v l) i
          by_cases z : af.F.reg v = 0
          · exact .inl (ty.zero z)
          · by_cases s : A.sh a
            · exact .inl s
            · have e := (ty.inst z (fun f => s (nf f))).resolve_left s
              exact .inr (.inl ⟨t, af, _, sub af (.head _), rfl, e⟩)
    exact key _ (fun _ m => m) (h.tk t)
  · have g := h.gl l a m m'; exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, g.1, .inl g.2.1⟩
  · exact ⟨h.n1 k a b x.1 e, h.e1 a b e.edge, step k a b x.2.2 e⟩
  · refine ⟨h.n2 c i S b x.1 s m, h.e1 c b (.inr ⟨i, S, s, m⟩), ?_⟩
    rcases h.e4 c i S b s m with s' | e
    · exact .inl s'
    · exact .inr (.inr ⟨rfl, c, i, ⟨S, s⟩, e⟩)
  · exact ⟨h.n3 a s, h.sh_lt s, .inl s⟩
  · have x := h.n5 t a s; exact ⟨fun y => x.1 y.1, x.2⟩

/-! ## Instances -/

/-- Everything in the free instance `J` gets a new owner. -/
theorem Inv.merge (h : Inv P A) {J J' : Inst} (f : Free A J) (st : J'.1 < A.next) :
    Inv P { A with inst := fun a => if A.inst a = J then J' else A.inst a } := by
  have keep : ∀ a I, I ≠ J → A.inst a = I → (if A.inst a = J then J' else A.inst a) = I := by
    intro a I n e; rw [if_neg (by rw [e]; exact n)]; exact e
  refine { h with tk := fun t => ?_, e3 := fun a b s e => ?_, e4 := fun c i S b s m => ?_, s1 := fun a => ?_, rl := fun a r => ?_ }
  · refine (h.tk t).mono ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => Iff.rfl, fun _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ x => x,
      fun _ x => x, fun _ x => x, h.e3⟩
    intro af r a m _ _ e; exact keep a _ (f.fr t af r m) e
  · refine (h.e3 a b s e).imp id fun e => ?_
    simp only; rw [e]
  · exact (h.e4 c i S b s m).imp id fun e => keep b _ (f.sl c i ⟨S, s⟩) e
  · simp only; split
    · exact st
    · exact h.s1 a
  · have x := h.rl a r
    have n := f.rl a r
    simp only [if_neg n]; exact x

/-! ## New objects -/

theorem Inv.alloc (h : Inv P A) (ob : Obj) (J : Inst) (k : Bool) (nb : ∀ k a, A.N k a → a < A.hn) (st : J.1 < A.next)
    (hr : ob.released = false) (hc : ob.collected = false) (hf : ob.fins = []) (hs : ob.slots = []) (hres : ob.res = [])
    (fs : ∀ l b, l ∈ ob.fields → b ∈ l → b < A.hn ∧ A.M b ∧ A.N k b ∧ (ob.shared = true → A.sh b) ∧ (A.sh b ∨ A.inst b = J)) :
    Inv P { A with
      heap := upd A.heap A.hn ob, hn := A.hn + 1, inst := upd A.inst A.hn J
      M := fun a => A.M a ∨ a = A.hn
      N := fun k' a => A.N k' a ∨ (a = A.hn ∧ (k' = k ∨ (k' = true ∧ ob.shared = true))) } := by
  have ne : ∀ {a}, a < A.hn → a ≠ A.hn := fun l => Nat.ne_of_lt l
  have hp : ∀ {a}, a ≠ A.hn → upd A.heap A.hn ob a = A.heap a := fun n => upd_ne n
  have old : A.heap A.hn = {} := h.un _ (Nat.le_refl _)
  -- references of the new heap
  have ed1 : ∀ a b, Edge1 (upd A.heap A.hn ob) a b → (a ≠ A.hn ∧ Edge1 A.heap a b) ∨ (a = A.hn ∧ ∃ l, l ∈ ob.fields ∧ b ∈ l) := by
    intro a b e
    by_cases c : a = A.hn
    · subst c; refine .inr ⟨rfl, ?_⟩
      rcases e with e | e
      · unfold Field at e; rw [upd_same] at e; exact e
      · rw [upd_same, hres] at e; cases e
    · refine .inl ⟨c, ?_⟩; unfold Edge1 Field at *; rw [hp c] at e; exact e
  have sl : ∀ c i S, Slot (upd A.heap A.hn ob) c i S → Slot A.heap c i S ∧ c ≠ A.hn := by
    intro c i S e
    by_cases q : c = A.hn
    · subst q; unfold Slot at e; rw [upd_same, hs] at e; simp at e
    · unfold Slot at *; rw [hp q] at e; exact ⟨e, q⟩
  have shn : ¬ A.sh A.hn := by unfold AS.sh; rw [old]; simp
  have sh' : ∀ a, a < A.hn → ((upd A.heap A.hn ob a).shared = true ↔ A.sh a) := by
    intro a l; rw [hp (ne l)]
  have full : ∀ c i, (∃ S, Slot (upd A.heap A.hn ob) c i S) → A.Full c i := fun c i ⟨S, s⟩ => ⟨S, (sl c i S s).1⟩
  refine {
    tk := fun t => ?_, emp := h.emp, x1 := h.x1, x2 := fun t af r c i m f => h.x2 t af r c i m (full c i f)
    x3 := fun c i c' i' f f' => h.x3 c i c' i' (full c i f) (full c' i' f')
    e1 := fun a b e => ?_, e2 := fun a b s e => ?_, e3 := fun a b s e => ?_, e4 := fun c i S b s m => ?_
    s1 := fun a => ?_, s2 := h.s2, un := fun a l => ?_, rl := fun a r => ?_, fn := fun a f m => ?_, fm := h.fm
    gl := fun l a m m' => ?_, m1 := fun a b m e => ?_, m2 := fun a n => ?_, m3 := fun t a s n => .inl (h.m3 t a s n)
    m4 := fun a m => ?_, n1 := fun k' a b m e => ?_, n2 := fun c i S b m s m' => ?_, n3 := fun a s => ?_
    n4 := fun t a k' s m => ?_, n5 := fun t a s => ?_, hs := h.hs, sf := fun t a s => ?_, su := h.su }
  · refine (h.tk t).mono ⟨Nat.le_succ _, Nat.le_refl _, sh', fun a l => by simp only; rw [hp (ne l)], ?_, ?_,
      fun a m => .inl m, fun a m => .inl m, h.e3⟩
    · intro af r a _ l _ e; simp only; rw [upd_ne (ne l)]; exact e
    · intro af v k a _ _ _ _ _ _ f
      have : k ≠ A.hn := by rintro rfl; unfold Field at f; rw [old] at f; obtain ⟨_, x, _⟩ := f; cases x
      unfold Field at *; simp only; rw [hp this]; exact f
  · rcases e with e | ⟨i, S, s, m⟩
    · rcases ed1 a b e with ⟨_, e⟩ | ⟨_, l, m, m'⟩
      · exact Nat.lt_succ_of_lt (h.e1 a b (.inl e))
      · exact Nat.lt_succ_of_lt (fs l b m m').1
    · exact Nat.lt_succ_of_lt (h.e1 a b (.inr ⟨i, S, (sl a i S s).1, m⟩))
  · rcases ed1 a b e with ⟨n, e⟩ | ⟨q, l, m, m'⟩
    · have s : A.sh a := by unfold AS.sh at s ⊢; simp only at s; rw [hp n] at s; exact s
      exact (sh' b (h.e1 a b e.edge)).2 (h.e2 a b s e)
    · subst q; have x := fs l b m m'
      unfold AS.sh at s; simp only [upd_same] at s
      exact (sh' b x.1).2 (x.2.2.2.1 s)
  · rcases ed1 a b e with ⟨n, e⟩ | ⟨q, l, m, m'⟩
    · have s : ¬ A.sh a := by unfold AS.sh at s ⊢; simp only at s; rw [hp n] at s; exact s
      have lb := h.e1 a b e.edge
      simp only; rw [upd_ne n, upd_ne (ne lb)]
      exact (h.e3 a b s e).imp (sh' b lb).2 id
    · subst q; have x := fs l b m m'
      simp only [upd_same]; rw [upd_ne (ne x.1)]
      exact x.2.2.2.2.imp (sh' b x.1).2 id
  · have s := (sl c i S s).1
    have lb := h.e1 c b (.inr ⟨i, S, s, m⟩)
    simp only; rw [upd_ne (ne lb)]
    exact (h.e4 c i S b s m).imp (sh' b lb).2 id
  · simp only; by_cases c : a = A.hn
    · subst c; rw [upd_same]; exact st
    · rw [upd_ne c]; exact h.s1 a
  · have : a ≠ A.hn := Nat.ne_of_gt l
    simp only; rw [hp this]; exact h.un a (Nat.le_of_succ_le l)
  · by_cases c : a = A.hn
    · subst c; simp only [upd_same] at r; rw [hr] at r; cases r
    · simp only [hp c] at r
      obtain ⟨x, y, z⟩ := h.rl a r
      unfold AS.sh at *; simp only [hp c, upd_ne c]
      exact ⟨x, y, fun c i f => z c i (full c i f)⟩
  · by_cases c : a = A.hn
    · subst c; simp only [upd_same, hf] at m; cases m
    · unfold AS.sh; simp only [hp c] at m ⊢; exact h.fn a f m
  · have g := h.gl l a m m'; exact ⟨Nat.lt_succ_of_lt g.1, (sh' a g.1).2 g.2.1, .inl g.2.2.1, .inl g.2.2.2⟩
  · rcases e with e | ⟨i, S, s, mb⟩
    · rcases ed1 a b e with ⟨n, e⟩ | ⟨_, l, m1, m2⟩
      · exact .inl (h.m1 a b (m.resolve_right n) (.inl e))
      · exact .inl (fs l b m1 m2).2.1
    · have s := sl a i S s
      exact .inl (h.m1 a b (m.resolve_right s.2) (.inr ⟨i, S, s.1, mb⟩))
  · by_cases c : a = A.hn
    · exact .inr c
    · simp only [hp c] at n; exact .inl (h.m2 a n)
  · by_cases c : a = A.hn
    · subst c; simp only [upd_same]; exact hc
    · simp only [hp c]; exact h.m4 a (m.resolve_right c)
  · rcases ed1 a b e with ⟨n, e⟩ | ⟨q, l, m1, m2⟩
    · exact .inl (h.n1 k' a b (m.resolve_right (fun x => n x.1)) e)
    · subst q
      have x := fs l b m1 m2
      rcases m with m | ⟨_, rfl | ⟨rfl, s⟩⟩
      · exact absurd (nb _ _ m) (Nat.lt_irrefl _)
      · exact .inl x.2.2.1
      · exact .inl (h.n3 b (x.2.2.2.1 s))
  · have s := sl c i S s
    exact .inl (h.n2 c i S b (m.resolve_right (fun x => s.2 x.1)) s.1 m')
  · by_cases c : a = A.hn
    · subst c; unfold AS.sh at s; simp only [upd_same] at s; exact .inr ⟨rfl, .inr ⟨rfl, s⟩⟩
    · unfold AS.sh at s; simp only [hp c] at s; exact .inl (h.n3 a s)
  · have l := (h.sf t a s).2.2
    exact h.n4 t a k' s (m.resolve_right (fun x => ne l x.1))
  · have x := h.n5 t a s
    refine ⟨fun m => ?_, ?_, Nat.lt_succ_of_lt x.2.2⟩
    · exact x.1 (m.resolve_right (fun y => ne x.2.2 y.1))
    · exact fun s => x.2.1 ((sh' a x.2.2).1 s)
  · have x := h.sf t a s
    refine ⟨fun s => x.1 ((sh' a x.2.2).1 s), ?_, Nat.lt_succ_of_lt x.2.2⟩
    simp only; rw [hp (ne x.2.2)]; exact x.2.1

/-! ## New references between objects -/

/-- Change the fields or the result of `o`. -/
theorem Inv.edges (h : Inv P A) (o : Addr) (ob : Obj) (lt : o < A.hn)
    (hs : ob.shared = (A.heap o).shared) (hr : ob.released = (A.heap o).released) (hc : ob.collected = (A.heap o).collected)
    (hz : ob.size = (A.heap o).size) (hl : ob.slots = (A.heap o).slots) (hf : ob.fins = (A.heap o).fins)
    (new : ∀ b, (∃ l, l ∈ ob.fields ∧ b ∈ l) ∨ b ∈ ob.res → Edge1 A.heap o b ∨
      (b < A.hn ∧ (A.M o → A.M b) ∧ (∀ k, A.N k o → A.N k b) ∧ (A.sh o → A.sh b) ∧ (¬ A.sh o → A.sh b ∨ A.inst b = A.inst o)))
    (keep : ob.fields = (A.heap o).fields ∨ ∀ t af v, af ∈ (A.tasks t).stack → af.U v → af.isPtr v → ¬ A.sh o →
      A.inst o ≠ af.I (af.F.reg v)) :
    Inv P { A with heap := upd A.heap o ob } := by
  have eq : ∀ {β} (f : Obj → β), f ob = f (A.heap o) → ∀ a, f (upd A.heap o ob a) = f (A.heap a) := by
    intro β f e a; by_cases c : a = o
    · subst c; rw [upd_same]; exact e
    · rw [upd_ne c]
  have sh := eq Obj.shared hs
  have ed1 : ∀ a b, Edge1 (upd A.heap o ob) a b → Edge1 A.heap a b ∨ (a = o ∧
      (b < A.hn ∧ (A.M o → A.M b) ∧ (∀ k, A.N k o → A.N k b) ∧ (A.sh o → A.sh b) ∧ (¬ A.sh o → A.sh b ∨ A.inst b = A.inst o))) := by
    intro a b e
    by_cases c : a = o
    · subst c; unfold Edge1 Field at e; rw [upd_same] at e
      exact (new b e).imp id fun x => ⟨rfl, x⟩
    · unfold Edge1 Field at *; rw [upd_ne c] at e; exact .inl e
  have sl : ∀ c i S, Slot (upd A.heap o ob) c i S ↔ Slot A.heap c i S := by
    intro c i S; unfold Slot; rw [eq Obj.slots hl]
  have full : ∀ c i, (∃ S, Slot (upd A.heap o ob) c i S) → A.Full c i := fun c i ⟨S, s⟩ => ⟨S, (sl c i S).1 s⟩
  have sh' : ∀ a, AS.sh { A with heap := upd A.heap o ob } a ↔ A.sh a := by intro a; unfold AS.sh; simp only [sh]
  refine { h with
    tk := fun t => ?_, x2 := fun t af r c i m f => h.x2 t af r c i m (full c i f)
    x3 := fun c i c' i' f f' => h.x3 c i c' i' (full c i f) (full c' i' f')
    e1 := fun a b e => ?_, e2 := fun a b s e => ?_, e3 := fun a b s e => ?_, e4 := fun c i S b s m => ?_
    un := fun a l => ?_, rl := fun a r => ?_, fn := fun a f m => ?_
    gl := fun l a m m' => ?_, m1 := fun a b m e => ?_, m2 := fun a n => ?_
    m4 := fun a m => ?_, n1 := fun k' a b m e => ?_, n2 := fun c i S b m s m' => ?_, n3 := fun a s => ?_
    n5 := fun t a s => ?_, sf := fun t a s => ?_ }
  · refine (h.tk t).mono ⟨Nat.le_refl _, Nat.le_refl _, fun a _ => sh' a, fun a _ => eq Obj.size hz a, fun _ _ _ _ _ _ e => e, ?_,
      fun a m => m, fun a m => m, h.e3⟩
    intro af v k a m u p sk _ e f
    by_cases c : k = o
    · subst c
      rcases keep with x | x
      · unfold Field at *; simp only [upd_same]; rw [x]; exact f
      · exact absurd e (x t af v m u p sk)
    · unfold Field at *; simp only; rw [upd_ne c]; exact f
  · rcases e with e | ⟨i, S, s, m⟩
    · rcases ed1 a b e with e | ⟨_, x⟩
      · exact h.e1 a b (.inl e)
      · exact x.1
    · exact h.e1 a b (.inr ⟨i, S, (sl a i S).1 s, m⟩)
  · rw [sh'] at s ⊢
    rcases ed1 a b e with e | ⟨rfl, x⟩
    · exact h.e2 a b s e
    · exact x.2.2.2.1 s
  · rw [sh'] at s ⊢
    rcases ed1 a b e with e | ⟨rfl, x⟩
    · exact h.e3 a b s e
    · exact x.2.2.2.2 s
  · rw [sh']; exact h.e4 c i S b ((sl c i S).1 s) m
  · have : a ≠ o := by rintro rfl; exact absurd lt (Nat.not_lt.2 l)
    simp only; rw [upd_ne this]; exact h.un a l
  · rw [sh']; simp only [eq Obj.released hr] at r
    have x := h.rl a r; exact ⟨x.1, x.2.1, fun c i f => x.2.2 c i (full c i f)⟩
  · rw [sh']; simp only [eq Obj.fins hf] at m; exact h.fn a f m
  · rw [sh']; exact h.gl l a m m'
  · rcases e with e | ⟨i, S, s, mb⟩
    · rcases ed1 a b e with e | ⟨rfl, x⟩
      · exact h.m1 a b m (.inl e)
      · exact x.2.1 m
    · exact h.m1 a b m (.inr ⟨i, S, (sl a i S).1 s, mb⟩)
  · simp only [eq Obj.fins hf] at n; exact h.m2 a n
  · simp only [eq Obj.collected hc]; exact h.m4 a m
  · rcases ed1 a b e with e | ⟨rfl, x⟩
    · exact h.n1 k' a b m e
    · exact x.2.2.1 k' m
  · exact h.n2 c i S b m ((sl c i S).1 s) m'
  · rw [sh'] at s; exact h.n3 a s
  · rw [sh']; exact h.n5 t a s
  · rw [sh']; simp only [eq Obj.fins hf]; exact h.sf t a s

/-! ## Queues -/

/-- Put a value of the free instance `J` into the queue of `c`. -/
theorem Inv.putSlot (h : Inv P A) (c : Addr) (rs : List Addr) (J : Inst) (lt : c < A.hn) (f : Free A J)
    (v : ∀ b, b ∈ rs → b < A.hn ∧ (A.M c → A.M b) ∧ (A.N false c → A.N false b) ∧ (A.sh b ∨ A.inst b = J)) :
    Inv P { A with
      heap := upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }
      Q := fun c' i => if c' = c ∧ i = (A.heap c).slots.length then J else A.Q c' i } := by
  have eq : ∀ {β} (f : Obj → β), f { A.heap c with slots := (A.heap c).slots ++ [some rs] } = f (A.heap c) →
      ∀ a, f (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] } a) = f (A.heap a) := by
    intro β f e a; by_cases c' : a = c
    · subst c'; rw [upd_same]; exact e
    · rw [upd_ne c']
  have ed1 : ∀ a b, Edge1 (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }) a b ↔ Edge1 A.heap a b := by
    intro a b; unfold Edge1 Field; rw [eq Obj.fields rfl, eq Obj.res rfl]
  have ed : ∀ a b, Edge (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }) a b →
      Edge1 A.heap a b ∨ ∃ j T, Slot (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }) a j T ∧ b ∈ T :=
    fun a b e => e.imp (ed1 a b).1 id
  have sl : ∀ c' i S, Slot (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }) c' i S →
      (Slot A.heap c' i S ∧ ¬ (c' = c ∧ i = (A.heap c).slots.length)) ∨ (c' = c ∧ i = (A.heap c).slots.length ∧ S = rs) := by
    intro c' i S s
    unfold Slot at *
    by_cases q : c' = c
    · subst q
      rw [upd_same] at s; simp only at s
      by_cases l : i < (A.heap c').slots.length
      · rw [List.getElem?_append_left l] at s; exact .inl ⟨s, fun x => absurd x.2 (Nat.ne_of_lt l)⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt l)] at s
        have z : i - (A.heap c').slots.length = 0 := by
          cases y : i - (A.heap c').slots.length with
          | zero => rfl
          | succ n => rw [y] at s; simp at s
        rw [z] at s; simp at s
        exact .inr ⟨rfl, by omega, s.symm⟩
    · rw [upd_ne q] at s; exact .inl ⟨s, fun x => q x.1⟩
  have full : ∀ c' i, (∃ S, Slot (upd A.heap c { A.heap c with slots := (A.heap c).slots ++ [some rs] }) c' i S) →
      (A.Full c' i ∧ ¬ (c' = c ∧ i = (A.heap c).slots.length)) ∨ (c' = c ∧ i = (A.heap c).slots.length) := by
    rintro c' i ⟨S, s⟩; rcases sl c' i S s with ⟨x, y⟩ | ⟨x, y, _⟩
    · exact .inl ⟨⟨S, x⟩, y⟩
    · exact .inr ⟨x, y⟩
  refine { h with
    tk := fun t => ?_, x2 := fun t af r c' i m s => ?_, x3 := fun c1 i1 c2 i2 s1 s2 e => ?_
    e1 := fun a b e => ?_, e2 := fun a b s e => ?_, e3 := fun a b s e => ?_, e4 := fun c' i S b s m => ?_
    s2 := fun c' i => ?_
    un := fun a l => ?_, rl := fun a r => ?_, fn := fun a f m => ?_
    gl := fun l a m m' => ?_, m1 := fun a b m e => ?_, m2 := fun a n => ?_
    m4 := fun a m => ?_, n1 := fun k' a b m e => ?_, n2 := fun c' i S b m s m' => ?_, n3 := fun a s => ?_
    n5 := fun t a s => ?_, sf := fun t a s => ?_ }
  all_goals simp only [AS.sh, ed1, eq Obj.shared rfl, eq Obj.fins rfl, eq Obj.collected rfl, eq Obj.released rfl] at *
  · exact (h.tk t).mono ⟨Nat.le_refl _, Nat.le_refl _, fun a _ => by unfold AS.sh; simp only [eq Obj.shared rfl], fun a _ => eq Obj.size rfl a,
      fun _ _ _ _ _ _ e => e, fun _ _ _ _ _ _ _ _ _ _ x => by unfold Field at *; simp only [eq Obj.fields rfl]; exact x,
      fun a m => m, fun a m => m, h.e3⟩
  · rcases full c' i s with ⟨x, y⟩ | x
    · rw [if_neg y]; exact h.x2 t af r c' i m x
    · rw [if_pos x]; exact f.fr t af r m
  · rcases full c1 i1 s1 with ⟨x, y⟩ | x <;> rcases full c2 i2 s2 with ⟨x', y'⟩ | x'
    · rw [if_neg y, if_neg y'] at e; exact h.x3 _ _ _ _ x x' e
    · rw [if_neg y, if_pos x'] at e; exact absurd e (f.sl _ _ x)
    · rw [if_pos x, if_neg y'] at e; exact absurd e.symm (f.sl _ _ x')
    · exact ⟨x.1.trans x'.1.symm, x.2.trans x'.2.symm⟩
  · rcases ed a b e with e | ⟨i, S, s, m⟩
    · exact h.e1 a b (.inl e)
    · rcases sl a i S s with ⟨x, _⟩ | ⟨_, _, rfl⟩
      · exact h.e1 a b (.inr ⟨i, S, x, m⟩)
      · exact (v b m).1
  · exact h.e2 a b s e
  · exact h.e3 a b s e
  · rcases sl c' i S s with ⟨x, y⟩ | ⟨x, y, rfl⟩
    · rw [if_neg y]; exact h.e4 c' i S b x m
    · rw [if_pos ⟨x, y⟩]; exact (v b m).2.2.2
  · split
    · exact f.st
    · exact h.s2 c' i
  · have : a ≠ c := by rintro rfl; exact absurd lt (Nat.not_lt.2 l)
    rw [upd_ne this]; exact h.un a l
  · have x := h.rl a r
    refine ⟨x.1, x.2.1, fun c' i s => ?_⟩
    rcases full c' i s with ⟨x', y⟩ | y
    · rw [if_neg y]; exact x.2.2 c' i x'
    · rw [if_pos y]; exact f.rl a r
  · exact h.fn a f m
  · exact h.gl l a m m'
  · rcases ed a b e with e | ⟨i, S, s, mb⟩
    · exact h.m1 a b m (.inl e)
    · rcases sl a i S s with ⟨x, _⟩ | ⟨rfl, _, rfl⟩
      · exact h.m1 a b m (.inr ⟨i, S, x, mb⟩)
      · exact (v b mb).2.1 m
  · exact h.m2 a n
  · exact h.m4 a m
  · exact h.n1 k' a b m e
  · rcases sl c' i S s with ⟨x, _⟩ | ⟨rfl, _, rfl⟩
    · exact h.n2 c' i S b m x m'
    · exact (v b m').2.2.1 m
  · exact h.n3 a s
  · exact h.n5 t a s
  · exact h.sf t a s

/-- Take a value out of a queue. Its instance is free then. -/
theorem Inv.takeSlot (h : Inv P A) (c : Addr) (i : Nat) (S : List Addr) (s : Slot A.heap c i S) :
    let A' : AS := { A with heap := upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none } }
    Inv P A' ∧ Free A' (A.Q c i) := by
  intro A'
  have lt : c < A.hn := h.lt_hn (fun e => by unfold Slot at s; rw [e] at s; simp at s)
  have eq : ∀ {β} (f : Obj → β), f { A.heap c with slots := (A.heap c).slots.set i none } = f (A.heap c) →
      ∀ a, f (upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none } a) = f (A.heap a) := by
    intro β f e a; by_cases c' : a = c
    · subst c'; rw [upd_same]; exact e
    · rw [upd_ne c']
  have ed1 : ∀ a b, Edge1 (upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none }) a b ↔ Edge1 A.heap a b := by
    intro a b; unfold Edge1 Field; rw [eq Obj.fields rfl, eq Obj.res rfl]
  have ed : ∀ a b, Edge (upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none }) a b →
      Edge1 A.heap a b ∨ ∃ j T, Slot (upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none }) a j T ∧ b ∈ T :=
    fun a b e => e.imp (ed1 a b).1 id
  have sl : ∀ c' j T, Slot (upd A.heap c { A.heap c with slots := (A.heap c).slots.set i none }) c' j T →
      Slot A.heap c' j T ∧ ¬ (c' = c ∧ j = i) := by
    intro c' j T x
    unfold Slot at *
    by_cases q : c' = c
    · subst q
      rw [upd_same] at x; simp only at x
      by_cases l : j = i
      · subst l; rw [List.getElem?_set] at x; simp only [if_true] at x; split at x <;> cases x
      · rw [List.getElem?_set_ne (Ne.symm l)] at x; exact ⟨x, fun y => l y.2⟩
    · rw [upd_ne q] at x; exact ⟨x, fun y => q y.1⟩
  have full : ∀ c' j, A'.Full c' j → A.Full c' j ∧ ¬ (c' = c ∧ j = i) := by
    rintro c' j ⟨T, x⟩; exact ⟨⟨T, (sl c' j T x).1⟩, (sl c' j T x).2⟩
  have I' : Inv P A' := by
    refine { h with
      tk := fun t => ?_, x2 := fun t af r c' i m s => h.x2 t af r c' i m (full c' i s).1
      x3 := fun c1 i1 c2 i2 s1 s2 e => h.x3 _ _ _ _ (full _ _ s1).1 (full _ _ s2).1 e
      e1 := fun a b e => ?_, e2 := fun a b s e => ?_, e3 := fun a b s e => ?_, e4 := fun c' i S b s m => h.e4 c' i S b (sl c' i S s).1 m |>.imp (fun x => ?_) id
      un := fun a l => ?_, rl := fun a r => ?_, fn := fun a f m => ?_
      gl := fun l a m m' => ?_, m1 := fun a b m e => ?_, m2 := fun a n => ?_
      m4 := fun a m => ?_, n1 := fun k' a b m e => ?_, n2 := fun c' i S b m s m' => h.n2 c' i S b m (sl c' i S s).1 m', n3 := fun a s => ?_
      n5 := fun t a s => ?_, sf := fun t a s => ?_ }
    all_goals simp only [A', AS.sh, ed1, eq Obj.shared rfl, eq Obj.fins rfl, eq Obj.collected rfl, eq Obj.released rfl] at *
    · exact (h.tk t).mono ⟨Nat.le_refl _, Nat.le_refl _, fun a _ => by unfold AS.sh; simp only [eq Obj.shared rfl], fun a _ => eq Obj.size rfl a,
        fun _ _ _ _ _ _ e => e, fun _ _ _ _ _ _ _ _ _ _ x => by unfold Field at *; simp only [eq Obj.fields rfl]; exact x,
        fun a m => m, fun a m => m, h.e3⟩
    · rcases ed a b e with e | ⟨i, S, s, m⟩
      · exact h.e1 a b (.inl e)
      · exact h.e1 a b (.inr ⟨i, S, (sl a i S s).1, m⟩)
    · exact h.e2 a b s e
    · exact h.e3 a b s e
    · exact x
    · have : a ≠ c := by rintro rfl; exact absurd lt (Nat.not_lt.2 l)
      rw [upd_ne this]; exact h.un a l
    · have x := h.rl a r; exact ⟨x.1, x.2.1, fun c' i s => x.2.2 c' i (full c' i s).1⟩
    · exact h.fn a f m
    · exact h.gl l a m m'
    · rcases ed a b e with e | ⟨i, S, s, mb⟩
      · exact h.m1 a b m (.inl e)
      · exact h.m1 a b m (.inr ⟨i, S, (sl a i S s).1, mb⟩)
    · exact h.m2 a n
    · exact h.m4 a m
    · exact h.n1 k' a b m e
    · exact h.n3 a s
    · exact h.n5 t a s
    · exact h.sf t a s
  refine ⟨I', ⟨fun t af r m => h.x2 t af r c i m ⟨S, s⟩, fun c' j f e => ?_⟩, fun a r => ?_, h.s2 c i⟩
  · obtain ⟨x, y⟩ := full c' j f
    exact y (h.x3 _ _ _ _ x ⟨S, s⟩ e)
  · simp only [A', eq Obj.released rfl] at r; exact (h.rl a r).2.2 c i ⟨S, s⟩

/-! ## Flags -/

/-- `h'` differs only in the flags and finalizers. -/
structure SameRefs (h h' : Heap) : Prop where
  fields : ∀ a, (h' a).fields = (h a).fields
  res : ∀ a, (h' a).res = (h a).res
  slots : ∀ a, (h' a).slots = (h a).slots
  shared : ∀ a, (h' a).shared = (h a).shared
  size : ∀ a, (h' a).size = (h a).size

theorem Inv.flags (h : Inv P A) (h' : Heap) (sr : SameRefs A.heap h')
    (un : ∀ a, A.hn ≤ a → h' a = A.heap a)
    (rl : ∀ a, (h' a).released = true → (A.heap a).released = true ∨ (¬ A.sh a ∧ Unheld A (A.inst a)))
    (fn : ∀ a f, f ∈ (h' a).fins → f ∈ (A.heap a).fins ∨
      (¬ A.sh a ∧ isFinalizer P f = true ∧ A.M a ∧ ∀ t, (A.tasks t).self ≠ some a))
    (m4 : ∀ a, A.M a → (h' a).collected = false) :
    Inv P { A with heap := h' } := by
  have ed1 : ∀ a b, Edge1 h' a b ↔ Edge1 A.heap a b := by intro a b; unfold Edge1 Field; rw [sr.fields, sr.res]
  have sl : ∀ c i S, Slot h' c i S ↔ Slot A.heap c i S := by intro c i S; unfold Slot; rw [sr.slots]
  have ed : ∀ a b, Edge h' a b ↔ Edge A.heap a b := by intro a b; unfold Edge; simp only [ed1, sl]
  have full : ∀ c i, AS.Full { A with heap := h' } c i ↔ A.Full c i := by intro c i; unfold AS.Full; simp only [sl]
  have sh' : ∀ a, AS.sh { A with heap := h' } a ↔ A.sh a := by intro a; unfold AS.sh; simp only [sr.shared]
  refine { h with
    tk := fun t => ?_, x2 := fun t af r c i m f => h.x2 t af r c i m ((full c i).1 f)
    x3 := fun c i c' i' f f' => h.x3 c i c' i' ((full c i).1 f) ((full c' i').1 f')
    e1 := fun a b e => h.e1 a b ((ed a b).1 e)
    e2 := fun a b s e => (sh' b).2 (h.e2 a b ((sh' a).1 s) ((ed1 a b).1 e))
    e3 := fun a b s e => (h.e3 a b (fun x => s ((sh' a).2 x)) ((ed1 a b).1 e)).imp (sh' b).2 id
    e4 := fun c i S b s m => (h.e4 c i S b ((sl c i S).1 s) m).imp (sh' b).2 id
    un := fun a l => by simp only; rw [un a l]; exact h.un a l
    rl := fun a r => ?_, fn := fun a f m => ?_
    gl := fun l a m m' => by rw [sh']; exact h.gl l a m m'
    m1 := fun a b m e => h.m1 a b m ((ed a b).1 e), m2 := fun a n => ?_
    m4 := m4, n1 := fun k' a b m e => h.n1 k' a b m ((ed1 a b).1 e)
    n2 := fun c i S b m s m' => h.n2 c i S b m ((sl c i S).1 s) m', n3 := fun a s => h.n3 a ((sh' a).1 s)
    n5 := fun t a s => by rw [sh']; exact h.n5 t a s, sf := fun t a s => ?_ }
  · exact (h.tk t).mono ⟨Nat.le_refl _, Nat.le_refl _, fun a _ => sh' a, fun a _ => sr.size a, fun _ _ _ _ _ _ e => e,
      fun _ _ _ _ _ _ _ _ _ _ x => by unfold Field at *; simp only [sr.fields]; exact x, fun a m => m, fun a m => m, h.e3⟩
  · rw [sh']; rcases rl a r with r | ⟨s, u⟩
    · have x := h.rl a r; exact ⟨x.1, x.2.1, fun c i f => x.2.2 c i ((full c i).1 f)⟩
    · exact ⟨s, fun t af r m => (u.fr t af r m).symm, fun c i f => (u.sl c i ((full c i).1 f)).symm⟩
  · rw [sh']; rcases fn a f m with m | ⟨s, i, _⟩
    · exact h.fn a f m
    · exact ⟨s, i⟩
  · obtain ⟨f, m⟩ := List.exists_mem_of_ne_nil _ n
    rcases fn a f m with m | ⟨_, _, m, _⟩
    · exact h.m2 a (List.ne_nil_of_mem m)
    · exact m
  · rw [sh']; have x := h.sf t a s
    refine ⟨x.1, ?_, x.2.2⟩
    apply List.eq_nil_iff_forall_not_mem.2; intro f m
    rcases fn a f m with m | ⟨_, _, _, n⟩
    · rw [x.2.1] at m; cases m
    · exact n t s

/-! ## The collector -/

structure AMarked (A : AS) (M : Addr → Prop) : Prop where
  live : ∀ t af v a, af ∈ (A.tasks t).stack → af.L v → ¬ af.isPtr v → a ∈ af.val v → M a
  opn : ∀ t af k a, af ∈ (A.tasks t).stack → af.opn k = true → a ∈ af.val k → M a
  glob : ∀ l a, l ∈ A.glob → a ∈ l → M a
  more : ∀ t a, (A.tasks t).self = some a → (A.tasks t).more ≠ [] → M a
  closed : ∀ a b, M a → Edge A.heap a b → M b

/-- All that frames can still use was marked. -/
theorem AMarked.frame {Mg} (m : AMarked A Mg) {t af v a} (h : Inv P A) (i : af ∈ (A.tasks t).stack) (l : af.L v)
    (av : a ∈ af.val v) : Mg a := by
  by_cases p : af.isPtr v
  · obtain ⟨bl, f, sub⟩ := (h.tk t).frame af i
    unfold AF.isPtr Func.isPtr at p
    cases e : af.F.kind v with
    | obj => rw [e] at p; cases p
    | tok => rw [e] at p; cases p
    | ptr K n =>
      have key : ∀ lo, lo ∈ (A.tasks t).stack → ∀ K, Prot A lo K a → Mg a := by
        rintro lo i K ⟨o, k, km, rfl | ⟨_, _, f⟩⟩
        · exact m.opn t lo K _ i o km
        · exact m.closed k a (m.opn t lo K k i o km) (.inl (.inl f))
      rcases (f.pt v a (f.lu v l) av K n e).2 with ⟨_, p⟩ | ⟨lo, l, K', p⟩
      · exact key af i K p
      · exact key lo (sub lo l) K' p
  · exact m.live t af v a i l p av

theorem Inv.collect (h : Inv P A) {Mg a} (m : AMarked A Mg) (fi : ∀ o, (A.heap o).fins ≠ [] → Mg o) (na : ¬ Mg a) (lt : a < A.hn) :
    Inv P { A with heap := upd A.heap a { A.heap a with collected := true }, M := fun x => A.M x ∧ Mg x } := by
  have h1 : Inv P { A with M := fun x => A.M x ∧ Mg x } := by
    refine { h with
      tk := fun t => ?_
      gl := fun l a i i' => have x := h.gl l a i i'; ⟨x.1, x.2.1, ⟨x.2.2.1, m.glob l a i i'⟩, x.2.2.2⟩
      m1 := fun a b x e => ⟨h.m1 a b x.1 e, m.closed a b x.2 e⟩
      m2 := fun a n => ⟨h.m2 a n, fi a n⟩
      m3 := fun t a s n => ⟨h.m3 t a s n, m.more t a s n⟩
      m4 := fun a x => h.m4 a x.1 }
    have key : ∀ stk, (∀ x, x ∈ stk → x ∈ (A.tasks t).stack) → StackOk A (A.tasks t).self stk →
        StackOk { A with M := fun x => A.M x ∧ Mg x } (A.tasks t).self stk := by
      intro stk
      induction stk with
      | nil => intro _ _; trivial
      | cons af bl ih =>
        intro sub ok
        refine ⟨{ ok.1 with ty := fun v a u i => ?_, lm := fun v a l p i => ?_, om := fun k a o i => ?_ }, ok.2.1, ok.2.2.1,
          ih (fun x m => sub x (.tail _ m)) ok.2.2.2⟩
        · have t := ok.1.ty v a u i; exact ⟨t.1, t.2, t.3, t.4⟩
        · exact ⟨ok.1.lm v a l p i, m.live t af v a (sub af (.head _)) l p i⟩
        · exact ⟨ok.1.om k a o i, m.opn t af k a (sub af (.head _)) o i⟩
    exact key _ (fun _ m => m) (h.tk t)
  refine h1.flags _ ?_ ?_ ?_ ?_ ?_
  · constructor <;> intro x <;> by_cases c : x = a <;> simp [upd, c]
  · intro x l; have : x ≠ a := by rintro rfl; exact absurd lt (Nat.not_lt.2 l)
    simp [upd, this]
  · intro x r; refine .inl ?_; by_cases c : x = a <;> simp [upd, c] at r ⊢ <;> exact r
  · intro x f r; refine .inl ?_; by_cases c : x = a <;> simp [upd, c] at r ⊢ <;> exact r
  · intro x n; have : x ≠ a := by rintro rfl; exact na n.2
    simp only [upd, this, if_false]; exact h.m4 x n.1

/-- Objects that were not marked are not used by anybody. -/
theorem Inv.unmarked (h : Inv P A) {Mg o} (m : AMarked A Mg) (no : ¬ Mg o) (so : ¬ A.sh o) :
    ∃ N', Inv P { A with N := N' } ∧ ∀ k, ¬ N' k o := by
  refine ⟨fun k a => A.N k a ∧ (Mg a ∨ (k = true ∧ A.sh a)), ?_, fun k x => x.2.elim no (fun y => so y.2)⟩
  refine { h with
    tk := fun t => ?_
    gl := fun l a i i' => have x := h.gl l a i i'; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, .inl (m.glob l a i i')⟩
    n1 := fun k a b x e => ⟨h.n1 k a b x.1 e, x.2.imp (fun x => m.closed a b x e.edge) (fun x => ⟨x.1, h.e2 a b x.2 e⟩)⟩
    n2 := fun c i S b x s i' => ⟨h.n2 c i S b x.1 s i', .inl ?_⟩
    n3 := fun a s => ⟨h.n3 a s, .inr ⟨rfl, s⟩⟩
    n4 := fun t a k s x => h.n4 t a k s x.1
    n5 := fun t a s => have x := h.n5 t a s; ⟨fun y => x.1 y.1, x.2⟩ }
  · have key : ∀ stk, (∀ x, x ∈ stk → x ∈ (A.tasks t).stack) → StackOk A (A.tasks t).self stk →
        StackOk { A with N := fun k a => A.N k a ∧ (Mg a ∨ (k = true ∧ A.sh a)) } (A.tasks t).self stk := by
      intro stk
      induction stk with
      | nil => intro _ _; trivial
      | cons af bl ih =>
        intro sub ok
        refine ⟨{ ok.1 with ty := fun v a u i => ?_, ln := fun v a l p i => ?_ }, ok.2.1, ok.2.2.1,
          ih (fun x m => sub x (.tail _ m)) ok.2.2.2⟩
        · have t := ok.1.ty v a u i; exact ⟨t.1, t.2, t.3, t.4⟩
        · exact ⟨ok.1.ln v a l p i, .inl (m.frame h (sub af (.head _)) l i)⟩
    exact key _ (fun _ m => m) (h.tk t)
  · have x := x.2.resolve_right (fun x => by cases x.1)
    exact m.closed c b x (.inr ⟨i, S, s, i'⟩)

end Borrowck

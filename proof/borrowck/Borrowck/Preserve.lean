import Borrowck.Invariant
/-!
# Preservation by heap changes, assignments, calls and returns
-/
namespace Borrowck
open Classical

variable {g : Gh} {n : Nat} {h : Heap} {known : Addr → Prop} {M : Nat → Stat} {val : Nat → Vals}

theorem Glob.bound (G : Glob g n h known) : ∀ r r', Live h r → Edge h r r' → g.δ r' ≤ g.δ r :=
  fun r r' l e => (G.edge r r' l.alloc e).2

/-! ## Making things known or visible -/

section
variable {X : Addr → Prop} {d0 : Nat} {Kp : Nat → Prop} {To : Nat → Site} {Ao : Nat → Nat → Prop}
  {E' : Site → Prop} {Hn : Site → Nat → Prop}

theorem AttOK.low' (a : AttOK g n h Hn E' X d0 Kp Ao) (L : Low g n h known M val)
    (l0 : 0 < n → ∀ i r, X r → d0 ≤ 1 → Ao 1 i → (attach g X d0 Kp To Ao).K 0 r)
    (l1 : ∀ j, 0 < j → j < n → ∀ i r, X r → d0 ≤ j + 1 → Ao (j + 1) i →
      d0 ≤ j ∧ Cov (attach g X d0 Kp To Ao) j (M j).E (M j).H ((M j).P i) r) :
    Low (attach g X d0 Kp To Ao) n h known M val where
  glob := a.glob L.glob
  frame j h0 hj := a.finv_lt hj (L.frame j h0 hj) L.glob.bound
  link0 h0 i r k := by
    rcases k with k | ⟨x, y, z⟩
    · exact .inl (L.link0 h0 i r k)
    · exact l0 h0 i r x y z
  link j h0 hj i r k := by
    rcases k with k | ⟨x, y, z⟩
    · obtain ⟨p, q, c⟩ := L.link j h0 hj i r k
      exact ⟨p, Nat.le_trans (attach_δ r) q, a.cov_lt hj q c⟩
    · obtain ⟨q, c⟩ := l1 j h0 hj i r x y z
      refine ⟨(a.xl r x).alloc, ?_, c⟩
      simp only [attach, x, if_true]; omega
end

/-! ## Heap writes -/

theorem write_st (o f rs r) : (h.write o f rs r).st = (h r).st := by
  unfold Heap.write; split
  · next e => subst e; rfl
  · rfl

theorem write_buf (o f rs r) : (h.write o f rs r).buf = (h r).buf := by
  unfold Heap.write; split
  · next e => subst e; rfl
  · rfl

theorem write_edge {o f rs r r'} (e : Edge (h.write o f rs) r r') : Edge h r r' ∨ (r = o ∧ r' ∈ rs) := by
  obtain ⟨k, e⟩ := e
  unfold Heap.write at e; split at e
  · next q =>
    subst q
    simp only at e; split at e
    · exact .inr ⟨rfl, e⟩
    · exact .inl ⟨k, e⟩
  · exact .inl ⟨k, e⟩

theorem write_reach {o f rs} {X A : Addr → Prop} (xc : ∀ r r', X r → Edge h r r' → X r')
    (rx : ∀ r, r ∈ rs → X r) {r} (hr : Reach (h.write o f rs) A r) :
    Reach h A r ∨ (Reach h A o ∧ X r) := by
  induction hr with
  | base h1 => exact .inl (.base h1)
  | step _ he ih =>
    rcases write_edge he with e | ⟨e, m⟩
    · rcases ih with ih | ih
      · exact .inl (ih.step e)
      · exact .inr ⟨ih.1, xc _ _ ih.2 e⟩
    · subst e
      rcases ih with ih | ih
      · exact .inr ⟨ih, rx _ m⟩
      · exact .inr ⟨ih.1, rx _ m⟩

structure WriteOK (g : Gh) (j : Nat) (h : Heap) (M : Stat) (val : Vals) (o : Addr) (rs : List Addr)
    (X : Addr → Prop) : Prop where
  cov : g.δ o ≤ j → ∀ S, (∀ t t', S t → M.C t t' → S t') → Cov g j M.E M.H S o → ∀ r, X r →
    Cov g j M.E M.H S r
  deep : ∀ a, M.D a → M.O a → ¬ M.E a → ¬ M.B a 0 → o ∈ val a → ∀ r, r ∈ rs → (h r).buf = true →
    Cov0 g j M.E (BB M.B a) r

section write
variable {X : Addr → Prop} {o f : Nat} {rs : List Addr}

theorem FInv.write {j M val} (F : FInv g j h M val)
    (xc : ∀ r r', X r → Edge h r r' → X r') (xl : ∀ r, X r → Live h r) (xd : ∀ r, X r → g.δ r ≤ g.δ o)
    (rx : ∀ r, r ∈ rs → X r) (w : WriteOK g j h M val o rs X) : FInv g j (h.write o f rs) M val where
  vals v hv r hr := by
    unfold Live; rw [write_st]
    rcases write_reach xc rx hr with hr | ⟨ho, x⟩
    · exact F.vals v hv r hr
    · obtain ⟨_, y, z⟩ := F.vals v hv o ho
      exact ⟨xl r x, Nat.le_trans (xd r x) y, w.cov y _ (M.closed v) z r x⟩
  own a ha r hr := by
    unfold Live; rw [write_st]; exact F.own a ha r hr
  deep a h1 h2 h3 h4 o' ho' r he hf := by
    unfold Live; rw [write_st]; rw [write_buf] at hf
    rcases write_edge he with e | ⟨e, m⟩
    · exact F.deep a h1 h2 h3 h4 o' ho' r e hf
    · subst e; exact ⟨xl r (rx r m), w.deep a h1 h2 h3 h4 ho' r m hf⟩

theorem Low.write (L : Low g n h known M val)
    (xc : ∀ r r', X r → Edge h r r' → X r') (xl : ∀ r, X r → Live h r) (xd : ∀ r, X r → g.δ r ≤ g.δ o)
    (rx : ∀ r, r ∈ rs → X r)
    (hk : ∀ j, j ≤ n → g.K j o → ∀ r, X r → g.K j r)
    (w : ∀ j, 0 < j → j < n → WriteOK g j h (M j) (val j) o rs X) :
    Low g n (h.write o f rs) known M val where
  glob := by
    have G := L.glob
    refine ⟨?_, G.world, G.k0, ?_, ?_, G.vis, G.loc⟩
    · intro r r' a e
      rw [write_st] at a; rw [write_st]
      rcases write_edge e with e | ⟨e, m⟩
      · exact G.edge r r' a e
      · subst e; exact ⟨(xl _ (rx _ m)).alloc, xd _ (rx _ m)⟩
    · intro j hj r r' k e
      rcases write_edge e with e | ⟨e, m⟩
      · exact G.closed j hj r r' k e
      · subst e; exact hk j hj k _ (rx _ m)
    · intro j hj r k; unfold Live; rw [write_st]; exact G.live j hj r k
  frame j h0 hj := (L.frame j h0 hj).write xc xl xd rx (w j h0 hj)
  link0 := L.link0
  link j h0 hj i r a := by rw [write_st]; exact L.link j h0 hj i r a

end write

/-! ## New objects -/

/-- Ghost states that agree about an object agree about its being covered. -/
theorem Cov.congr {g g' : Gh} {j E H S r} (hK : ∀ j', j' ≤ j → (g'.K j' r ↔ g.K j' r)) (hT : g'.T j r = g.T j r)
    (hA : ∀ i, g.A j i r → g'.A j i r) (hd : g'.δ r = g.δ r) (c : Cov g j E H S r) :
    Cov g' j E H S r := by
  refine ⟨by rw [hT, hK j (Nat.le_refl _)]; exact c.1, fun k => ?_⟩
  obtain ⟨t, x, y, z⟩ := c.2 ((hK j (Nat.le_refl _)).1 k)
  refine ⟨t, x, y, z.imp (fun ⟨w, e⟩ => ⟨fun j' hj' d => (hK j' (by omega)).2 (w j' hj' (hd ▸ d)), e⟩) ?_⟩
  exact fun ⟨i, a, b⟩ => ⟨i, a, hA i b⟩

/-- `o` is a new object, known to the world if `w`, else accounted to site `t` of the running frame. -/
noncomputable def newGh (g : Gh) (n : Nat) (o : Addr) (w : Prop) (t : Site) : Gh where
  K j r := g.K j r ∨ (w ∧ r = o)
  T j r := if r = o ∧ j = n ∧ ¬ w then t else g.T j r
  A := g.A
  δ r := if r = o then (if w then 0 else n) else g.δ r

section new
variable {o : Addr} {ob : Obj} {w : Prop} {t : Site}

theorem new_ne {r} (e : r ≠ o) : h.new o ob r = h r := by simp [Heap.new, e]
theorem new_eq : h.new o ob o = ob := by simp [Heap.new]
theorem new_edge {r r'} (e : r ≠ o) : Edge (h.new o ob) r r' ↔ Edge h r r' := by
  unfold Edge; rw [new_ne e]

theorem new_live (hu : (h o).st = .unalloc) {r} (l : Live h r) : r ≠ o := by
  intro e; subst e; unfold Live at l; rw [hu] at l; cases l

theorem new_reach (hu : (h o).st = .unalloc) {A : Addr → Prop} (hl : ∀ r, Reach h A r → Live h r) {r}
    (hr : Reach (h.new o ob) A r) : Reach h A r := by
  induction hr with
  | base h1 => exact .base h1
  | step _ he ih => exact ih.step ((new_edge (new_live hu (hl _ ih))).1 he)

theorem newGh_cov {j E H S r} (e : r ≠ o) (c : Cov g j E H S r) :
    Cov (newGh g n o w t) j E H S r :=
  Cov.congr (g := g) (by simp [newGh, e]) (by simp [newGh, e]) (fun _ => id) (by simp [newGh, e]) c

theorem newGh_δ {r} (e : r ≠ o) : (newGh g n o w t).δ r = g.δ r := by simp [newGh, e]

theorem FInv.new {j M val} (F : FInv g j h M val) (G : Glob g n h known)
    (hu : (h o).st = .unalloc) : FInv (newGh g n o w t) j (h.new o ob) M val where
  vals v hv r hr := by
    obtain ⟨x, y, z⟩ := F.vals v hv r (new_reach hu (fun r hr => (F.vals v hv r hr).1) hr)
    have ne := new_live hu x
    unfold Live; rw [new_ne ne, newGh_δ ne]
    exact ⟨x, y, newGh_cov ne z⟩
  own a ha r hr := by
    obtain ⟨x, y, z, u, v⟩ := F.own a ha r hr
    have ne := new_live hu x
    unfold Live; rw [new_ne ne, newGh_δ ne]
    exact ⟨x, y, by simp [newGh, ne, z], u, by simpa [newGh, ne] using v⟩
  deep a h1 h2 h3 h4 o' ho' r he hf := by
    have ne' := new_live hu (F.own a h2 o' ho').1
    have he := (new_edge ne').1 he
    have ne : r ≠ o := fun e => (G.edge o' r (F.own a h2 o' ho').1.alloc he).1 (e ▸ hu)
    rw [new_ne ne] at hf
    obtain ⟨x, y, z⟩ := F.deep a h1 h2 h3 h4 o' ho' r he hf
    unfold Live; rw [new_ne ne]
    exact ⟨x, by simpa [newGh, ne] using y, by simpa [newGh, ne] using z⟩

/-- Contents of a new object. -/
structure NewOK (g : Gh) (n : Nat) (h : Heap) (ob : Obj) (w : Prop) : Prop where
  live : ob.st = .live
  edge : ∀ f r, r ∈ ob.fields f → Live h r ∧ g.δ r ≤ n ∧ (w → g.K 0 r)

theorem Low.new (L : Low g n h known M val) (hu : (h o).st = .unalloc) (hob : NewOK g n h ob w) :
    Low (newGh g n o w t) n (h.new o ob) (fun r => known r ∨ (w ∧ r = o)) M val where
  glob := by
    have G := L.glob
    have eo : ∀ {r'}, Edge (h.new o ob) o r' → r' ≠ o ∧ Live h r' ∧ g.δ r' ≤ n ∧ (w → g.K 0 r') := by
      rintro r' ⟨f, e⟩
      rw [new_eq] at e
      have := hob.edge f r' e
      exact ⟨new_live hu this.1, this⟩
    have δo : (newGh g n o w t).δ o = if w then 0 else n := by simp [newGh]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r r' a e
      by_cases x : r = o
      · subst x
        obtain ⟨ne, l, d, k⟩ := eo e
        rw [new_ne ne, newGh_δ ne, δo]
        refine ⟨l.alloc, ?_⟩
        split
        · next hw => exact G.vis 0 (Nat.zero_le _) _ (k hw)
        · exact d
      · rw [new_edge x] at e; rw [new_ne x] at a
        obtain ⟨p, q⟩ := G.edge r r' a e
        have ne : r' ≠ o := by intro e; subst e; exact p hu
        rw [new_ne ne, newGh_δ ne, newGh_δ x]; exact ⟨p, q⟩
    · intro r k; exact k.imp (G.world r) id
    · intro j hj r k; exact k.imp (G.k0 j hj r) id
    · intro j hj r r' k e
      rcases k with k | ⟨hw, x⟩
      · rw [new_edge (new_live hu (G.live j hj r k))] at e
        exact .inl (G.closed j hj r r' k e)
      · subst x; exact .inl (G.k0 j hj _ ((eo e).2.2.2 hw))
    · intro j hj r k
      rcases k with k | ⟨hw, x⟩
      · have l := G.live j hj r k
        unfold Live; rw [new_ne (new_live hu l)]; exact l
      · subst x; unfold Live; rw [new_eq]; exact hob.live
    · intro j hj r k
      rcases k with k | ⟨hw, x⟩
      · rw [newGh_δ (new_live hu (G.live j hj r k))]; exact G.vis j hj r k
      · subst x; rw [δo, if_pos hw]; exact Nat.zero_le _
    · intro j h0 hj r a d
      by_cases x : r = o
      · subst x
        by_cases hw : w
        · exact .inr ⟨hw, rfl⟩
        · rw [δo, if_neg hw] at d; omega
      · rw [newGh_δ x] at d
        exact .inl (G.loc j h0 hj r (by simpa [newGh, x] using a) d)
  frame j h0 hj := (L.frame j h0 hj).new L.glob hu
  link0 h0 i r a := .inl (L.link0 h0 i r a)
  link j h0 hj i r a := by
    obtain ⟨p, q, c⟩ := L.link j h0 hj i r a
    have ne : r ≠ o := by intro e; subst e; exact p hu
    rw [new_ne ne, newGh_δ ne]; exact ⟨p, q, newGh_cov ne c⟩

end new

/-! ## Drops -/

structure Freed (h h' : Heap) (F : Addr → Prop) : Prop where
  yes : ∀ r, F r → h' r = { h r with st := .freed }
  no : ∀ r, ¬ F r → h' r = h r

section drop
variable {h' : Heap} {F : Addr → Prop}

theorem Freed.edge (d : Freed h h' F) {r r'} : Edge h' r r' ↔ Edge h r r' := by
  unfold Edge
  by_cases f : F r
  · rw [d.yes r f]
  · rw [d.no r f]

theorem Freed.reach (d : Freed h h' F) {A r} (hr : Reach h' A r) : Reach h A r := by
  induction hr with
  | base h1 => exact .base h1
  | step _ he ih => exact ih.step (d.edge.1 he)

theorem Freed.live (d : Freed h h' F) {r} (f : ¬ F r) (l : Live h r) : Live h' r := by
  unfold Live; rw [d.no r f]; exact l

theorem Freed.st (d : Freed h h' F) (hl : ∀ r, F r → Live h r) {r} :
    (h' r).st ≠ .unalloc ↔ (h r).st ≠ .unalloc := by
  by_cases f : F r
  · rw [d.yes r f]; have := (hl r f).alloc; simp [this]
  · rw [d.no r f]

theorem Freed.buf (d : Freed h h' F) {r} : (h' r).buf = (h r).buf := by
  by_cases f : F r
  · rw [d.yes r f]
  · rw [d.no r f]

/-- Only private objects of the running frame are freed: no other frame notices. -/
theorem Low.drop (L : Low g n h known M val) (d : Freed h h' F)
    (hF : ∀ r, F r → Live h r ∧ g.δ r = n ∧ ¬ g.K n r) : Low g n h' known M val where
  glob := by
    have G := L.glob
    refine ⟨?_, G.world, G.k0, ?_, ?_, G.vis, G.loc⟩
    · intro r r' a e
      rw [d.st (fun r f => (hF r f).1)] at a ⊢
      exact G.edge r r' a (d.edge.1 e)
    · intro j hj r r' k e; exact G.closed j hj r r' k (d.edge.1 e)
    · intro j hj r k
      refine d.live (fun f => ?_) (G.live j hj r k)
      obtain ⟨_, x, y⟩ := hF r f
      have := G.vis j hj r k
      have e : j = n := by omega
      subst e; exact y k
  frame j h0 hj := by
    have I := L.frame j h0 hj
    have nf : ∀ {r}, g.δ r ≤ j → ¬ F r := fun x f => by have := (hF _ f).2.1; omega
    refine ⟨?_, ?_, ?_⟩
    · intro v hv r hr
      obtain ⟨x, y, z⟩ := I.vals v hv r (d.reach hr)
      exact ⟨d.live (nf y) x, y, z⟩
    · intro a ha r hr
      obtain ⟨x, y, z⟩ := I.own a ha r hr
      exact ⟨d.live (nf y) x, y, z⟩
    · intro a h1 h2 h3 h4 o ho r he hf
      rw [d.buf] at hf
      have he := d.edge.1 he
      obtain ⟨x, y⟩ := I.deep a h1 h2 h3 h4 o ho r he hf
      obtain ⟨p, q, _⟩ := I.own a h2 o ho
      exact ⟨d.live (nf (Nat.le_trans (L.glob.bound o r p he) q)) x, y⟩
  link0 := L.link0
  link j h0 hj i r a := by
    rw [d.st (fun r f => (hF r f).1)]; exact L.link j h0 hj i r a

theorem FInv.drop {j M val} (I : FInv g j h M val) (d : Freed h h' F) {V' O' D' : Nat → Prop}
    (hV : ∀ v, V' v → M.V v ∧ ∀ r, Reach h (· ∈ val v) r → ¬ F r)
    (hO : ∀ a, O' a → M.O a ∧ ∀ r, r ∈ val a → ¬ F r)
    (hD : ∀ a, D' a → O' a → ¬ M.E a → ¬ M.B a 0 →
      M.D a ∧ ∀ o, o ∈ val a → ∀ r, Edge h o r → (h r).buf = true → ¬ F r) :
    FInv g j h' { M with V := V', O := O', D := D' } val where
  vals v hv r hr := by
    obtain ⟨x, y, z⟩ := I.vals v (hV v hv).1 r (d.reach hr)
    exact ⟨d.live ((hV v hv).2 r (d.reach hr)) x, y, z⟩
  own a ha r hr := by
    obtain ⟨x, y, z⟩ := I.own a (hO a ha).1 r hr
    exact ⟨d.live ((hO a ha).2 r hr) x, y, z⟩
  deep a h1 h2 h3 h4 o ho r he hf := by
    rw [d.buf] at hf
    obtain ⟨p, q⟩ := hD a h1 h2 h3 h4
    obtain ⟨x, y⟩ := I.deep a p (hO a h2).1 h3 h4 o ho r (d.edge.1 he) hf
    exact ⟨d.live (q o ho r (d.edge.1 he) hf) x, y⟩

end drop

/-! ## Assignments -/

/-- What must hold of a new value `rs` of variable `d`. -/
structure ValOK (g : Gh) (j : Nat) (h : Heap) (M : Stat) (d : Var) (rs : List Addr) : Prop where
  vals : M.V d → ∀ r, Reach h (· ∈ rs) r → Live h r ∧ g.δ r ≤ j ∧ Cov g j M.E M.H (M.L d) r
  own : M.O d → ∀ r, r ∈ rs → Live h r ∧ g.δ r ≤ j ∧ g.T j r = d ∧ d ≠ 0 ∧ (g.K j r → M.E d)
  deep : M.D d → M.O d → ¬ M.E d → ¬ M.B d 0 → ∀ o, o ∈ rs → ∀ r, Edge h o r →
    (h r).buf = true → Live h r ∧ Cov0 g j M.E (BB M.B d) r

/-- Change of program point: variables keep their value or get a good one. -/
theorem FInv.move {j M val val'} (I : FInv g j h M val) {E' V' O' D' : Nat → Prop}
    (hE : ∀ t, M.E t → E' t)
    (hv : ∀ v, (val' v = val v ∧ (V' v → M.V v) ∧ (O' v → M.O v) ∧ (O' v → D' v → M.D v)) ∨
      ValOK g j h { M with E := E', V := V', O := O', D := D' } v (val' v)) :
    FInv g j h { M with E := E', V := V', O := O', D := D' } val' where
  vals v hv' r hr := by
    rcases hv v with ⟨e, x, _⟩ | c
    · rw [e] at hr
      obtain ⟨p, q, c⟩ := I.vals v (x hv') r hr
      exact ⟨p, q, c.mono hE (fun _ => id)⟩
    · exact c.vals hv' r hr
  own v hv' r hr := by
    rcases hv v with ⟨e, _, x, _⟩ | c
    · rw [e] at hr
      obtain ⟨p, q, s, t, u⟩ := I.own v (x hv') r hr
      exact ⟨p, q, s, t, fun k => hE _ (u k)⟩
    · exact c.own hv' r hr
  deep v h1 h2 h3 h4 o ho r he hf := by
    rcases hv v with ⟨e, _, x, y⟩ | c
    · rw [e] at ho
      obtain ⟨p, q, s⟩ := I.deep v (y h2 h1) (x h2) (fun e => h3 (hE _ e)) h4 o ho r he hf
      exact ⟨p, q, fun k => let ⟨t, a, b⟩ := s k; ⟨t, a, hE _ b⟩⟩
    · exact c.deep h1 h2 h3 h4 o ho r he hf

end Borrowck

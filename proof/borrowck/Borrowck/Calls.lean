import Borrowck.Preserve
/-!
# Writing to visible objects, calls, returns
-/
namespace Borrowck
open Classical

variable {g : Gh} {n : Nat} {h : Heap} {known : Addr → Prop} {M : Nat → Stat} {val : Nat → Vals}

/-! ## Writes to an object that the running frame does not have to itself -/

section storeK
variable {X : Addr → Prop} {o : Addr} {ext : Prop} {Mt : Stat} {vt : Vals} {E' : Site → Prop}

noncomputable abbrev attTo (g : Gh) (X : Addr → Prop) (o : Addr) (ext : Prop) : Gh :=
  attach g X (g.δ o) (fun j => g.K j o ∨ ext) (fun j => g.T j o) (fun j i => g.A j i o)

theorem AttOK.back {Hn} (a : AttOK g n h Hn E' X (g.δ o) (fun j => g.K j o ∨ ext) (fun j i => g.A j i o))
    (ko : g.K n o) {j E H S} (hj : j ≤ n) (hd : g.δ o ≤ j)
    (c : Cov (attTo g X o ext) j E H S o) : Cov g j E H S o := by
  have dd : (attTo g X o ext).δ o = g.δ o := by simp only [attach]; split <;> omega
  have kk : ∀ j', j' ≤ n → g.δ o ≤ j' → (attTo g X o ext).K j' o → g.K j' o := by
    intro j' hj' hd' k
    by_cases e : j' = n
    · subst e; exact ko
    · exact a.K (by omega) hd' k
  refine ⟨?_, fun k => ?_⟩
  · have := c.1; rw [attach_T hd] at this
    exact this.imp id (kk j hj hd)
  · obtain ⟨t, x, y, z⟩ := c.2 (.inl k)
    refine ⟨t, x, y, z.imp (fun ⟨w, e⟩ => ⟨fun j' hj' d => 
      kk j' (by omega) d (w j' hj' (by rw [dd]; exact d)), e⟩) ?_⟩
    · rintro ⟨i, p, q⟩; exact ⟨i, p, q.elim id (fun q => q.2.2)⟩

theorem storeK {f rs} (L : Low g n h known M val) (F : 0 < n → FInv g n h Mt vt)
    (ko : g.K n o) (rx : ∀ r, r ∈ rs → X r) (hE : ∀ t, Mt.E t → E' t)
    (a : AttOK g n h Mt.H E' X (g.δ o) (fun j => g.K j o ∨ ext) (fun j i => g.A j i o))
    (hext : ext ∨ ∀ r, X r → g.δ r = n)
    (tg : ∀ j, 0 < j → j < n → g.δ o ≤ j → Target g j (M j) o ext)
    (tb : ∀ j, 0 < j → j < n → g.δ o ≤ j → ext → ¬ g.K j o → ∀ r, r ∈ rs → (h r).buf = true →
      (M j).B (g.T j o) 0) :
    ∃ g', Low g' n (h.write o f rs) known M val ∧
      (0 < n → FInv g' n (h.write o f rs) (Mt.setE E') vt) := by
  have G := L.glob
  have bd := G.bound
  have ol := G.live n (Nat.le_refl _) o ko
  have dn := G.vis n (Nat.le_refl _) o ko
  have xd : ∀ r, X r → (attTo g X o ext).δ r ≤ (attTo g X o ext).δ o := by
    intro r x; simp only [attach, x, if_true]; split <;> omega
  have dd : (attTo g X o ext).δ o = g.δ o := by simp only [attach]; split <;> omega
  have L' : Low (attTo g X o ext) n h known M val := by
    refine a.low' L ?_ ?_
    · intro h0 i r x _ ha
      have k := L.link0 h0 i o ha
      have := G.vis 0 (Nat.zero_le _) o k
      exact .inr ⟨x, this, .inl k⟩
    · intro j h0 hj i r x _ ha
      obtain ⟨_, q, c⟩ := L.link j h0 hj i o ha
      exact ⟨q, a.transfer G (fun _ => rfl) hext (by omega) (tg j h0 hj q) q (by omega)
        (fun _ => (M j).closedP i) (fun _ => id) x c⟩
  refine ⟨attTo g X o ext, L'.write a.xc a.xl xd rx ?_ ?_, fun h0 => ?_⟩
  · intro j hj k r x
    have d := L'.glob.vis j hj o k
    rw [dd] at d
    refine .inr ⟨x, d, ?_⟩
    rcases k with k | ⟨_, _, k⟩
    · exact .inl k
    · exact k
  · intro j h0 hj
    refine ⟨?_, ?_⟩
    · intro d S hS c r x
      rw [dd] at d
      exact a.transfer G (fun _ => rfl) hext (by omega) (tg j h0 hj d) d (by omega)
        (fun _ => hS) (fun _ => id) x (a.back ko (by omega) d c)
    · intro b _ h2 h3 h4 ho r hr hf
      obtain ⟨_, d, t, t0, ke⟩ := (L.frame j h0 hj).own b h2 o ho
      have nk : ¬ g.K j o := fun k => h3 (ke k)
      by_cases e : ext
      · exact absurd (t ▸ tb j h0 hj d e nk r hr hf) h4
      · have c := a.transfer (S := fun t => t = b) (E := (M j).E) G (fun _ => rfl) hext (by omega)
          (tg j h0 hj d) d (by omega) (fun x => absurd x e) (fun _ => id) (rx r hr)
          ⟨.inl ⟨by rw [t]; exact t0, t⟩, fun k => absurd k nk⟩
        exact ⟨c.1.imp (fun x => ⟨x.1, .inl x.2⟩) id,
          fun k => let ⟨t, x, y, _⟩ := c.2 k; ⟨t, .inl x, y⟩⟩
  · refine (a.finv_top h0 hE (F h0) bd).write a.xc a.xl xd rx ⟨?_, ?_⟩
    · intro d S hS c r x
      rw [dd] at d
      exact a.transfer (M := Mt.setE E') G (fun _ => rfl) hext (Nat.le_refl _)
        ⟨.inl ko⟩ d (fun _ => ko) (fun _ => hS) (fun _ => id) x
        (a.back ko (Nat.le_refl _) d c)
    · intro b _ h2 h3 h4 ho r hr hf
      exact absurd (hE _ (((F h0).own b h2 o ho).2.2.2.2 ko)) h3

end storeK

/-- Follow an object that the running frame got from its callers down the stack, to the frame that has it
to itself, if any. `Fl j i` is a property of argument `i` of frame `j` that every call must pass on, and
`Q j` what it implies for the sites of frame `j`. -/
theorem Low.chain {o : Addr} {Fl : Nat → Nat → Prop} {Q : Nat → Site → Prop}
    (L : Low g n h known M val)
    (st : ∀ j, 0 < j → j < n → ∀ i, Fl (j + 1) i → ∀ t, (M j).P i t →
      ((M j).E t → ∀ i', (M j).H t i' → Fl j i') ∧ (t ≠ 0 → Q j t))
    (top : W g n o ∨ ∃ i, g.A n i o ∧ Fl n i) :
    (∀ j, 0 < j → j < n → g.δ o ≤ j → g.K j o ∨ (g.T j o ≠ 0 ∧ g.δ o = j ∧ Q j (g.T j o))) ∧
    (0 < n → g.δ o = 0 → g.K 0 o) := by
  have key : ∀ k m, m + k = n → 0 < m → g.δ o < m → W g m o ∨ ∃ i, g.A m i o ∧ Fl m i := by
    intro k
    induction k with
    | zero => intro m e _ _; have : m = n := by omega
              subst this; exact top
    | succ k ih =>
      intro m e h0 d
      rcases ih (m + 1) (by omega) (by omega) (by omega) with w | ⟨i, a, f⟩
      · exact .inl (fun j' hj' => w j' (by omega))
      · obtain ⟨_, _, c⟩ := L.link m h0 (by omega) i o a
        have k : g.K m o := c.1.elim (fun x => L.glob.loc m h0 (by omega) o x.1 d) id
        obtain ⟨t, x, y, z⟩ := c.2 k
        rcases z with z | ⟨i', p, q⟩
        · exact .inl z.1
        · exact .inr ⟨i', q, (st m h0 (by omega) i f t x).1 y i' p⟩
  refine ⟨fun j h0 hj d => ?_, fun h0 d => ?_⟩
  · rcases key (n - (j + 1)) (j + 1) (by omega) (by omega) (by omega) with w | ⟨i, a, f⟩
    · exact .inl (w j (by omega) d)
    · obtain ⟨_, _, c⟩ := L.link j h0 hj i o a
      by_cases k : g.K j o
      · exact .inl k
      · have t := c.1.resolve_right k
        refine .inr ⟨t.1, ?_, (st j h0 hj i f _ t.2).2 t.1⟩
        by_cases l : g.δ o < j
        · exact absurd (L.glob.loc j h0 (by omega) o t.1 l) k
        · omega
  · rcases key (n - 1) 1 (by omega) (by omega) (by omega) with w | ⟨i, a, _⟩
    · exact w 0 (by omega) (by omega)
    · exact L.link0 h0 i o a

/-! ## Calls -/

/-- Ghost state on entry of a new frame `n+1` whose argument `i` has the graph `X i`. -/
noncomputable def pushGh (g : Gh) (n : Nat) (X : Nat → Addr → Prop) : Gh where
  K j r := if j = n + 1 then g.K n r ∨ ∃ i, X i r else g.K j r
  T j r := if j = n + 1 then 0 else g.T j r
  A j i r := if j = n + 1 then X i r else g.A j i r
  δ := g.δ

section push
variable {X : Nat → Addr → Prop}

theorem push_cov {j E H S r} (hj : j ≤ n) (c : Cov g j E H S r) : Cov (pushGh g n X) j E H S r :=
  Cov.congr (g := g) (fun j' hj' => by simp only [pushGh]; rw [if_neg (by omega)])
    (by simp only [pushGh]; rw [if_neg (by omega)])
    (fun i a => by simp only [pushGh]; rw [if_neg (by omega)]; exact a) rfl c

theorem push_K {j r} (hj : j ≤ n) : (pushGh g n X).K j r ↔ g.K j r := by
  simp only [pushGh]; rw [if_neg (by omega)]

theorem push_T {j r} (hj : j ≤ n) : (pushGh g n X).T j r = g.T j r := by
  simp only [pushGh]; rw [if_neg (by omega)]

theorem FInv.push {j M val} (hj : j ≤ n) (F : FInv g j h M val) : FInv (pushGh g n X) j h M val where
  vals v hv r hr := let ⟨x, y, z⟩ := F.vals v hv r hr; ⟨x, y, push_cov hj z⟩
  own a ha r hr := by rw [push_T hj, push_K hj]; exact F.own a ha r hr
  deep a h1 h2 h3 h4 o ho r he hf := by
    obtain ⟨x, y⟩ := F.deep a h1 h2 h3 h4 o ho r he hf
    unfold Cov0; rw [push_T hj, push_K hj]; exact ⟨x, y⟩

theorem Low.push (L : Low g n h known M val) (F : 0 < n → FInv g n h (M n) (val n))
    (xc : ∀ i r r', X i r → Edge h r r' → X i r') (xl : ∀ i r, X i r → Live h r)
    (xd : ∀ i r, X i r → g.δ r ≤ n) (x0 : n = 0 → ∀ i r, X i r → g.K 0 r)
    (xp : 0 < n → ∀ i r, X i r → Cov g n (M n).E (M n).H ((M n).P i) r) :
    Low (pushGh g n X) (n + 1) h known M val where
  glob := by
    have G := L.glob
    have top : ∀ {r}, (pushGh g n X).K (n + 1) r ↔ (g.K n r ∨ ∃ i, X i r) := by simp [pushGh]
    have cs : ∀ {j}, j ≤ n + 1 → j ≤ n ∨ j = n + 1 := by omega
    refine ⟨G.edge, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r k; rw [push_K (Nat.zero_le _)]; exact G.world r k
    · intro j hj r k
      rw [push_K (Nat.zero_le _)] at k
      rcases cs hj with hj | hj
      · rw [push_K hj]; exact G.k0 j hj r k
      · subst hj; exact top.2 (.inl (G.k0 n (Nat.le_refl _) r k))
    · intro j hj r r' k e
      rcases cs hj with hj | hj
      · rw [push_K hj] at k ⊢; exact G.closed j hj r r' k e
      · subst hj
        exact top.2 ((top.1 k).imp (fun k => G.closed n (Nat.le_refl _) r r' k e)
          (fun ⟨i, x⟩ => ⟨i, xc i r r' x e⟩))
    · intro j hj r k
      rcases cs hj with hj | hj
      · rw [push_K hj] at k; exact G.live j hj r k
      · subst hj; exact (top.1 k).elim (G.live n (Nat.le_refl _) r) (fun ⟨i, x⟩ => xl i r x)
    · intro j hj r k
      rcases cs hj with hj | hj
      · rw [push_K hj] at k; exact G.vis j hj r k
      · subst hj
        exact (top.1 k).elim (fun k => Nat.le_succ_of_le (G.vis n (Nat.le_refl _) r k))
          (fun ⟨i, x⟩ => Nat.le_succ_of_le (xd i r x))
    · intro j h0 hj r t d
      rcases cs hj with hj | hj
      · rw [push_T hj] at t; rw [push_K hj]; exact G.loc j h0 hj r t d
      · subst hj; simp [pushGh] at t
  frame j h0 hj := by
    by_cases e : j = n
    · subst e; exact (F h0).push (Nat.le_refl _)
    · exact (L.frame j h0 (by omega)).push (by omega)
  link0 _ i r a := by
    rw [push_K (Nat.zero_le _)]
    by_cases e : n = 0
    · subst e; simp only [pushGh, Nat.zero_add, if_true] at a; exact x0 rfl i r a
    · simp only [pushGh] at a; rw [if_neg (by omega)] at a; exact L.link0 (by omega) i r a
  link j h0 hj i r a := by
    by_cases e : j = n
    · subst e; simp only [pushGh, if_true] at a
      exact ⟨(xl i r a).alloc, xd i r a, push_cov (Nat.le_refl _) (xp h0 i r a)⟩
    · simp only [pushGh] at a; rw [if_neg (by omega)] at a
      obtain ⟨p, q, c⟩ := L.link j h0 (by omega) i r a
      exact ⟨p, q, push_cov (by omega) c⟩

/-- The new frame. Each value is (part of) argument `i`, whose loans are either external, and then the
caller has let it escape, or the pseudo-site of argument `i`. -/
theorem FInv.enter {Mt : Stat} {vt : Vals} (xl : ∀ i r, X i r → Live h r)
    (xd : ∀ i r, X i r → g.δ r ≤ n) (hO : ∀ a, ¬ Mt.O a)
    (hv : ∀ v, Mt.V v → ∀ r, Reach h (· ∈ vt v) r → ∃ i, X i r ∧ ∃ t, Mt.L v t ∧ Mt.E t ∧
      (((∀ i, ¬ Mt.H t i) ∧ ∀ j, j ≤ n → g.δ r ≤ j → g.K j r) ∨ Mt.H t i)) :
    FInv (pushGh g n X) (n + 1) h Mt vt where
  vals v hv' r hr := by
    obtain ⟨i, x, t, lt, et, hh⟩ := hv v hv' r hr
    refine ⟨xl i r x, Nat.le_succ_of_le (xd i r x), .inr ?_, fun _ => ⟨t, lt, et, ?_⟩⟩
    · simp only [pushGh, if_true]; exact .inr ⟨i, x⟩
    · rcases hh with ⟨h1, h2⟩ | hh
      · refine .inl ⟨fun j hj d => ?_, h1⟩
        rw [push_K (by omega)]; exact h2 j (by omega) d
      · exact .inr ⟨i, hh, by simp only [pushGh, if_true]; exact x⟩
  own a ha := absurd ha (hO a)
  deep a _ ha := absurd ha (hO a)
end push

/-! ## Returns -/

/-- The private objects of frame `k+1` among `X` become private objects of frame `k`, site `d`. -/
noncomputable def adopt (g : Gh) (k : Nat) (X : Addr → Prop) (d : Site) : Gh where
  K := g.K
  T j r := if X r ∧ g.δ r = k + 1 ∧ j = k then d else g.T j r
  A := g.A
  δ r := if X r ∧ g.δ r = k + 1 then k else g.δ r

section adopt
variable {k : Nat} {X : Addr → Prop} {d : Site}

theorem adopt_δ {r} (hd : g.δ r ≤ k) : (adopt g k X d).δ r = g.δ r := by
  simp only [adopt]; rw [if_neg (by omega)]

theorem adopt_T {j r} (hd : g.δ r ≤ k) : (adopt g k X d).T j r = g.T j r := by
  simp only [adopt]; rw [if_neg (by omega)]

theorem adopt_cov {j E H S r} (hd : g.δ r ≤ k) (c : Cov g j E H S r) : Cov (adopt g k X d) j E H S r :=
  Cov.congr (g := g) (fun _ _ => Iff.rfl) (adopt_T hd) (fun _ => id) (adopt_δ hd) c

theorem FInv.adopt {j M val} (hj : j ≤ k) (F : FInv g j h M val)
    (bd : ∀ r r', Live h r → Edge h r r' → g.δ r' ≤ g.δ r) : FInv (adopt g k X d) j h M val where
  vals v hv r hr := by
    obtain ⟨x, y, z⟩ := F.vals v hv r hr
    rw [adopt_δ (by omega)]; exact ⟨x, y, adopt_cov (by omega) z⟩
  own a ha r hr := by
    obtain ⟨x, y, z⟩ := F.own a ha r hr
    rw [adopt_δ (by omega), adopt_T (by omega)]; exact ⟨x, y, z⟩
  deep a h1 h2 h3 h4 o ho r he hf := by
    obtain ⟨x, y⟩ := F.deep a h1 h2 h3 h4 o ho r he hf
    have oo := F.own a h2 o ho
    have := bd o r oo.1 he
    unfold Cov0; rw [adopt_T (by omega)]; exact ⟨x, y⟩

theorem Low.adopt (L : Low g (k + 1) h known M val) (xc : ∀ r r', X r → Edge h r r' → X r') :
    Low (adopt g k X d) k h known M val where
  glob := by
    have G := L.glob
    refine ⟨?_, G.world, fun j hj => G.k0 j (by omega), fun j hj => G.closed j (by omega),
      fun j hj => G.live j (by omega), ?_, ?_⟩
    · intro r r' a e
      obtain ⟨p, q⟩ := G.edge r r' a e
      refine ⟨p, ?_⟩
      have := xc r r'
      simp only [Borrowck.adopt]
      by_cases x : X r
      · simp only [x, this x e, true_and]; split <;> split <;> omega
      · simp only [x, false_and, if_false]; split <;> omega
    · intro j hj r x
      have := G.vis j (by omega) r x
      rw [adopt_δ (by omega)]; exact this
    · intro j h0 hj r t dd
      by_cases x : X r ∧ g.δ r = k + 1
      · simp only [Borrowck.adopt, x, and_self, if_true] at dd; omega
      · refine G.loc j h0 (by omega) r ?_ ?_
        · simpa only [Borrowck.adopt, x, ← and_assoc, false_and, if_false] using t
        · simpa only [Borrowck.adopt, x, if_false] using dd
  frame j h0 hj := (L.frame j h0 (by omega)).adopt (by omega) L.glob.bound
  link0 h0 := L.link0 (by omega)
  link j h0 hj i r a := by
    obtain ⟨p, q, c⟩ := L.link j h0 (by omega) i r a
    rw [adopt_δ (by omega)]; exact ⟨p, q, adopt_cov (by omega) c⟩

end adopt

/-! ## Forgetting frames -/

/-- The frames `b+1..n-1` are gone; frame `n` takes the place of frame `b+1`. The world is what is directly above
frame `b`, and it learns about `X`. -/
noncomputable def reb (g : Gh) (b n : Nat) (X : Addr → Prop) : Gh where
  K j r := (if j = b + 1 then g.K n r else g.K j r) ∨ X r
  T j r := if j = b + 1 then g.T n r else g.T j r
  A j i r := if j = b + 1 then g.A n i r ∧ X r else g.A j i r
  δ r := if X r then 0 else min (g.δ r) (b + 1)

section reb
variable {b : Nat} {X : Addr → Prop}

theorem reb_K {j r} (hj : j ≤ b) : (reb g b n X).K j r ↔ (g.K j r ∨ X r) := by
  simp only [reb]; rw [if_neg (by omega)]

theorem reb_T {j r} (hj : j ≤ b) : (reb g b n X).T j r = g.T j r := by
  simp only [reb]; rw [if_neg (by omega)]

theorem reb_δ {r} : (reb g b n X).δ r ≤ g.δ r := by simp only [reb]; split <;> omega

/-- Frames up to `b` could see parts of `X` only if they knew that the world can. -/
def XK (g : Gh) (b : Nat) (X : Addr → Prop) : Prop := ∀ r, X r → ∀ j, j ≤ b → g.δ r ≤ j → g.K j r

theorem reb_K' (xk : XK g b X) {j r} (hj : j ≤ b) (d : g.δ r ≤ j) : (reb g b n X).K j r ↔ g.K j r :=
  (reb_K hj).trans ⟨fun k => k.elim id (fun x => xk r x j hj d), .inl⟩

theorem reb_cov (xk : XK g b X) {j E H S r} (hj : j ≤ b) (d : g.δ r ≤ j) (c : Cov g j E H S r) :
    Cov (reb g b n X) j E H S r := by
  refine ⟨by rw [reb_T hj, reb_K' xk hj d]; exact c.1, fun k => ?_⟩
  obtain ⟨t, x, y, z⟩ := c.2 ((reb_K' xk hj d).1 k)
  refine ⟨t, x, y, z.imp (fun ⟨w, e⟩ => ⟨fun j' hj' d' => ?_, e⟩) (fun ⟨i, p, q⟩ => ⟨i, p, ?_⟩)⟩
  · refine (reb_K (by omega)).2 ?_
    by_cases x : X r
    · exact .inr x
    · refine .inl (w j' hj' ?_)
      simp only [reb, x, if_false] at d'; omega
  · simp only [reb]; rw [if_neg (by omega)]; exact q

theorem FInv.reb (xk : XK g b X) {j M val} (hj : j ≤ b) (F : FInv g j h M val)
    (bd : ∀ r r', Live h r → Edge h r r' → g.δ r' ≤ g.δ r) : FInv (reb g b n X) j h M val where
  vals v hv r hr := by
    obtain ⟨x, y, z⟩ := F.vals v hv r hr
    exact ⟨x, Nat.le_trans reb_δ y, reb_cov xk hj y z⟩
  own a ha r hr := by
    obtain ⟨x, y, z⟩ := F.own a ha r hr
    rw [reb_T hj, reb_K' xk hj y]; exact ⟨x, Nat.le_trans reb_δ y, z⟩
  deep a h1 h2 h3 h4 o ho r he hf := by
    obtain ⟨x, y⟩ := F.deep a h1 h2 h3 h4 o ho r he hf
    have oo := F.own a h2 o ho
    unfold Cov0; rw [reb_T hj, reb_K' xk hj (Nat.le_trans (bd o r oo.1 he) oo.2.1)]; exact ⟨x, y⟩

theorem Low.reb (L : Low g n h known M val) (hb : b < n) (xk : XK g b X)
    (xc : ∀ r r', X r → Edge h r r' → X r') (xl : ∀ r, X r → Live h r)
    {known' : Addr → Prop} (hk : ∀ r, known' r → known r ∨ X r)
    (lb : 0 < b → ∀ i, (M b).P i 0 ∧ (M b).E 0 ∧ ∀ i', ¬ (M b).H 0 i') :
    Low (reb g b n X) (b + 1) h known' M val where
  glob := by
    have G := L.glob
    have cs : ∀ {j}, j ≤ b + 1 → j ≤ b ∨ j = b + 1 := by omega
    have top : ∀ {r}, (Borrowck.reb g b n X).K (b + 1) r ↔ (g.K n r ∨ X r) := by simp [Borrowck.reb]
    refine ⟨?_, fun r k => (reb_K (Nat.zero_le _)).2 ((hk r k).imp (G.world r) id), ?_, ?_, ?_, ?_, ?_⟩
    · intro r r' a e
      obtain ⟨p, q⟩ := G.edge r r' a e
      refine ⟨p, ?_⟩
      have := xc r r'
      simp only [Borrowck.reb]
      by_cases x : X r
      · simp [x, this x e]
      · simp only [x, if_false]; split <;> omega
    · intro j hj r k
      have k := (reb_K (Nat.zero_le _)).1 k
      rcases cs hj with hj | hj
      · exact (reb_K hj).2 (k.imp (G.k0 j (by omega) r) id)
      · subst hj; exact top.2 (k.imp (G.k0 n (Nat.le_refl _) r) id)
    · intro j hj r r' k e
      rcases cs hj with hj | hj
      · exact (reb_K hj).2 (((reb_K hj).1 k).imp (fun k => G.closed j (by omega) r r' k e) (fun x => xc r r' x e))
      · subst hj; exact top.2 ((top.1 k).imp (fun k => G.closed n (Nat.le_refl _) r r' k e) (fun x => xc r r' x e))
    · intro j hj r k
      rcases cs hj with hj | hj
      · exact ((reb_K hj).1 k).elim (G.live j (by omega) r) (xl r)
      · subst hj; exact (top.1 k).elim (G.live n (Nat.le_refl _) r) (xl r)
    · intro j hj r k
      by_cases x : X r
      · simp only [Borrowck.reb, x, if_true]; omega
      · rcases cs hj with hj | hj
        · exact Nat.le_trans reb_δ (G.vis j (by omega) r (((reb_K hj).1 k).resolve_right x))
        · subst hj; simp only [Borrowck.reb, x, if_false]; omega
    · intro j h0 hj r t d
      by_cases x : X r
      · exact .inr x
      · simp only [Borrowck.reb, x, if_false] at d
        rcases cs hj with hj | hj
        · rw [reb_T hj] at t
          exact (reb_K hj).2 (.inl (G.loc j h0 (by omega) r t (by omega)))
        · subst hj
          have t : g.T n r ≠ 0 := by simpa [Borrowck.reb] using t
          exact top.2 (.inl (G.loc n (by omega) (Nat.le_refl _) r t (by omega)))
  frame j h0 hj := (L.frame j h0 (by omega)).reb xk (by omega) L.glob.bound
  link0 _ i r a := by
    refine (reb_K (Nat.zero_le _)).2 ?_
    by_cases e : b = 0
    · subst e; simp only [Borrowck.reb, Nat.zero_add, if_true] at a; exact .inr a.2
    · simp only [Borrowck.reb] at a; rw [if_neg (by omega)] at a; exact .inl (L.link0 (by omega) i r a)
  link j h0 hj i r a := by
    by_cases e : j = b
    · subst e
      simp only [Borrowck.reb, if_true] at a
      obtain ⟨p, q, z⟩ := lb h0 i
      have k : ∀ j', j' ≤ j → (Borrowck.reb g j n X).K j' r := fun j' hj' => (reb_K hj').2 (.inr a.2)
      refine ⟨(xl r a.2).alloc, by simp only [Borrowck.reb, a.2, if_true]; omega, .inr (k j (Nat.le_refl _)),
        fun _ => ⟨0, p, q, .inl ⟨fun j' hj' _ => k j' (by omega), z⟩⟩⟩
    · simp only [Borrowck.reb] at a; rw [if_neg (by omega)] at a
      obtain ⟨p, q, c⟩ := L.link j h0 (by omega) i r a
      exact ⟨p, Nat.le_trans reb_δ q, reb_cov xk (by omega) q c⟩

/-- Frame `n` in its new place, if the world knows exactly what the frame knew that it can. -/
theorem FInv.rebTop {M val} (F : FInv g n h M val) (xn : ∀ r, X r → g.K n r)
    (xr : ∀ v, M.V v → ∀ r, Reach h (· ∈ val v) r → g.K n r → X r) :
    FInv (Borrowck.reb g b n X) (b + 1) h M val := by
  have hK : ∀ {r}, (Borrowck.reb g b n X).K (b + 1) r ↔ g.K n r := by
    intro r; simp only [Borrowck.reb, if_true]; exact ⟨fun k => k.elim id (xn r), .inl⟩
  have hT : ∀ {r}, (Borrowck.reb g b n X).T (b + 1) r = g.T n r := by intro r; simp [Borrowck.reb]
  have hd : ∀ {r}, (Borrowck.reb g b n X).δ r ≤ b + 1 := by
    intro r; simp only [Borrowck.reb]; split <;> omega
  refine ⟨fun v hv r hr => ?_, fun a ha r hr => ?_, fun a h1 h2 h3 h4 o ho r he hf => ?_⟩
  · obtain ⟨x, _, c⟩ := F.vals v hv r hr
    refine ⟨x, hd, by rw [hT, hK]; exact c.1, fun k => ?_⟩
    have k := hK.1 k
    have xx := xr v hv r hr k
    obtain ⟨t, p, q, z⟩ := c.2 k
    refine ⟨t, p, q, z.imp (fun z => ⟨fun j' _ _ => .inr xx, z.2⟩) (fun ⟨i, p, q⟩ => ⟨i, p, ?_⟩)⟩
    simp only [Borrowck.reb, if_true]; exact ⟨q, xx⟩
  · obtain ⟨x, _, c⟩ := F.own a ha r hr
    rw [hT, hK]; exact ⟨x, hd, c⟩
  · unfold Cov0; rw [hT, hK]; exact F.deep a h1 h2 h3 h4 o ho r he hf

theorem Low.trunc (L : Low g n h known M val) {m} (hm : m ≤ n) : Low g m h known M val where
  glob :=
    let G := L.glob
    ⟨G.edge, G.world, fun j hj => G.k0 j (by omega), fun j hj => G.closed j (by omega),
      fun j hj => G.live j (by omega), fun j hj => G.vis j (by omega), fun j h0 hj => G.loc j h0 (by omega)⟩
  frame j h0 hj := L.frame j h0 (by omega)
  link0 h0 := L.link0 (by omega)
  link j h0 hj := L.link j h0 (by omega)

/-- What frame `b` was given back by the world, or gave to it, the world knows. So if `b` called the world, then
frames above it can only have parts of `b`'s data that everybody below knows to be external. -/
theorem Low.below (L : Low g n h known M val) {b : Nat}
    (lb : 0 < b → ∀ i t, (M b).P i t → t = 0 ∧ ∀ i', ¬ (M b).H t i') :
    ∀ k m, m = b + 1 + k → m ≤ n → ∀ i r, g.A m i r → g.δ r ≤ b → ∀ j, j ≤ b → g.δ r ≤ j → g.K j r := by
  intro k
  induction k with
  | zero =>
    intro m e hm i r a d j hj dj
    subst e
    rcases Nat.eq_zero_or_pos b with z | z
    · subst z
      have : j = 0 := by omega
      subst this; exact L.link0 (by omega) i r a
    · obtain ⟨_, _, c⟩ := L.link b z (by omega) i r a
      have kb : g.K b r := c.1.resolve_left (fun x => x.1 (lb z i _ x.2).1)
      obtain ⟨t, p, _, w⟩ := c.2 kb
      rcases w with w | ⟨i', p', _⟩
      · by_cases e : j = b
        · subst e; exact kb
        · exact w.1 j (by omega) dj
      · exact absurd p' ((lb z i t p).2 i')
  | succ k ih =>
    intro m e hm i r a d j hj dj
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨_, _, c⟩ := L.link m (by omega) (by omega) i r a
    have km : g.K m r := c.1.elim (fun x => L.glob.loc m (by omega) (by omega) r x.1 (by omega)) id
    obtain ⟨t, _, _, w⟩ := c.2 km
    rcases w with w | ⟨i', _, a'⟩
    · exact w.1 j (by omega) dj
    · exact ih m (by omega) (by omega) i' r a' d j hj dj

theorem Low.below' (L : Low g n h known M val) {b : Nat} (hb : b < n)
    (lb : 0 < b → ∀ i t, (M b).P i t → t = 0 ∧ ∀ i', ¬ (M b).H t i')
    {E H S r} (c : Cov g n E H S r) (d : g.δ r ≤ n) : ∀ j, j ≤ b → g.δ r ≤ j → g.K j r := by
  intro j hj dj
  have k : g.K n r := Classical.byContradiction fun nk => by
    have := (L.glob.top (by omega) c d nk).2.2; omega
  obtain ⟨t, _, _, w⟩ := c.2 k
  rcases w with w | ⟨i, _, a⟩
  · exact w.1 j (by omega) dj
  · exact L.below lb (n - (b + 1)) n (by omega) (Nat.le_refl _) i r a (by omega) j hj dj

end reb

end Borrowck

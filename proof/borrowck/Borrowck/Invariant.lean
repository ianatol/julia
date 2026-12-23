import Borrowck.Semantics
/-!
# The invariant and its preservation by elementary state changes

Everything here is about abstract sets (predicates); the executable checker appears in `Checker`.

Level `0` is the world, levels `1..n` are the frames of the stack. Ghost state:

* `δ r`: the lowest level that can see object `r`. References never lead from a level to a higher one.
* `K j r`: at level `j`, object `r` is not (any more) a private object of the frame: it came from an
  argument or the world, or may have escaped.
* `T j r`: the site of frame `j` that accounts for `r`, if any (else `0`). Objects that a callee creates
  and hangs into a private object of the caller are accounted to the site of that object.
* `A j i r`: `r` belongs to the graph of argument `i` of frame `j`.
-/
namespace Borrowck
open Classical

structure Gh where
  K : Nat → Addr → Prop
  T : Nat → Addr → Site
  A : Nat → Nat → Addr → Prop
  δ : Addr → Nat

/-- Static facts about a frame, at its current program point. -/
structure Stat where
  /-- loans, contents, buffers, and the arguments a site may have been stored into -/
  L : Var → Site → Prop
  C : Site → Site → Prop
  B : Site → Site → Prop
  H : Site → Nat → Prop
  /-- escaped, live, owned, intact for a deep drop -/
  E : Site → Prop
  V : Var → Prop
  O : Site → Prop
  D : Site → Prop
  /-- loans of the arguments of the pending call -/
  P : Nat → Site → Prop
  closed : ∀ v a b, L v a → C a b → L v b
  closedP : ∀ v a b, P v a → C a b → P v b

/-- Known to every lower level that can see it. -/
def W (g : Gh) (j : Nat) (r : Addr) : Prop := ∀ j', j' < j → g.δ r ≤ j' → g.K j' r

def Home (g : Gh) (j : Nat) (H : Site → Nat → Prop) (t : Site) (r : Addr) : Prop :=
  (W g j r ∧ ∀ i, ¬ H t i) ∨ ∃ i, H t i ∧ g.A j i r

/-- Object `r` is accounted for by the loan set `S` of frame `j`. -/
def Cov (g : Gh) (j : Nat) (E : Site → Prop) (H : Site → Nat → Prop) (S : Site → Prop) (r : Addr) : Prop :=
  ((g.T j r ≠ 0 ∧ S (g.T j r)) ∨ g.K j r) ∧ (g.K j r → ∃ t, S t ∧ E t ∧ Home g j H t r)

def Cov0 (g : Gh) (j : Nat) (E : Site → Prop) (S : Site → Prop) (r : Addr) : Prop :=
  ((g.T j r ≠ 0 ∧ S (g.T j r)) ∨ g.K j r) ∧ (g.K j r → ∃ t, S t ∧ E t)

/-- `{a} ∪ B(a)` -/
def BB (B : Site → Site → Prop) (a : Site) (t : Site) : Prop := t = a ∨ B a t

structure Glob (g : Gh) (n : Nat) (h : Heap) (known : Addr → Prop) : Prop where
  edge : ∀ r r', (h r).st ≠ .unalloc → Edge h r r' → (h r').st ≠ .unalloc ∧ g.δ r' ≤ g.δ r
  world : ∀ r, known r → g.K 0 r
  k0 : ∀ j, j ≤ n → ∀ r, g.K 0 r → g.K j r
  closed : ∀ j, j ≤ n → ∀ r r', g.K j r → Edge h r r' → g.K j r'
  live : ∀ j, j ≤ n → ∀ r, g.K j r → Live h r
  vis : ∀ j, j ≤ n → ∀ r, g.K j r → g.δ r ≤ j
  loc : ∀ j, 0 < j → j ≤ n → ∀ r, g.T j r ≠ 0 → g.δ r < j → g.K j r

structure FInv (g : Gh) (j : Nat) (h : Heap) (M : Stat) (val : Vals) : Prop where
  vals : ∀ v, M.V v → ∀ r, Reach h (· ∈ val v) r → Live h r ∧ g.δ r ≤ j ∧ Cov g j M.E M.H (M.L v) r
  own : ∀ a, M.O a → ∀ r, r ∈ val a →
    Live h r ∧ g.δ r ≤ j ∧ g.T j r = a ∧ a ≠ 0 ∧ (g.K j r → M.E a)
  deep : ∀ a, M.D a → M.O a → ¬ M.E a → ¬ M.B a 0 → ∀ o, o ∈ val a → ∀ r, Edge h o r →
    (h r).buf = true → Live h r ∧ Cov0 g j M.E (BB M.B a) r

/-- Between a suspended frame `j` and the graphs of the arguments of the frame above it. -/
def Link (g : Gh) (j : Nat) (h : Heap) (M : Stat) : Prop :=
  ∀ i r, g.A (j + 1) i r → (h r).st ≠ .unalloc ∧ g.δ r ≤ j ∧ Cov g j M.E M.H (M.P i) r

/-- Everything except the running frame `n`. -/
structure Low (g : Gh) (n : Nat) (h : Heap) (known : Addr → Prop) (M : Nat → Stat) (val : Nat → Vals) :
    Prop where
  glob : Glob g n h known
  frame : ∀ j, 0 < j → j < n → FInv g j h (M j) (val j)
  link0 : 0 < n → ∀ i r, g.A 1 i r → g.K 0 r
  link : ∀ j, 0 < j → j < n → Link g j h (M j)

theorem Reach.mono {h : Heap} {S S' : Addr → Prop} (hs : ∀ r, S r → Reach h S' r) {r}
    (hr : Reach h S r) : Reach h S' r := by
  induction hr with
  | base h1 => exact hs _ h1
  | step _ he ih => exact ih.step he

theorem Reach.inside {h : Heap} {S K : Addr → Prop} (hc : ∀ r r', K r → Edge h r r' → K r')
    (hs : ∀ r, S r → K r) {r} (hr : Reach h S r) : K r := by
  induction hr with
  | base h1 => exact hs _ h1
  | step _ he ih => exact hc _ _ ih he

variable {g : Gh} {n : Nat} {h : Heap} {known : Addr → Prop} {M : Nat → Stat} {val : Nat → Vals}

theorem Glob.kr (G : Glob g n h known) {r} (hr : KR h known r) : g.K 0 r :=
  Reach.inside (G.closed 0 (Nat.zero_le _)) G.world hr

theorem Live.alloc {r} (l : Live h r) : (h r).st ≠ .unalloc := by unfold Live at l; simp [l]

theorem Cov.mono {j E H S E' S' r} (c : Cov g j E H S r) (hE : ∀ t, E t → E' t)
    (hS : ∀ t, S t → S' t) : Cov g j E' H S' r :=
  ⟨c.1.imp (fun x => ⟨x.1, hS _ x.2⟩) id,
   fun k => let ⟨t, a, b, c⟩ := c.2 k; ⟨t, hS _ a, hE _ b, c⟩⟩

/-- A private object. -/
theorem Glob.top (G : Glob g n h known) (hn : 0 < n) {E H S r} (c : Cov g n E H S r) (d : g.δ r ≤ n)
    (k : ¬ g.K n r) : g.T n r ≠ 0 ∧ S (g.T n r) ∧ g.δ r = n := by
  have t := c.1.resolve_right k
  refine ⟨t.1, t.2, ?_⟩
  by_cases l : g.δ r < n
  · exact absurd (G.loc n hn (Nat.le_refl _) r t.1 l) k
  · omega

/-! ## Making objects visible (escape, store into an argument, ...) -/

/-- The graph `X` becomes visible down to level `d0`, where `Kp j` says whether it is known at level `j`
and otherwise it is accounted to site `To j`. -/
noncomputable def attach (g : Gh) (X : Addr → Prop) (d0 : Nat) (Kp : Nat → Prop) (To : Nat → Site)
    (Ao : Nat → Nat → Prop) : Gh where
  K j r := g.K j r ∨ (X r ∧ d0 ≤ j ∧ Kp j)
  T j r := if X r ∧ j < g.δ r ∧ d0 ≤ j ∧ ¬ Kp j then To j else g.T j r
  A j i r := g.A j i r ∨ (X r ∧ d0 ≤ j ∧ Ao j i)
  δ r := if X r then min (g.δ r) d0 else g.δ r

structure AttOK (g : Gh) (n : Nat) (h : Heap) (H : Site → Nat → Prop) (E' : Site → Prop)
    (X : Addr → Prop) (d0 : Nat) (Kp : Nat → Prop) (Ao : Nat → Nat → Prop) : Prop where
  xc : ∀ r r', X r → Edge h r r' → X r'
  xl : ∀ r, X r → Live h r
  xd : ∀ r, X r → g.δ r ≤ n
  hc : ∀ j, j < n → ∀ r, X r → g.δ r ≤ j → g.K j r
  d0n : d0 ≤ n
  kn : Kp n
  low : ∀ j, j ≤ n → d0 < j → Kp j
  low0 : d0 = 0 → Kp 0
  hid : ¬ Kp d0 → ∀ r, X r → g.δ r = n ∧ ¬ g.K n r
  top : 0 < n → ∀ r, X r → ¬ g.K n r → g.T n r ≠ 0 ∧ E' (g.T n r) ∧
    (((∀ i, ¬ H (g.T n r) i) ∧ ∀ j, d0 ≤ j → j < n → Kp j) ∨ ∃ i, H (g.T n r) i ∧ Ao n i)

section attach
variable {X : Addr → Prop} {d0 : Nat} {Kp : Nat → Prop} {To : Nat → Site} {Ao : Nat → Nat → Prop}
  {E' : Site → Prop} {Hn : Site → Nat → Prop}

theorem AttOK.kp (a : AttOK g n h Hn E' X d0 Kp Ao) {j} (hj : j ≤ n) (hd : d0 ≤ j) (hr : ¬ Kp j) :
    j = d0 ∧ 0 < d0 := by
  have h1 : j = d0 := by
    by_cases e : d0 < j
    · exact absurd (a.low j hj e) hr
    · omega
  subst h1
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos j with e | e
  · subst e; exact absurd (a.low0 rfl) hr
  · exact e

theorem attach_δ (r) : (attach g X d0 Kp To Ao).δ r ≤ g.δ r := by
  simp only [attach]; split <;> omega

theorem AttOK.W (a : AttOK g n h Hn E' X d0 Kp Ao) {j} (hj : j ≤ n) {r} (k : g.K n r ∨ g.δ r < n)
    (w : W g j r) : W (attach g X d0 Kp To Ao) j r := by
  intro j' hj' hd
  by_cases x : X r
  · by_cases l : g.δ r ≤ j'
    · exact .inl (w j' hj' l)
    · have : d0 ≤ j' := by simp only [attach, x, if_true] at hd; omega
      refine .inr ⟨x, this, ?_⟩
      apply Classical.byContradiction
      intro nk
      obtain ⟨e, _⟩ := a.kp (by omega) this nk
      subst e
      have := a.hid nk r x
      rcases k with k | k
      · exact this.2 k
      · omega
  · simp only [attach, x, if_false] at hd
    exact .inl (w j' hj' hd)

theorem AttOK.home (a : AttOK g n h Hn E' X d0 Kp Ao) {j} (hj : j ≤ n) {H t r} (k : g.K n r ∨ g.δ r < n)
    (w : Home g j H t r) : Home (attach g X d0 Kp To Ao) j H t r :=
  w.imp (fun x => ⟨a.W hj k x.1, x.2⟩) (fun ⟨i, x, y⟩ => ⟨i, x, .inl y⟩)

theorem attach_T {j r} (d : g.δ r ≤ j) : (attach g X d0 Kp To Ao).T j r = g.T j r := by
  simp only [attach]; rw [if_neg]; omega

theorem AttOK.K (a : AttOK g n h Hn E' X d0 Kp Ao) {j} (hj : j < n) {r} (d : g.δ r ≤ j)
    (k : (attach g X d0 Kp To Ao).K j r) : g.K j r :=
  k.elim id (fun k => a.hc j hj r k.1 d)

/-- At lower levels nothing changes for what was visible. -/
theorem AttOK.cov_lt (a : AttOK g n h Hn E' X d0 Kp Ao) {j} (hj : j < n) {E H S r} (d : g.δ r ≤ j)
    (c : Cov g j E H S r) : Cov (attach g X d0 Kp To Ao) j E H S r := by
  refine ⟨?_, fun k => ?_⟩
  · rw [attach_T d]; exact c.1.imp id .inl
  · obtain ⟨t, x, y, z⟩ := c.2 (a.K hj d k)
    exact ⟨t, x, y, a.home (by omega) (.inr (by omega)) z⟩

theorem AttOK.cov_top (a : AttOK g n h Hn E' X d0 Kp Ao) (hn : 0 < n) {E S r}
    (hE : ∀ t, E t → E' t) (d : g.δ r ≤ n)
    (c : Cov g n E Hn S r) : Cov (attach g X d0 Kp To Ao) n E' Hn S r := by
  refine ⟨?_, fun k => ?_⟩
  · rw [attach_T d]; exact c.1.imp id .inl
  · by_cases o : g.K n r
    · obtain ⟨t, x, y, z⟩ := c.2 o
      exact ⟨t, x, hE _ y, a.home (Nat.le_refl _) (.inl o) z⟩
    · obtain ⟨x, _, kp⟩ := k.resolve_left o
      obtain ⟨_, e, hh⟩ := a.top hn r x o
      refine ⟨_, (c.1.resolve_right o).2, e, ?_⟩
      rcases hh with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
      · refine .inl ⟨fun j hj hd => ?_, h1⟩
        by_cases l : g.δ r ≤ j
        · exact .inl (a.hc j hj r x l)
        · have : d0 ≤ j := by simp only [attach, x, if_true] at hd; omega
          exact .inr ⟨x, this, h2 j this hj⟩
      · exact .inr ⟨i, h1, .inr ⟨x, a.d0n, h2⟩⟩

theorem AttOK.glob (a : AttOK g n h Hn E' X d0 Kp Ao) (G : Glob g n h known) :
    Glob (attach g X d0 Kp To Ao) n h known where
  edge r r' hr he := by
    obtain ⟨x, y⟩ := G.edge r r' hr he
    refine ⟨x, ?_⟩
    have := a.xc r r'
    simp only [attach]
    by_cases x : X r
    · simp only [x, this x he, if_true]; omega
    · simp only [x, if_false]; split <;> omega
  world r hr := .inl (G.world r hr)
  k0 j hj r k := by
    rcases k with k | ⟨x, y, z⟩
    · exact .inl (G.k0 j hj r k)
    · refine .inr ⟨x, by omega, ?_⟩
      by_cases e : j = 0
      · subst e; exact z
      · exact a.low j hj (by omega)
  closed j hj r r' k he := k.imp (fun k => G.closed j hj r r' k he) (fun k => ⟨a.xc r r' k.1 he, k.2⟩)
  live j hj r k := k.elim (G.live j hj r) (fun k => a.xl r k.1)
  vis j hj r k := by
    rcases k with k | ⟨x, y, _⟩
    · exact Nat.le_trans (attach_δ r) (G.vis j hj r k)
    · simp only [attach, x, if_true]; omega
  loc j h0 hj r t d := by
    by_cases x : X r
    · by_cases e : d0 ≤ j ∧ Kp j
      · exact .inr ⟨x, e⟩
      · have ht : ¬ (X r ∧ j < g.δ r ∧ d0 ≤ j ∧ ¬ Kp j) := by
          rintro ⟨_, h1, h2, h3⟩
          obtain ⟨e, _⟩ := a.kp hj h2 h3
          simp only [attach, x, if_true] at d; omega
        simp only [attach, ht, if_false] at t
        refine .inl (G.loc j h0 hj r t ?_)
        simp only [attach, x, if_true] at d
        by_cases h2 : d0 ≤ j
        · have h3 : ¬ Kp j := fun h => e ⟨h2, h⟩
          obtain ⟨e, _⟩ := a.kp hj h2 h3
          omega
        · omega
    · simp only [attach, x, if_false, false_and] at t d
      exact .inl (G.loc j h0 hj r t d)

theorem AttOK.finv_lt (a : AttOK g n h Hn E' X d0 Kp Ao) {j M val} (hj : j < n) 
    (F : FInv g j h M val) (hbd : ∀ r r', Live h r → Edge h r r' → g.δ r' ≤ g.δ r) :
    FInv (attach g X d0 Kp To Ao) j h M val where
  vals v hv r hr :=
    let ⟨x, y, z⟩ := F.vals v hv r hr
    ⟨x, Nat.le_trans (attach_δ r) y, a.cov_lt hj y z⟩
  own b hb r hr :=
    let ⟨x, y, z, w, u⟩ := F.own b hb r hr
    ⟨x, Nat.le_trans (attach_δ r) y, by rw [attach_T y]; exact z, w, fun k => u (a.K hj y k)⟩
  deep b hb hb1 hb2 hb3 o ho r he hf := by
    obtain ⟨x, y⟩ := F.deep b hb hb1 hb2 hb3 o ho r he hf
    have oo := F.own b hb1 o ho
    have d : g.δ r ≤ j := Nat.le_trans (hbd o r oo.1 he) oo.2.1
    refine ⟨x, ?_, fun k => y.2 (a.K hj d k)⟩
    rw [attach_T d]; exact y.1.imp id .inl

def Stat.setE (M : Stat) (E' : Site → Prop) : Stat := { M with E := E' }

theorem AttOK.finv_top (hn : 0 < n) {M val} (a : AttOK g n h M.H E' X d0 Kp Ao)
    (hE : ∀ t, M.E t → E' t)
    (F : FInv g n h M val) (hbd : ∀ r r', Live h r → Edge h r r' → g.δ r' ≤ g.δ r) :
    FInv (attach g X d0 Kp To Ao) n h (M.setE E') val where
  vals v hv r hr :=
    let ⟨x, y, z⟩ := F.vals v hv r hr
    ⟨x, Nat.le_trans (attach_δ r) y, a.cov_top hn hE y z⟩
  own b hb r hr := by
    obtain ⟨x, y, z, w, u⟩ := F.own b hb r hr
    refine ⟨x, Nat.le_trans (attach_δ r) y, by rw [attach_T y]; exact z, w, fun k => ?_⟩
    by_cases o : g.K n r
    · exact hE _ (u o)
    · exact z ▸ (a.top hn r (k.resolve_left o).1 o).2.1
  deep b hb hb1 hb2 hb3 o ho r he hf := by
    obtain ⟨x, y⟩ := F.deep b hb hb1 (fun e => hb2 (hE _ e)) hb3 o ho r he hf
    have oo := F.own b hb1 o ho
    have d : g.δ r ≤ n := Nat.le_trans (hbd o r oo.1 he) oo.2.1
    refine ⟨x, ?_, fun k => ?_⟩
    · rw [attach_T d]; exact y.1.imp id .inl
    · by_cases o : g.K n r
      · obtain ⟨t, x, y⟩ := y.2 o; exact ⟨t, x, hE _ y⟩
      · exact ⟨_, (y.1.resolve_right o).2, (a.top hn r (k.resolve_left o).1 o).2.1⟩

end attach

/-- The object written to, seen from level `j`. -/
structure Target (g : Gh) (j : Nat) (M : Stat) (o : Addr) (ext : Prop) : Prop where
  or : g.K j o ∨ (g.T j o ≠ 0 ∧ g.δ o = j ∧ (ext → M.C (g.T j o) 0 ∧ M.E 0 ∧ ∀ i, ¬ M.H 0 i))

/-- What accounts for the object written to accounts for what is written. -/
theorem AttOK.transfer {X To E' o ext Hn} {M : Stat} (G : Glob g n h known)
    (a : AttOK g n h Hn E' X (g.δ o) (fun j => g.K j o ∨ ext) (fun j i => g.A j i o))
    (hTo : ∀ j, To j = g.T j o)
    (hext : ext ∨ ∀ r, X r → g.δ r = n)
    {j} (hj : j ≤ n) (tg : Target g j M o ext) (hd : g.δ o ≤ j)
    (kn : j = n → g.K n o) {S} (hS : ext → ∀ t t', S t → M.C t t' → S t') {E}
    (hE : ∀ t, M.E t → E t) {r} (x : X r)
    (c : Cov g j E M.H S o) :
    Cov (attach g X (g.δ o) (fun j => g.K j o ∨ ext) To (fun j i => g.A j i o)) j E M.H S r := by
  have low : ∀ j', j' < j → g.K j' o ∨ ext → 
      (attach g X (g.δ o) (fun j => g.K j o ∨ ext) To (fun j i => g.A j i o)).δ r ≤ j' →
      g.δ o ≤ j' → (attach g X (g.δ o) (fun j => g.K j o ∨ ext) To (fun j i => g.A j i o)).K j' r :=
    fun j' _ k _ d => .inr ⟨x, d, k⟩
  have wr : (∀ j', j' < j → g.δ o ≤ j' → g.K j' o ∨ ext) → 
      Borrowck.W (attach g X (g.δ o) (fun j => g.K j o ∨ ext) To (fun j i => g.A j i o)) j r := by
    intro hk j' hj' d
    by_cases l : g.δ o ≤ j'
    · exact low j' hj' (hk j' hj' l) d l
    · refine .inl (a.hc j' (by omega) r x ?_)
      simp only [attach, x, if_true] at d; omega
  by_cases k : g.K j o
  · refine ⟨.inr (.inr ⟨x, hd, .inl k⟩), fun _ => ?_⟩
    obtain ⟨t, h1, h2, h3⟩ := c.2 k
    refine ⟨t, h1, h2, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨i, h3, h4⟩
    · exact .inl ⟨wr (fun j' hj' l => .inl (h3 j' hj' l)), h4⟩
    · exact .inr ⟨i, h3, .inr ⟨x, hd, h4⟩⟩
  · have t := c.1.resolve_right k
    obtain ⟨t0, dj, hx⟩ := tg.or.resolve_left k
    have jn : j < n := by
      rcases Nat.lt_or_ge j n with l | l
      · exact l
      · have : j = n := by omega
        subst this; exact absurd (kn rfl) k
    by_cases e : ext
    · obtain ⟨h1, h2, h3⟩ := hx e
      refine ⟨.inr (.inr ⟨x, hd, .inr e⟩), fun _ => ⟨0, hS e _ _ t.2 h1, hE _ h2, .inl ⟨wr (fun j' hj' l => by omega), h3⟩⟩⟩
    · have hh := hext.resolve_left e r x
      have cnd : X r ∧ j < g.δ r ∧ g.δ o ≤ j ∧ ¬ (g.K j o ∨ ext) :=
        ⟨x, by omega, hd, fun h => h.elim k e⟩
      refine ⟨.inl ?_, fun k' => ?_⟩
      · simp only [attach]; rw [if_pos cnd, hTo]; exact t
      · rcases k' with k' | ⟨_, _, k'⟩
        · have := G.vis j (by omega) r k'; omega
        · exact absurd k' cnd.2.2.2

end Borrowck

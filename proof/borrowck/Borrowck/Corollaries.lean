import Borrowck.Soundness
/-!
# Further consequences

What is *not* true is leak freedom: see `Examples.leaky_leaks`. The theorems here say where objects are
freed (only at a `drop` of the running frame) and that no callee frees anything a caller still uses.
-/
namespace Borrowck

/-- An object stops being live only because the running frame executes a `drop` that frees it. So whatever is
not dropped (escaped objects, objects lost to an exception, objects for which the compiler inserted no drop)
is leaked. -/
theorem freed_only_by_drop {P : Program} {s s' : St} (st : Step P (.ok s) (.ok s')) {r : Addr}
    (l : Live s.heap r) (d : ¬ Live s'.heap r) :
    ∃ a deep succs, instrAt P (s.fr s.n) ⟨.drop a deep, succs⟩ ∧ FreeSet s.ls a deep r := by
  cases st with
  | @op _ F i l' m h0 hF hi ex hm =>
    obtain ⟨op, succs⟩ := i
    cases ex with
    | alloc h1 h2 h3 h4 =>
      refine absurd ?_ d
      have ne := new_live h1 l
      unfold Live; simp only [St.ls] at *; rw [new_ne ne]; exact l
    | store h1 h2 =>
      refine absurd ?_ d
      unfold Live; simp only [St.ls] at *; rw [write_st]; exact l
    | @drop _ a deep h' h1 h2 =>
      by_cases f : FreeSet s.ls a deep r
      · exact ⟨a, deep, succs, ⟨F, hF, hi⟩, f⟩
      · refine absurd ?_ d
        unfold Live; simp only; rw [h2 r f]; exact l
    | _ => exact absurd l d
  | env e =>
    cases e with
    | write => refine absurd ?_ d; unfold Live; simp only; rw [write_st]; exact l
    | alloc h1 =>
      refine absurd ?_ d
      unfold Live; simp only; rw [new_ne (new_live h1 l)]; exact l
  | _ => exact absurd l d

/-- In every reachable state, everything reachable from a live variable of a frame on the stack is live, unless
a frame above it is bound not to return and this frame does not regain control through the world (then it will
not resume). In particular callees, and functions that unknown callees call back, never free (parts of) their
arguments, or anything else that a frame below still uses. -/
theorem frames_live {P : Program} {cs : Certificate} (ck : check P cs = true) {s₀ s : St} (I : Init s₀)
    (st : Steps P (.ok s₀) (.ok s)) {j v : Nat} (h0 : 0 < j) (hj : j ≤ s.n)
    (nd : ∀ k, j < k → k ≤ s.n → (certOf P cs (s.fr k).fn).X (s.fr k).pc = true →
      ∃ b, j ≤ b ∧ b < k ∧ AtWorld P (s.fr b))
    (hv : mem ((certOf P cs (s.fr j).fn).V (s.fr j).pc) v) {r : Addr}
    (hr : Reach s.heap (· ∈ (s.fr j).val v) r) : Live s.heap r := by
  obtain ⟨_, e, t, φ, g, T, S, _⟩ := WI.steps (ck := ck) I st
  cases e
  -- the frame has not been forgotten
  have im : ∃ i, i ≤ t.n ∧ φ i = j := by
    have aux : ∀ m, m ≤ t.n → j ≤ φ m → ∃ i, i ≤ t.n ∧ φ i = j := by
      intro m
      induction m with
      | zero => intro _ h; rw [T.zero] at h; omega
      | succ m ih =>
        intro hm h
        by_cases c : j ≤ φ m
        · exact ih (by omega) c
        by_cases e : φ (m + 1) = j
        · exact ⟨m + 1, hm, e⟩
        rcases T.gap m (by omega) with q | ⟨q, _⟩
        · omega
        · have le : φ (m + 1) ≤ s.n := by
            rw [← T.top]
            by_cases e : m + 1 = t.n
            · rw [e]; exact Nat.le_refl _
            · exact Nat.le_of_lt (T.mono (by omega) (Nat.le_refl _))
          rw [T.fr (m + 1) (by omega) hm] at q
          obtain ⟨b, h1, h2, h3⟩ := nd (φ (m + 1)) (by omega) le q
          obtain ⟨i, p, q⟩ := T.keep b (by omega) (.inr h3)
          by_cases c1 : i ≤ m
          · have := T.inj (i := m + 1) (j := i)
            by_cases c2 : i = m
            · subst c2; omega
            · have := T.mono (i := i) (j := m) (by omega) (by omega); omega
          · by_cases c2 : i = m + 1
            · subst c2; omega
            · have := T.mono (i := m + 1) (j := i) (by omega) p; omega
    exact aux t.n (Nat.le_refl _) (by rw [T.top]; exact hj)
  obtain ⟨i, hi, ei⟩ := im
  have i0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with z | z
    · rw [z, T.zero] at ei; omega
    · exact z
  have fi : t.fr i = s.fr j := by rw [T.fr i i0 hi, ei]
  rw [← T.heap] at hr ⊢
  by_cases e : i = t.n
  · have := S.top (by omega)
    rw [← e, fi] at this; exact (this.vals v hv r hr).1
  · have := S.low.frame i i0 (by omega)
    simp only [fi] at this; exact (this.vals v hv r hr).1

end Borrowck

import Borrowck.Checker
import Borrowck.Semantics
/-! # Bit sets as sets -/
namespace Borrowck

theorem bitsFrom_iff {p} : ∀ {f S t : Nat}, S ≤ f →
    (bitsFrom p f S t = true ↔ ∀ i, mem S i → p (t + i) = true)
  | 0, S, t, h => by
    have : S = 0 := by omega
    subst this
    simp [bitsFrom, mem]
  | f + 1, S, t, h => by
    unfold bitsFrom
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    by_cases z : S = 0
    · subst z; simp [mem]
    · rw [bitsFrom_iff (by omega)]
      constructor
      · intro a i m
        obtain ⟨a, b⟩ := a.resolve_left z
        cases i with
        | zero =>
          refine a.resolve_left (fun e => ?_)
          unfold mem at m; rw [Nat.testBit_zero] at m
          simp [e] at m
        | succ i =>
          unfold mem at m; rw [Nat.testBit_succ] at m
          have := b i m
          rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
      · intro a
        refine .inr ⟨?_, fun i m => ?_⟩
        · by_cases e : S % 2 = 0
          · exact .inl e
          · refine .inr (a 0 ?_)
            unfold mem; rw [Nat.testBit_zero]
            simp; omega
        · have := a (i + 1) (by unfold mem; rw [Nat.testBit_succ]; exact m)
          rwa [Nat.add_assoc, Nat.add_comm 1 i]

theorem bitsAll_iff {S p} : bitsAll S p = true ↔ ∀ t, mem S t → p t = true := by
  unfold bitsAll
  rw [bitsFrom_iff (Nat.le_refl _)]
  simp

theorem sub_mem {a b} (h : sub a b = true) {t} (m : mem a t) : mem b t := by
  unfold sub at h
  have e : a &&& b = a := by simpa using h
  unfold mem at *
  rw [← e, Nat.testBit_and] at m
  exact (Bool.and_eq_true _ _ ▸ m).2

theorem disj_mem {a b} (h : disj a b = true) {t} (m : mem a t) (m' : mem b t) : False := by
  unfold disj at h
  have e : a &&& b = 0 := by simpa using h
  unfold mem at *
  have := Nat.testBit_and a b t
  rw [e, m, m', Nat.zero_testBit] at this
  cases this

theorem not_mem_zero {t} : ¬ mem 0 t := by unfold mem; rw [Nat.zero_testBit]; simp

theorem exists_mem {S} (h : S ≠ 0) : ∃ t, mem S t := by
  apply Classical.byContradiction
  intro n
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  exact Bool.eq_false_iff.2 (fun m => n ⟨i, m⟩)

theorem not_disj_of {a b t} (m : mem a t) (m' : mem b t) : disj a b = false :=
  Bool.eq_false_iff.2 (fun h => disj_mem h m m')

theorem mem_or {a b t} : mem (a ||| b) t ↔ mem a t ∨ mem b t := by
  unfold mem; rw [Nat.testBit_or]; simp

theorem mem_and {a b t} : mem (a &&& b) t ↔ mem a t ∧ mem b t := by
  unfold mem; rw [Nat.testBit_and]; simp

theorem mem_pow {a t} : mem (2 ^ a) t ↔ t = a := by
  unfold mem; rw [Nat.testBit_two_pow]; simp [eq_comm]

theorem array_none {α} {a : Array α} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  exact getElem?_neg a i (by omega)

theorem getD_ne {a : Array BitSet} {v t} (m : mem (a.getD v 0) t) : v < a.size := by
  apply Classical.byContradiction
  intro h
  rw [Array.getD_eq_get?, array_none (by omega)] at m
  exact not_mem_zero m

end Borrowck

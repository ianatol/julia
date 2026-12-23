import Borrowck.Checker
/-! # Bit masks as sets -/
namespace Borrowck

def mem (U : VarSet) (v : Var) : Prop := U.testBit v = true

theorem testBit_mask {p n v} : (mask p n).testBit v = (decide (v < n) && p v) := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    unfold mask
    by_cases e : v = n
    · subst e
      cases h : p v <;> simp [h, ih, Nat.testBit_two_pow]
    · have : (v < n + 1) = (v < n) := by apply propext; omega
      cases h : p n <;> simp [ih, Nat.testBit_two_pow, this, Ne.symm e]

theorem mem_lt {U v} (h : mem U v) : v < U.log2 + 1 := by
  have h1 : 2 ^ v ≤ U := by
    apply Classical.byContradiction; intro n
    have := Nat.testBit_lt_two_pow (Nat.lt_of_not_le n)
    unfold mem at h; rw [this] at h; cases h
  have : U ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le (Nat.two_pow_pos v) h1)
  exact Nat.lt_succ_of_le ((Nat.le_log2 this).2 h1)

theorem mem_remove {U p v} : mem (remove U p) v ↔ mem U v ∧ p v = false := by
  constructor
  · intro h
    unfold mem remove at h
    rw [Nat.testBit_and, testBit_mask] at h
    simp at h
    exact ⟨h.1, h.2.2⟩
  · intro ⟨h, h'⟩
    have := mem_lt h
    unfold mem remove at *
    rw [Nat.testBit_and, testBit_mask]
    simp [h, h', this]

theorem mem_insert {U d v} : mem (insert U d) v ↔ mem U v ∨ v = d := by
  unfold mem insert; rw [Nat.testBit_or]; simp only [Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]; rw [@eq_comm _ d v]

theorem mem_insertOpt {U d v} : mem (insertOpt U d) v ↔ mem U v ∨ d = some v := by
  cases d
  · simp [insertOpt]
  · simp only [insertOpt, mem_insert, Option.some.injEq]; rw [@eq_comm _ v]

theorem mem_sub {A B v} (h : sub A B = true) (m : mem A v) : mem B v := by
  unfold sub at h
  have e : A &&& B = A := by simpa using h
  unfold mem at *
  rw [← e, Nat.testBit_and] at m
  simp at m; exact m.2

theorem not_mem_zero {v} : ¬ mem 0 v := by unfold mem; simp

theorem mem_foldl {l : List Var} {U v} : mem (l.foldl insert U) v ↔ mem U v ∨ v ∈ l := by
  induction l generalizing U with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, mem_insert]; simp [or_assoc]

theorem mem_ofList {l : List Var} {v} : mem (ofList l) v ↔ v ∈ l := by
  unfold ofList; rw [mem_foldl]; simp [not_mem_zero]

end Borrowck

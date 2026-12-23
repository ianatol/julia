import Borrowck.Semantics
import Borrowck.Checker
/-! # What is proven: the statement -/
namespace Borrowck

/-- Who has an object at the start: the caller's region `r` of the entry point, a value that waits in a queue, or nobody. -/
inductive Owner
  | arg (r : Reg)
  | slot (c : Addr) (i : Nat)
  | nobody
deriving DecidableEq

/-- The program starts with a call of its entry point, for arguments that satisfy its signature: there is an assignment of
objects to owners such that references only lead to objects of the same owner, or to shared objects. The heap may be
anything else: cyclic, with full queues, with finalizers registered by the program, with garbage. -/
structure Init (P : Program) (s : State) : Prop where
  task : ∃ F val, P.funcs[P.entry]? = some F ∧ s.tasks 0 = { stack := [Frame.start P.entry F val] } ∧
    (∀ v a, a ∈ val v → some v ∈ F.params) ∧ ∃ own : Addr → Owner,
      (∀ v a, a ∈ val v → a < s.hn ∧ ((s.heap a).shared = true ∨ (F.reg v ≠ 0 ∧ own a = .arg (F.reg v)))) ∧
      (∀ a b, (s.heap a).shared = false → Edge1 s.heap a b → (s.heap b).shared = true ∨ own b = own a) ∧
      (∀ c i S b, Slot s.heap c i S → b ∈ S → (s.heap b).shared = true ∨ own b = .slot c i)
  others : ∀ t, t ≠ 0 → s.tasks t = {}
  tn : 0 < s.tn
  shared : ∀ a b, (s.heap a).shared = true → Edge1 s.heap a b → (s.heap b).shared = true
  edge : ∀ a b, Edge s.heap a b → b < s.hn
  unused : ∀ a, s.hn ≤ a → s.heap a = {}
  live : ∀ a, (s.heap a).collected = false ∧ (s.heap a).released = false
  fins : ∀ a f, f ∈ (s.heap a).fins → (s.heap a).shared = false ∧ isFinalizer P f = true
  glob : ∀ l a, l ∈ s.glob → a ∈ l → a < s.hn ∧ (s.heap a).shared = true

/-- No execution reaches an error, for any schedule of the tasks, any behaviour of the collector, and any arguments
that satisfy the signature of the entry point. -/
def Safe (P : Program) : Prop := ∀ s, Init P s → ∀ e, ¬ Steps P (.ok s) (.err e)

end Borrowck

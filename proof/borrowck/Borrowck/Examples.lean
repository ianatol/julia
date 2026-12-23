import Borrowck.Load
import Borrowck.Run
import Borrowck.Soundness
/-!
# The theorem says something

Accepted programs that run to their end, with pointers, tasks, channels, exceptions, finalizers, hints and the
collector (`*_runs`). And rejected programs that really go wrong, one for each kind of error (`*_wrong`). So the
semantics can reach each error, and the checker is what keeps it from happening. The programs are the files in `test`. Traces are
found by hand and checked by the kernel.

In the traces, objects and tasks have the numbers in which they were created, from 0.
-/
namespace Borrowck.Examples

/-- What an accepted example shows: some execution ends, in a state with `Q`, and none reaches an error. -/
def Works (P : Program) (Q : State → Bool) : Prop :=
  Safe P ∧ ∃ s s', Init P s ∧ Steps P (.ok s) (.ok s') ∧ finished s' = true ∧ Q s' = true

/-- What a rejected example shows: some execution reaches this error. -/
def Fails (P : Program) (e : ErrKind) : Prop := check P = false ∧ ∃ s, Init P s ∧ Steps P (.ok s) (.err e)

theorem works {P as Q} (c : check P = true) (l : P.entry < P.funcs.size) (h : ends P as (fun s => finished s && Q s) = true) : Works P Q := by
  obtain ⟨s, s', i, st, q⟩ := ends_ok h l
  rw [Bool.and_eq_true] at q
  exact ⟨check_sound P c, s, s', i, st, q⟩

theorem fails {P as e} (c : check P = false) (l : P.entry < P.funcs.size) (h : reaches P as = some e) : Fails P e :=
  ⟨c, reaches_ok h l⟩

/-- For a program that goes wrong, `Safe` is false. -/
theorem Fails.not_safe {P e} (h : Fails P e) : ¬ Safe P := fun s => let ⟨_, s0, i, st⟩ := h; s s0 i e st

/-! ## Accepted -/

/-- A finalizer, a pointer that is used here and in a callee, a task that gets the object and returns it inside of another,
collection of the task's handle, a hint for both objects, and the finalizer that runs because of it. -/
def tour : Program := certificate "test/accept_tour.bck"

def tourTrace : List Act := [
  .op 0 { size := 8 }, .op 0 { o := 0 }, .op 0, .op 0 { o := 0, rs := [0] }, .op 0, -- pacc
  .call 0, .op 0, .ret 0, .op 0,
  .spawn 0, .op 1, .op 1 { fields := [[0]] }, .ret 1 [2], -- the task
  .op 0 { o := 1, rs := [2] }, .collect [2, 0] 1, .op 0,
  .op 0 { rs := [0, 2] }, .finRel 0, .finNext 2, .op 2, .ret 0, .ret 2]

theorem tour_runs : Works tour fun s =>
    s.tn == 3 && (s.heap 0).released && (s.heap 2).released && (s.heap 1).collected && (s.heap 0).fins.isEmpty :=
  works (as := tourTrace) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The collector instead of the hint: the object is unreachable once its last use is over. -/
theorem tour_collects : ∃ s s', Init tour s ∧ Steps tour (.ok s) (.ok s') ∧ (s'.heap 1).collected = true ∧ (s'.heap 2).collected = true := by
  have h : ends tour [
      .op 0 { size := 8 }, .op 0 { o := 0 }, .op 0, .op 0 { o := 0, rs := [0] }, .op 0, .call 0, .op 0, .ret 0, .op 0,
      .spawn 0, .op 1, .op 1 { fields := [[0]] }, .ret 1 [2], .op 0 { o := 1, rs := [2] }, .op 0, .op 0, .ret 0,
      .collect [0] 1, .collect [0] 2, .finGC [] 0, .finNext 2, .op 2, .ret 2, .collect [] 0]
      (fun s => (s.heap 1).collected && (s.heap 2).collected) = true := by decide +kernel
  obtain ⟨s, s', i, st, q⟩ := ends_ok h (by decide +kernel)
  rw [Bool.and_eq_true] at q
  exact ⟨s, s', i, st, q⟩

/-- Two tasks take an object out of a cell and put it back. Their steps alternate, and in one the work throws. -/
def lock : Program := certificate "test/accept_lock.bck"

theorem lock_runs : Works lock fun s => (s.heap 0).slots.length == 3 && (s.heap 3).done && !(s.heap 2).done :=
  works (as := [
    .op 0, .op 0 { fields := [[]] }, .op 0 { o := 0, rs := [1] }, .spawn 0, .spawn 0, .ret 0,
    .op 1 { o := 0, i := 0, rs := [1] }, .goto 1 1, .call 1, .op 1, .throw 1, -- to the handler of `locked`
    .op 1 { o := 0, rs := [1] }, .op 2 { o := 0, i := 1, rs := [1] }, .throw 1, -- the first task has failed
    .goto 2 1, .call 2, .op 2, .op 2 { o := 1, rs := [5] }, .op 2, .ret 2, .goto 2 2,
    .op 2 { o := 0, rs := [1] }, .op 2, .ret 2 [6]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Rejected -/

def collected : Program := certificate "test/reject_collected.bck"
theorem collected_wrong : Fails collected .collected :=
  fails (as := [.op 0 { size := 8 }, .op 0, .op 0 { o := 0, rs := [0] }, .op 0, .collect [] 0, .err .collected 0 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def released : Program := certificate "test/reject_released.bck"
theorem released_wrong : Fails released .released :=
  fails (as := [.op 0, .op 0 { rs := [0] }, .err .released 0 0]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def race : Program := certificate "test/reject_race.bck"
theorem race_wrong : Fails race .race :=
  fails (as := [.op 0, .spawn 0, .err .race 0 0 1]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def bounds : Program := certificate "test/reject_bounds.bck"
theorem bounds_wrong : Fails bounds .bounds :=
  fails (as := [.op 0 { size := 8 }, .op 0, .op 0 { o := 0, rs := [0] }, .err .bounds 0 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sharedWrite : Program := certificate "test/reject_sharedwrite.bck"
theorem sharedWrite_wrong : Fails sharedWrite .sharedWrite :=
  fails (as := [.op 0 { size := 8 }, .op 0, .op 0 { o := 0, rs := [0] }, .err .sharedWrite 0 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Why finalizers may not receive: both objects are garbage, and the collector runs both finalizers. -/
def finalizerRecv : Program := certificate "test/reject_finalizer_recv.bck"
theorem finalizerRecv_wrong : Fails finalizerRecv .race :=
  fails (as := [.op 0, .op 0, .op 0 { o := 1 }, .op 0 { o := 0, rs := [1] }, .op 0 { fields := [[0]] }, .op 0 { o := 2 }, .ret 0,
      .finGC [] 1, .finGC [1] 2, .finNext 1, .finNext 2, .op 2 { rs := [0] }, .op 2 { o := 0, rs := [1] }, .err .race 1 1 2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! None of these needs more than the usual axioms; `decide +kernel` does not trust the compiler. -/

/-- info: 'Borrowck.Examples.tour_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tour_runs
/-- info: 'Borrowck.Examples.lock_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lock_runs
/-- info: 'Borrowck.Examples.finalizerRecv_wrong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finalizerRecv_wrong

end Borrowck.Examples

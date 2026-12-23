import Borrowck.Trace
/-!
# Accepted and rejected programs

These show that the soundness theorem is not vacuous: there are accepted programs that really free objects,
and the errors that the checker rules out are reachable for programs that it rejects. For the latter,
`trace_rejected` gives the rejection for *every* certificate.

In traces, objects 10, 11, ... are allocated by the program; 100 is an object that the world knows.
-/
namespace Borrowck.Examples

/-- Straight-line code. -/
def seq (ops : List Op) : Array Instr :=
  ⟨((List.range ops.length).zip ops).map fun (n, o) =>
    match o with | .ret _ => ⟨o, []⟩ | _ => ⟨o, [n + 1]⟩⟩

def fn (args : List ArgSig) (ops : List Op) (mayBuf : BitSet := 0) (fresh := false) (retExt := false)
    (retTaint := false) : Func :=
  { sig := { args, fresh, retExt, retTaint }, code := seq ops, mayBuf }

/-- `ret nothing`: variable 9 is never assigned. -/
def retn : Op := .ret 9

/-! ## Accepted -/

/-- Allocate `x`, put it into `y`, read it back, drop both. -/
def good : Program := #[fn [] [
  .alloc 1 false [], .alloc 2 false [1], .load 3 2, .use [3], .drop 2 false, .drop 1 false, retn]]

/-- A buffer is freed with its owner. -/
def goodDeep : Program := #[fn [] [.alloc 1 true [], .alloc 2 false [1], .use [2], .drop 2 true, retn] 2]

/-- `f` and `g` are mutually recursive. Both borrow their argument, store something fresh into it, and return
a fresh object, which the other one drops:

    main()  = (x = new(); r = f(x); drop(r); use(x); drop(x))
    f(x)    = (if ?; b = new(); x.f = b; r = g(x); drop(r); end; new())
    g(x)    = (r = f(x); drop(r); new(new())) -/
def goodRec : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .drop 2 false, .use [1], .drop 1 false, retn],
  { fn [{}] [] 0 true with code := #[
    ⟨.use [], [1, 5]⟩, ⟨.alloc 2 false [], [2]⟩, ⟨.store 1 2, [3]⟩, ⟨.call 3 2 [1], [4]⟩, ⟨.drop 3 false, [5]⟩,
    ⟨.alloc 4 false [], [6]⟩, ⟨.ret 4, []⟩] },
  fn [{}] [.call 2 1 [1], .drop 2 false, .alloc 3 false [], .alloc 4 false [3], .ret 4] 0 true]

/-- Nothing is ever freed: a leak is not an error. -/
def leaky : Program := #[fn [] [.alloc 1 false [], retn]]

theorem good_ok : check good #[
    ⟨#[0, 2, 6, 6, 0, 0, 0, 0, 0, 0], #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1, 1, 1], #[0, 2, 6, 6, 6, 2, 0],
      #[0, 2, 6, 6, 6, 2, 0], #[512, 514, 516, 520, 512, 512, 512], 0⟩] = true := by decide +kernel

theorem goodDeep_ok : check goodDeep #[
    ⟨#[0, 2, 6, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1], #[0, 2, 6, 6, 0], #[0, 2, 6, 6, 0],
      #[512, 514, 516, 512, 512], 0⟩] = true := by decide +kernel

theorem goodRec_ok : check goodRec #[
    ⟨#[0, 2, 4, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1, 1], #[0, 2, 6, 2, 2, 0], #[0, 2, 6, 2, 2, 0],
      #[512, 514, 514, 514, 512, 512], 0⟩,
    ⟨#[0, 6, 4, 8, 16], #[0, 4, 4, 0, 0], #[0, 0, 0, 0, 0], #[0, 1, 1, 0, 0], #[3, 3, 3, 7, 7, 7, 7],
      #[0, 0, 4, 4, 12, 0, 16], #[0, 0, 4, 4, 12, 0, 16], #[2, 2, 6, 2, 0, 0, 16], 0⟩,
    ⟨#[0, 2, 4, 8, 24], #[0, 0, 0, 0, 8], #[0, 0, 0, 0, 0], #[0, 1, 0, 0, 0], #[3, 3, 3, 3, 3],
      #[0, 4, 0, 8, 24], #[0, 4, 0, 8, 24], #[2, 0, 0, 8, 16], 0⟩] = true := by decide +kernel

/-- A callee that lets its argument escape, but only on a path that throws: the signature need not say so,
because the caller will not resume. -/
def throwing : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .drop 1 false, retn],
  { fn [{}] [] with code := #[⟨.use [], [1, 3]⟩, ⟨.escape 1, [2]⟩, ⟨.use [], []⟩, ⟨.ret 9, []⟩] }]

theorem throwing_ok : check throwing #[
    ⟨#[0, 2, 4, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1], #[0, 2, 2, 0], #[0, 2, 2, 0],
      #[512, 514, 512, 512], 0⟩,
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[3, 3, 3, 3], #[0, 0, 0, 0], #[0, 0, 0, 0],
      #[514, 2, 0, 512], 6⟩] = true := by decide +kernel

theorem leaky_ok : check leaky #[
    ⟨#[0, 2, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1], #[0, 2], #[0, 2], #[512, 512], 0⟩] = true := by decide +kernel

/-- In the accepted program objects really are freed. -/
theorem good_frees : ∃ s, Steps good (.ok start.s) (.ok s) ∧ s.n = 0 ∧
    (s.heap 10).st = .freed ∧ (s.heap 11).st = .freed := by
  have h : (run good [.enter 0 [], .alloc 10 1, .alloc 11 2, .load 0 3, .go 4, .go 5, .go 6, .retWorld] start).any
      (fun σ => decide (σ.s.n = 0 ∧ (σ.s.heap 10).st = .freed ∧ (σ.s.heap 11).st = .freed)) = true := by
    decide +kernel
  revert h
  generalize e : run good _ start = o
  cases o with
  | none => intro h; cases h
  | some σ => intro h; exact ⟨σ.s, trace_reach e, of_decide_eq_true h⟩

/-- The checker does not promise that everything is freed: this accepted program ends with a live object
that nothing refers to. -/
theorem leaky_leaks : ∃ s, Steps leaky (.ok start.s) (.ok s) ∧ s.n = 0 ∧ Live s.heap 10 ∧
    ¬ KR s.heap s.known 10 := by
  have h : (run leaky [.enter 0 [], .alloc 10 1, .retWorld] start).any (fun σ => decide (σ.s.n = 0)) = true := by
    decide +kernel
  revert h
  generalize e : run leaky _ start = o
  cases o with
  | none => intro h; cases h
  | some σ =>
    intro h
    have e' := e
    cases e
    refine ⟨_, trace_reach e', of_decide_eq_true h, rfl, fun k => ?_⟩
    have ne : ∀ x f, ((start.s.heap.new 10 ⟨false, fun f => match ([] : List Var)[f]? with
        | some x => enterVal [] x | none => [], .live⟩) x).fields f = [] := by
      intro x f
      by_cases e : x = 10
      · subst e; simp [Heap.new]
      · simp [Heap.new, e, start]
    refine absurd rfl (Reach.inside (K := fun r => r ≠ 10) ?_ ?_ k)
    · rintro r r' _ ⟨f, e⟩
      have e : r' ∈ [] := ne r f ▸ e
      cases e
    · intro r h
      have h : (r = 100 ∨ r = 101) ∨ r ∈ ([] : List Addr) := h
      rcases h with (h | h) | h
      · subst h; exact (by decide : (100 : Nat) ≠ 10)
      · subst h; exact (by decide : (101 : Nat) ≠ 10)
      · cases h

/-- `x` stays usable during an unknown call that calls back, and is dropped afterwards:
`f() = (x = new(); unknown(); use(x); drop(x))`. -/
def callback : Program := #[fn [] [.alloc 1 false [], .extern 2, .use [1], .drop 1 false, retn]]

theorem callback_ok : check callback #[
    ⟨#[0, 2, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1], #[0, 2, 2, 2, 0], #[0, 2, 2, 2, 0],
      #[512, 514, 514, 512, 512], 0⟩] = true := by decide +kernel

/-- An execution of it in which the unknown call calls `f` again, whose unknown call calls `f` a third time. The
third one throws (its object 12 is leaked), and the exception is caught by the unknown code directly below. The
second one drops its object 11 while the first is still suspended with object 10 alive. Then the first one
continues and drops 10. -/
theorem callback_frees : ∃ s s', Steps callback (.ok start.s) (.ok s) ∧ Steps callback (.ok s) (.ok s') ∧
    s.n = 1 ∧ Live s.heap 10 ∧ (s.heap 11).st = .freed ∧
    s'.n = 0 ∧ (s'.heap 10).st = .freed ∧ (s'.heap 11).st = .freed ∧ Live s'.heap 12 := by
  have h : (run callback [.enter 0 [], .alloc 10 1, .enter 0 [], .alloc 11 1, .enter 0 [], .alloc 12 1, .throw 2,
      .extern 100 2, .go 3, .go 4, .retWorld] start).any (fun σ => decide (σ.s.n = 1 ∧
        (σ.s.heap 10).st = .live ∧ (σ.s.heap 11).st = .freed) &&
      (run callback [.extern 100 2, .go 3, .go 4, .retWorld] σ).any (fun σ' => decide (σ'.s.n = 0 ∧
        (σ'.s.heap 10).st = .freed ∧ (σ'.s.heap 11).st = .freed ∧ (σ'.s.heap 12).st = .live))) = true := by
    decide +kernel
  revert h
  generalize e : run callback _ start = o
  cases o with
  | none => intro h; cases h
  | some σ =>
    simp only [Option.any_some, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    revert h2
    generalize e' : run callback _ σ = o'
    cases o' with
    | none => intro h; cases h
    | some σ' =>
      intro h2
      have h1 := of_decide_eq_true h1
      have h2 := of_decide_eq_true h2
      have g := (run_sound start_good e .refl).2
      exact ⟨σ.s, σ'.s, trace_reach e, (run_sound g e' .refl).1, h1.1, h1.2.1, h1.2.2, h2⟩

/-! ## Rejected, for every certificate -/

/-- `x = new(); drop(x); use(x)` -/
def useAfterDrop : Program := #[fn [] [.alloc 1 false [], .drop 1 false, .use [1], retn]]
theorem useAfterDrop_rejected (cs) : check useAfterDrop cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .go 2]) (path := []) (by decide +kernel) cs

/-- `x = new(); drop(x); drop(x)` -/
def doubleDrop : Program := #[fn [] [.alloc 1 false [], .drop 1 false, .drop 1 false, retn]]
theorem doubleDrop_rejected (cs) : check doubleDrop cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .go 2]) (path := []) (by decide +kernel) cs

/-- `x = new(); GLOBAL = x; drop(x)`, and then the world looks. -/
def escapedDrop : Program := #[fn [] [.alloc 1 false [], .escape 1, .drop 1 false, retn]]
theorem escapedDrop_rejected (cs) : check escapedDrop cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .go 2, .go 3]) (path := [10]) (by decide +kernel) cs

/-- `x = new(); y = x; drop(x); use(y)` -/
def aliasedDrop : Program := #[fn [] [.alloc 1 false [], .copy 2 [1], .drop 1 false, .use [2], retn]]
theorem aliasedDrop_rejected (cs) : check aliasedDrop cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .go 2, .go 3]) (path := []) (by decide +kernel) cs

/-- `x = new(); y = new(x); drop(x); use(y.x)` -/
def containedDrop : Program := #[fn [] [.alloc 1 false [], .alloc 2 false [1], .drop 1 false, .load 3 2, .use [3], retn]]
theorem containedDrop_rejected (cs) : check containedDrop cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .go 3, .load 0 4]) (path := []) (by decide +kernel) cs

/-- A callee must not free its argument. -/
def calleeDrops (s : ArgSig) : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .use [1], retn],
  fn [s] [.drop 1 false, retn]]
theorem calleeDrops_rejected (s cs) : check (calleeDrops s) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .go 1, .ret 2]) (path := []) (by cases s; decide +kernel +revert) cs

/-- A recursive function that claims to borrow, relies on its own claim, and lies. -/
def lyingRec : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .drop 1 false, retn],
  { fn [{}] [] with code := #[⟨.use [], [1, 2]⟩, ⟨.call 2 1 [1], [2]⟩, ⟨.extern 3, [3]⟩, ⟨.store 3 1, [4]⟩, ⟨retn, []⟩] }]
theorem lyingRec_rejected (cs) : check lyingRec cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .go 2, .extern 100 3, .store 100 0 4, .ret 2, .go 3])
    (path := [100, 10]) (by decide +kernel) cs

/-! ## The counterexamples to the contract

Numbered as in the list that led to the Amendments and to the rules about `home` in `Checker`. Where a
signature matters the program is rejected whatever the signature `s` (or `r`) says. -/

/-- 1. `f(x) = (x.f = GLOBAL)`; `v = x.f; y = new(); v.f = y; drop(y)` -/
def ce1 (s : ArgSig) : Program := #[
  fn [] [.alloc 1 false [], .call 8 1 [1], .load 2 1, .alloc 3 false [], .store 2 3, .drop 3 false, retn],
  fn [s] [.extern 2, .store 1 2, retn]]
theorem ce1_rejected (s cs) : check (ce1 s) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .extern 100 1, .store 10 0 2, .ret 2, .load 0 3, .alloc 11 4,
    .store 100 0 5, .go 6]) (path := [100, 11]) (by cases s; decide +kernel +revert) cs

/-- 2. `f(x) = GLOBAL` -/
def ce2 (s : ArgSig) (r : Bool) : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .alloc 3 false [], .store 2 3, .drop 3 false, retn],
  fn [s] [.extern 2, .ret 2] (retExt := r)]
theorem ce2_rejected (s r cs) : check (ce2 s r) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .extern 100 1, .ret 2, .alloc 11 3, .store 100 0 4, .go 5])
    (path := [100, 11]) (by cases s; decide +kernel +revert) cs

/-- 3. Re-executing an allocation site must not make it private again. -/
def ce3 : Program := #[{ fn [] [] with code := #[
  ⟨.alloc 1 false [2], [1]⟩, ⟨.use [], [2, 6]⟩, ⟨.extern 5, [3]⟩, ⟨.store 1 5, [4]⟩, ⟨.escape 1, [5]⟩, ⟨.load 2 1, [0]⟩,
  ⟨.load 3 1, [7]⟩, ⟨.alloc 4 false [], [8]⟩, ⟨.store 3 4, [9]⟩, ⟨.drop 4 false, [10]⟩, ⟨retn, []⟩] }]
theorem ce3_rejected (cs) : check ce3 cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .go 2, .extern 100 3, .store 10 0 4, .go 5, .load 0 0, .alloc 11 1,
    .go 6, .load 0 7, .alloc 12 8, .store 100 0 9, .go 10]) (path := [100, 12]) (by decide +kernel) cs

/-- 4a. Two owners of one buffer. -/
def ce4a : Program := #[fn [] [.alloc 1 true [], .alloc 2 false [1], .alloc 3 false [1], .drop 2 true, .drop 3 true, retn] 2]
theorem ce4a_rejected (cs) : check ce4a cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .alloc 12 3, .go 4]) (path := []) (by decide +kernel) cs

/-- 4b. A callee installs one fresh buffer in two arguments. -/
def ce4b (s s' : ArgSig) : Program := #[
  fn [] [.alloc 1 false [], .alloc 2 false [], .call 8 1 [1, 2], .drop 1 true, .drop 2 true, retn],
  fn [s, s'] [.alloc 3 true [], .store 1 3, .store 2 3, retn] 8]
theorem ce4b_rejected (s s' cs) : check (ce4b s s') cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .call, .alloc 12 1, .store 10 0 2, .store 11 0 3, .ret 3, .go 4])
    (path := []) (by cases s; cases s'; decide +kernel +revert) cs

/-- 4c. The buffer is dropped, then its owner deeply. -/
def ce4c : Program := #[fn [] [.alloc 1 true [], .alloc 2 false [1], .drop 1 false, .drop 2 true, retn] 2]
theorem ce4c_rejected (cs) : check ce4c cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .go 3]) (path := []) (by decide +kernel) cs

/-- 4d. A deep drop while the buffer is in use. -/
def ce4d : Program := #[fn [] [.alloc 1 true [], .alloc 2 false [1], .drop 2 true, .use [1], retn] 2]
theorem ce4d_rejected (cs) : check ce4d cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .go 3]) (path := []) (by decide +kernel) cs

/-- 6. `f(x) = (x.c.f = x.b)`; `x = new(b, c); f(x); drop(b); use(c.f)` -/
def ce6 (s : ArgSig) : Program := #[
  fn [] [.alloc 1 false [], .alloc 2 false [], .alloc 3 false [1, 2], .call 8 1 [3], .drop 1 false, .load 4 2, .use [4], retn],
  fn [s] [.load 2 1, .load 3 1, .store 3 2, retn]]
theorem ce6_rejected (s cs) : check (ce6 s) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .alloc 12 3, .call, .load 0 1, .load 1 2, .store 11 0 3,
    .ret 4, .go 5, .load 0 6]) (path := []) (by cases s; decide +kernel +revert) cs

/-- 9. A callee stores one fresh object into two arguments. -/
def ce9 (s s' : ArgSig) : Program := #[
  fn [] [.alloc 1 false [], .alloc 2 false [], .call 8 1 [1, 2], .load 3 1, .alloc 4 false [], .store 3 4, .drop 4 false,
    .load 5 2, .load 6 5, .use [6], retn],
  fn [s, s'] [.alloc 3 false [], .store 1 3, .store 2 3, retn]]
theorem ce9_rejected (s s' cs) : check (ce9 s s') cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .alloc 11 2, .call, .alloc 12 1, .store 10 0 2, .store 11 0 3, .ret 3,
    .load 0 4, .alloc 13 5, .store 12 0 6, .go 7, .load 0 8, .load 0 9]) (path := []) (by cases s; cases s'; decide +kernel +revert) cs

/-- 10. A callee stores a fresh object into its argument and also returns it. -/
def ce10 (s : ArgSig) (f r : Bool) : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .load 3 1, .alloc 4 false [], .store 3 4, .drop 4 false, .load 5 2, .use [5], retn],
  fn [s] [.alloc 2 false [], .store 1 2, .ret 2] (fresh := f) (retExt := r)]
theorem ce10_rejected (s f r cs) : check (ce10 s f r) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .alloc 11 1, .store 10 0 2, .ret 2, .load 0 3, .alloc 12 4,
    .store 11 0 5, .go 6, .load 0 7]) (path := []) (by cases s; decide +kernel +revert) cs

/-- 11. The result is a new object around the argument; what is stored into it must be tracked. -/
def ce11 (s : ArgSig) (f r : Bool) : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .alloc 3 false [], .store 2 3, .drop 3 false, .load 4 2, .use [4], retn],
  fn [s] [.alloc 2 false [1], .ret 2] (fresh := f) (retExt := r)]
theorem ce11_rejected (s f r cs) : check (ce11 s f r) cs = false :=
  trace_rejected (as := [.enter 0 [], .alloc 10 1, .call, .alloc 11 1, .ret 2, .alloc 12 3, .store 11 0 4, .go 5, .load 0 6])
    (path := []) (by cases s; decide +kernel +revert) cs

/-! ## With truthful signatures and without the bad drop, the same functions are accepted -/

/-- `f` of 1 with `writes_ext`; the caller keeps `y` but can still drop `x`. -/
def ok1 : Program := #[
  fn [] [.alloc 1 false [], .call 8 1 [1], .load 2 1, .alloc 3 false [], .store 2 3, .drop 1 false, retn],
  fn [{ ext := true }] [.extern 2, .store 1 2, retn]]

/-- `f` of 9 with `writes_ext` for both arguments. -/
def ok9 : Program := #[
  fn [] [.alloc 1 false [], .alloc 2 false [], .call 8 1 [1, 2], .load 3 1, .alloc 4 false [], .store 3 4, .drop 1 false,
    .load 5 2, .load 6 5, .use [6], .drop 2 false, retn],
  fn [{ ext := true }, { ext := true }] [.alloc 3 false [], .store 1 3, .store 2 3, retn]]

/-- `f` of 10: the result aliases the argument. -/
def ok10 : Program := #[
  fn [] [.alloc 1 false [], .call 2 1 [1], .load 3 1, .alloc 4 false [], .store 3 4, .load 5 2, .use [5], .drop 4 false,
    .drop 1 false, retn],
  fn [{ ret := true }] [.alloc 2 false [], .store 1 2, .ret 2]]

theorem ok1_ok : check ok1 #[
    ⟨#[0, 11, 11, 9, 0, 0, 0, 0, 256, 0], #[0, 9, 0, 9, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1, 9, 9], #[0, 2, 2, 2, 10, 10, 8],
      #[0, 2, 2, 2, 10, 10, 8], #[512, 514, 514, 516, 524, 512, 512], 0⟩,
    ⟨#[0, 3, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[3, 3, 3], #[0, 0, 0], #[0, 0, 0],
      #[514, 518, 512], 0⟩] = true := by decide +kernel

theorem ok9_ok : check ok9 #[
    ⟨#[0, 19, 5, 19, 17, 5, 5, 0, 256, 0], #[0, 17, 1, 0, 17, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[1, 1, 1, 1, 1, 1, 17, 17, 17, 17, 17, 17], #[0, 2, 6, 6, 6, 22, 22, 20, 20, 20, 20, 16],
      #[0, 2, 6, 6, 6, 22, 22, 20, 20, 20, 20, 16],
      #[512, 514, 518, 518, 524, 540, 516, 516, 544, 576, 512, 512], 0⟩,
    ⟨#[0, 10, 12, 8, 0, 0, 0, 0, 0, 0], #[0, 8, 8, 8, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      #[0, 1, 2, 0, 0, 0, 0, 0, 0, 0], #[7, 7, 15, 15], #[0, 8, 8, 8], #[0, 8, 8, 8],
      #[518, 526, 524, 512], 0⟩] = true := by decide +kernel

theorem ok10_ok : check ok10 #[
    ⟨#[0, 18, 22, 18, 16, 22, 0, 0, 0, 0], #[0, 16, 0, 0, 16, 0, 0, 0, 0, 0],
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
      #[0, 2, 2, 2, 18, 18, 18, 18, 2, 0], #[0, 2, 2, 2, 18, 18, 18, 18, 2, 0],
      #[512, 514, 518, 524, 540, 516, 544, 512, 512, 512], 0⟩,
    ⟨#[0, 6, 4], #[0, 4, 4], #[0, 0, 0], #[0, 1, 1], #[3, 3, 7], #[0, 4, 4], #[0, 4, 4],
      #[2, 6, 4], 0⟩] = true := by decide +kernel

end Borrowck.Examples

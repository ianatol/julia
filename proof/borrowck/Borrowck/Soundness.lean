import Borrowck.Calls
import Borrowck.Safety
/-! # Soundness of the checker -/
namespace Borrowck

variable {P : Program}

/-! ## States and ghost states -/

/-- The rest of the code of the frame was checked, starting with `U`. -/
def Code (P : Program) (fr : Frame) (U : VarSet) : Prop :=
  match fr.susp with
  | none => checkOps P fr.F fr.h U fr.rest fr.term = true
  | some d => checkOps P fr.F fr.h (insertOpt U d) fr.rest fr.term = true ∧ handlerOk fr.F fr.h U = true

/-- `quiet` says that the frame belongs to a finalizer. -/
structure FrameRel (P : Program) (quiet : Bool) (fr : Frame) (af : AF) : Prop where
  F : af.F = fr.F
  val : af.val = fr.val
  opn : af.opn = fr.opn
  L : af.L = Live fr
  dst : af.dst = fr.susp
  prog : P.funcs[fr.fn]? = some fr.F
  hv : handlerVars fr.F fr.h = true
  q : quiet = true → isQuiet P fr.fn = true ∧ ∀ op, op ∈ fr.rest → quietOp P fr.F op = true
  code : ∃ U, af.U = mem U ∧ Code P fr U

def StackRel (P : Program) (quiet : Bool) : List Frame → List AF → Prop
  | [], [] => True
  | fr :: fs, af :: as => FrameRel P quiet fr af ∧ StackRel P quiet fs as
  | _, _ => False

structure TaskRel (P : Program) (T : Task) (B : AT) : Prop where
  self : B.self = T.self
  more : B.more = T.more
  handle : B.handle = T.handle
  stack : StackRel P T.self.isSome T.stack B.stack
  top : ∀ fr fs, T.stack = fr :: fs → fr.susp = none

structure Rel (P : Program) (s : State) (A : AS) : Prop where
  heap : A.heap = s.heap
  hn : A.hn = s.hn
  glob : A.glob = s.glob
  tn : A.tn = s.tn
  tasks : ∀ t, TaskRel P (s.tasks t) (A.tasks t)

/-- The invariant of executions. -/
def Good (P : Program) (s : State) : Prop := ∃ A, Inv P A ∧ Rel P s A

theorem StackRel.cons {q fr fs l} (h : StackRel P q (fr :: fs) l) : ∃ af bl, l = af :: bl ∧ FrameRel P q fr af ∧ StackRel P q fs bl := by
  cases l with
  | nil => cases h
  | cons af bl => exact ⟨af, bl, rfl, h⟩

theorem StackRel.nil {q l} (h : StackRel P q [] l) : l = [] := by
  cases l with
  | nil => rfl
  | cons af bl => cases h

theorem StackRel.mem {q} : ∀ {fs l}, StackRel P q fs l → ∀ af, af ∈ l → ∃ fr, fr ∈ fs ∧ FrameRel P q fr af
  | [], [], _, _, m => by cases m
  | fr :: fs, af :: l, h, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨fr, .head _, h.1⟩
    · obtain ⟨y, i, r⟩ := StackRel.mem h.2 x m; exact ⟨y, .tail _ i, r⟩

variable {s : State} {A : AS}

/-- The running frame of a task. -/
theorem Rel.top (r : Rel P s A) {t fr below} (st : (s.tasks t).stack = fr :: below) :
    ∃ af bl U, (A.tasks t).stack = af :: bl ∧ FrameRel P (s.tasks t).self.isSome fr af ∧ StackRel P (s.tasks t).self.isSome below bl ∧
      fr.susp = none ∧ af.U = mem U ∧ checkOps P fr.F fr.h U fr.rest fr.term = true := by
  have x := (r.tasks t)
  have y := x.stack; rw [st] at y
  obtain ⟨af, bl, e, f, g⟩ := y.cons
  have sn := x.top fr below st
  obtain ⟨U, eU, c⟩ := f.code
  unfold Code at c; rw [sn] at c
  exact ⟨af, bl, U, e, f, g, sn, eU, c⟩

/-- The relation after a step that changes only task `t`. -/
theorem Rel.upd (r : Rel P s A) {t : Nat} {T : Task} {B : AT} {s' : State} {A' : AS} (hh : A'.heap = s'.heap) (hn : A'.hn = s'.hn)
    (hg : A'.glob = s'.glob) (ht : A'.tn = s'.tn) (e : s'.tasks = upd s.tasks t T) (e' : A'.tasks = upd A.tasks t B)
    (n : TaskRel P T B) : Rel P s' A' := by
  refine ⟨hh, hn, hg, ht, fun t' => ?_⟩
  rw [e, e']
  by_cases c : t' = t
  · subst c; rw [upd_same, upd_same]; exact n
  · rw [upd_ne c, upd_ne c]; exact r.tasks t'

theorem live_run {fr : Frame} (sn : fr.susp = none) : Live fr = LiveAt fr.F fr.h fr.rest fr.term := by
  funext v; unfold Live; rw [sn]

theorem blk_ok (po : ProgOk P) {q fr af} (f : FrameRel P q fr af) (b : Nat) :
    handlerVars fr.F (fr.F.block b).handler = true ∧
      checkOps P fr.F (fr.F.block b).handler (fr.F.block b).inn (fr.F.block b).ops (fr.F.block b).term = true := by
  have := (po.funcs _ _ f.prog).blocks b
  unfold checkBlock at this; simpa only [Bool.and_eq_true] using this

/-! ## Steps -/

theorem good_op (po : ProgOk P) (g : Good P s) {t fr below op rest l} (st : (s.tasks t).stack = fr :: below)
    (er : fr.rest = op :: rest) (e : Exec s.glob fr.F op (fr.ls s) l) :
    Good P { s with
      heap := l.heap, hn := l.hn
      tasks := upd s.tasks t { s.tasks t with stack := { fr with rest, val := l.val, opn := l.opn } :: below } } := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  have bo := (po.funcs _ _ f.prog).blocks
  rw [er] at c
  obtain ⟨c1, _, c3⟩ := checkOps_cons.1 c
  have x := exec_ok (P := P) (op := op) (U := U) (l := l) h sa eU (L := Live { fr with rest, val := l.val, opn := l.opn })
    (by rw [f.F]; exact c1)
    (fun v m => by rw [f.L, live_run sn, er]; exact .use m)
    (fun q => by rw [f.F]; exact (f.q (by rw [← (r.tasks t).self]; exact q)).2 op (by rw [er]; exact .head _))
    (fun v l n => by
      rw [live_run (by exact sn)] at l
      rw [f.L, live_run sn, er]; exact .skip n l)
    (fun v l => by
      rw [live_run (by exact sn)] at l
      rw [f.F]; exact live_mem bo l _ c3)
    (by rw [f.F, r.glob, r.heap, r.hn, f.val, f.opn]; exact e)
  obtain ⟨A', af', x⟩ := x
  refine ⟨A', x.inv, r.upd x.heap x.hn (x.glob.trans r.glob) (x.tn.trans r.tn) rfl x.tasks ?_⟩
  have rt := r.tasks t
  refine ⟨rt.self, rt.more, rt.handle, ⟨?_, fb⟩, fun fr' fs e => by cases e; exact sn⟩
  refine ⟨x.F.trans f.F, x.val, x.opn, x.L, x.dst.trans f.dst, f.prog, f.hv, fun q => ⟨(f.q q).1, fun op m => (f.q q).2 op (by rw [er]; exact .tail _ m)⟩,
    ⟨after P fr.F U op, by rw [x.U, f.F], ?_⟩⟩
  unfold Code; simp only [sn]; exact c3

/-- A frame at the start of a function. -/
theorem start_rel (po : ProgOk P) {f G val I q} (eG : P.funcs[f]? = some G) (hq : q = true → isQuiet P f = true) :
    FrameRel P q (Frame.start f G val) (AF.start G val I) := by
  have := (po.funcs _ _ eG).blocks 0
  unfold checkBlock at this; simp only [Bool.and_eq_true] at this
  exact ⟨rfl, rfl, rfl, rfl, rfl, eG, this.1, fun q => ⟨hq q, po.quiet f G eG (hq q) 0⟩, ⟨_, rfl, this.2⟩⟩

theorem good_call (po : ProgOk P) (g : Good P s) {t fr below d f as rest G} (st : (s.tasks t).stack = fr :: below)
    (er : fr.rest = .call d f as :: rest) (eG : P.funcs[f]? = some G) :
    Good P (s.setTask t { s.tasks t with
        stack := Frame.start f G (bind G.params as fr.val) :: { fr with rest, susp := some d } :: below }) := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, fr', fb, sn, eU, c⟩ := r.top st
  have bo := (po.funcs _ _ fr'.prog).blocks
  rw [er] at c
  obtain ⟨c1, c2, c3⟩ := checkOps_cons.1 c
  simp only [opOk, eG, Bool.and_eq_true] at c1
  have lv : ∀ v, Live { fr with rest, susp := some d } v →
      (d ≠ some v ∧ LiveAt fr.F fr.h rest fr.term v) ∨ ∃ H, fr.h = some H ∧ LiveB fr.F H v := fun v l => l
  obtain ⟨nx, I, I', h'⟩ := call_ok (P := P) (d := d) (f := f) (as := as) (L := Live { fr with rest, susp := some d }) h sa eU eG (po.funcs _ _ eG)
    (by rw [fr'.F]; exact c1.1) (by rw [fr'.F]; exact c1.2)
    (fun v m => by rw [fr'.L, live_run sn, er]; exact .use m)
    (fun v l => by
      rw [fr'.L, live_run sn, er]
      rcases lv v l with ⟨n, l⟩ | ⟨H, eh, l⟩
      · exact .skip n l
      · rw [eh]; exact .opThrows l)
    (fun v l => by
      rw [fr'.F]
      rcases lv v l with ⟨n, l⟩ | ⟨H, eh, l⟩
      · have := live_mem bo l _ c3
        exact mem_remove.2 ((mem_after.1 this).resolve_right n)
      · rw [eh] at c2; exact mem_sub c2 (live_block bo l))
  refine ⟨_, h', r.upd r.heap r.hn r.glob r.tn rfl rfl ?_⟩
  have rt := r.tasks t
  refine ⟨rt.self, rt.more, rt.handle, ⟨?_, ?_, fb⟩, fun fr' fs e => by cases e; rfl⟩
  · have q : (s.tasks t).self.isSome = true → isQuiet P f = true := by
      intro q; exact (fr'.q q).2 (.call d f as) (by rw [er]; exact .head _)
    rw [fr'.val]; exact start_rel po eG q
  · refine ⟨fr'.F, fr'.val, fr'.opn, rfl, rfl, fr'.prog, fr'.hv, fun q => ⟨(fr'.q q).1, fun op m => (fr'.q q).2 op (by rw [er]; exact .tail _ m)⟩,
      ⟨remove U (opKill P fr.F (.call d f as)), by rw [fr'.F]; rfl, ?_⟩⟩
    exact ⟨c3, c2⟩

theorem good_spawn (po : ProgOk P) (g : Good P s) {t fr below d f as rest G} (st : (s.tasks t).stack = fr :: below)
    (er : fr.rest = .spawn d f as :: rest) (eG : P.funcs[f]? = some G) :
    Good P { s with
        heap := upd s.heap s.hn {}
        hn := s.hn + 1
        tn := s.tn + 1
        tasks := upd (upd s.tasks t { s.tasks t with stack := { fr with rest, val := upd fr.val d [s.hn] } :: below })
          s.tn { stack := [Frame.start f G (bind G.params as fr.val)], handle := some s.hn } } := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, fr', fb, sn, eU, c⟩ := r.top st
  have bo := (po.funcs _ _ fr'.prog).blocks
  rw [er] at c
  obtain ⟨c1, c2, c3⟩ := checkOps_cons.1 c
  have rt := r.tasks t
  have ns : (s.tasks t).self = none := by
    cases e : (s.tasks t).self with
    | none => rfl
    | some o =>
      have := (fr'.q (by rw [e]; rfl)).2 (.spawn d f as) (by rw [er]; exact .head _)
      cases this
  obtain ⟨A', I, af', h', x1, x2, x3, x4, x5, y1, y2, y3, y4, y5, y6⟩ := spawn_ok (P := P) (d := d) (f := f) (as := as)
    (L := Live { fr with rest, val := upd fr.val d [s.hn] }) h sa eU eG (po.funcs _ _ eG)
    (by rw [fr'.F]; exact c1) (by rw [rt.self]; exact ns)
    (fun v m => by rw [fr'.L, live_run sn, er]; exact .use m)
    (fun v l n => by
      rw [live_run (by exact sn)] at l
      rw [fr'.L, live_run sn, er]; exact .skip (fun e => n (Option.some.inj e)) l)
    (fun v l => by
      rw [live_run (by exact sn)] at l
      rw [fr'.F]; exact live_mem bo l _ c3)
  refine ⟨A', h', ⟨by rw [x1, r.heap, r.hn], by rw [x2, r.hn], by rw [x3, r.glob], by rw [x4, r.tn], fun t' => ?_⟩⟩
  rw [x5, r.tn]
  by_cases e : t' = s.tn
  · subst e; simp only [upd_same]
    refine ⟨rfl, rfl, by rw [r.hn], ⟨?_, trivial⟩, fun _ _ e => by cases e; rfl⟩
    rw [fr'.val]; exact start_rel po eG (fun q => by cases q)
  · simp only [upd_ne e]
    by_cases e : t' = t
    · subst e; simp only [upd_same]
      refine ⟨rt.self, rt.more, rt.handle, ⟨?_, fb⟩, fun _ _ e => by cases e; exact sn⟩
      refine ⟨y1.trans fr'.F, by rw [y2, fr'.val, r.hn], y3.trans fr'.opn, y5, y6.trans fr'.dst, fr'.prog, fr'.hv,
        fun q => ⟨(fr'.q q).1, fun op m => (fr'.q q).2 op (by rw [er]; exact .tail _ m)⟩, ⟨_, by rw [y4, fr'.F], ?_⟩⟩
      unfold Code; simp only [sn]; exact c3
    · simp only [upd_ne e]; exact r.tasks t'

theorem good_goto (po : ProgOk P) (g : Good P s) {t fr below bs b} (st : (s.tasks t).stack = fr :: below)
    (er : fr.rest = []) (et : fr.term = .goto bs) (mb : b ∈ bs) :
    Good P (s.setTask t { s.tasks t with stack := fr.goto b :: below }) := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  have bo := (po.funcs _ _ f.prog).blocks
  rw [er, et] at c
  simp only [checkOps, termOk, Bool.and_eq_true, List.all_eq_true] at c
  have h' := h.assign sa none [] (mem (fr.F.block b).inn) (LiveB fr.F b) (fun _ e => by cases e)
    (fun v m _ => by rw [eU]; exact mem_sub (c.1 b mb) m)
    (fun v l _ => by rw [f.L, live_run sn, er, et]; exact .goto mb l) (fun v l => live_block bo l) (fun _ e => by cases e)
  refine ⟨_, h', r.upd r.heap r.hn r.glob r.tn rfl rfl ?_⟩
  have rt := r.tasks t
  have bk := blk_ok po f b
  refine ⟨rt.self, rt.more, rt.handle, ⟨?_, fb⟩, fun _ _ e => by cases e; rfl⟩
  exact ⟨f.F, f.val, f.opn, rfl, f.dst.trans sn, f.prog, bk.1, fun q => ⟨(f.q q).1, po.quiet _ _ f.prog (f.q q).1 b⟩, ⟨_, rfl, bk.2⟩⟩

theorem good_ret (po : ProgOk P) (g : Good P s) {t fr lo below v d rs} (st : (s.tasks t).stack = fr :: lo :: below)
    (er : fr.rest = []) (et : fr.term = .ret v) (sl : lo.susp = some d)
    (sub : ∀ a, a ∈ rs → a ∈ optVal fr.val v) (fil : ∀ d', d = some d' → Fil lo.F d' s.heap rs) :
    Good P (s.setTask t { s.tasks t with stack := { lo with val := setOpt lo.val d rs, susp := none } :: below }) := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  obtain ⟨al, bl, rfl, fl, fb⟩ := fb.cons
  have bo := (po.funcs _ _ fl.prog).blocks
  rw [er, et] at c
  simp only [checkOps, Bool.and_eq_true] at c
  obtain ⟨U1, eU1, cl⟩ := fl.code
  unfold Code at cl; rw [sl] at cl
  have ll : ∀ v, al.L v ↔ (d ≠ some v ∧ LiveAt lo.F lo.h lo.rest lo.term v) ∨ ∃ H, lo.h = some H ∧ LiveB lo.F H v := by
    intro v; rw [fl.L]; unfold Live; rw [sl]
  obtain ⟨inst, h'⟩ := ret_ok (P := P) (rs := rs) (d := d) (U' := mem (insertOpt U1 d)) (L := LiveAt lo.F lo.h lo.rest lo.term) h sa
    (by rw [f.F]; exact c.1) (fun w e => by rw [f.L, live_run sn, er, et, e]; exact .ret) (by rw [f.val]; exact sub)
    (fl.dst.trans sl) (by rw [fl.F, r.heap]; exact fil)
    (fun v m n => by rw [eU1]; exact (mem_insertOpt.1 m).resolve_right n)
    (fun v l n => (ll v).2 (.inl ⟨n, l⟩)) (fun v l => live_mem bo l _ cl.1)
  refine ⟨_, h', r.upd r.heap r.hn r.glob r.tn rfl rfl ?_⟩
  have rt := r.tasks t
  refine ⟨rt.self, rt.more, rt.handle, ⟨?_, fb⟩, fun _ _ e => by cases e; rfl⟩
  exact ⟨fl.F, by show setOpt al.val d rs = _; rw [fl.val], fl.opn, rfl, rfl, fl.prog, fl.hv, fl.q, ⟨_, rfl, cl.1⟩⟩

theorem good_finish (g : Good P s) {t fr v rs} (st : (s.tasks t).stack = [fr])
    (er : fr.rest = []) (et : fr.term = .ret v) (sub : ∀ a, a ∈ rs → a ∈ optVal fr.val v) :
    Good P { s with
        heap := match (s.tasks t).handle with
          | some h => upd s.heap h { s.heap h with res := rs, done := true }
          | none => s.heap
        tasks := upd s.tasks t { s.tasks t with stack := [] } } := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  have rt := r.tasks t
  cases fb.nil
  rw [er, et] at c
  simp only [checkOps, Bool.and_eq_true] at c
  have tr : TaskRel P { s.tasks t with stack := [] } { A.tasks t with stack := [] } :=
    ⟨rt.self, rt.more, rt.handle, trivial, fun _ _ e => by cases e⟩
  cases eh : (s.tasks t).handle with
  | none => exact ⟨_, h.pop sa, r.upd r.heap r.hn r.glob r.tn rfl rfl tr⟩
  | some hd =>
    obtain ⟨inst, h'⟩ := finish_ok (P := P) (rs := rs) h sa (by rw [f.F]; exact c.1) (fun w e => by rw [f.L, live_run sn, er, et, e]; exact .ret)
      (by rw [f.val]; exact sub) (rt.handle.trans eh)
    exact ⟨_, h', r.upd (by simp only [r.heap]) r.hn r.glob r.tn rfl rfl tr⟩

/-- What a frame knows about its handler. -/
def Catch (fr : Frame) (af : AF) : Prop :=
  ∀ H, fr.h = some H → (∀ v, mem (fr.F.block H).inn v → af.U v) ∧ ∀ v, LiveB fr.F H v → af.L v

theorem catch_wait {q fr af d} (f : FrameRel P q fr af) (e : fr.susp = some d) : Catch fr af := by
  intro H eh
  obtain ⟨U, eU, c⟩ := f.code
  unfold Code at c; rw [e] at c
  refine ⟨fun v m => ?_, fun v l => ?_⟩
  · have := c.2; rw [eh] at this; rw [eU]; exact mem_sub this m
  · rw [f.L]; unfold Live; rw [e]; exact .inr ⟨H, eh, l⟩

/-- An exception ends some frames. -/
theorem unwind_ok (po : ProgOk P) {slf q} : ∀ (fs : List Frame) (l : List AF), StackRel P q fs l → StackOk A slf l →
    (∀ fr fs' af l', fs = fr :: fs' → l = af :: l' → Catch fr af) →
    ∃ l', StackRel P q (unwind fs) l' ∧ StackOk A slf l' ∧ (∀ af, af ∈ l' → ∃ af0, af0 ∈ l ∧ af0.I = af.I) ∧
      (∀ fr bl, unwind fs = fr :: bl → fr.susp = none)
  | [], l, sr, _, _ => ⟨[], trivial, trivial, List.forall_mem_nil _, fun fr bl (e : [] = fr :: bl) => List.noConfusion e⟩
  | fr :: fs, [], sr, _, _ => sr.elim
  | fr :: fs, af :: l, sr, ok, ca => by
    have ca := ca fr fs af l rfl rfl
    have f := sr.1
    unfold unwind
    cases eh : fr.h with
    | some H =>
      have hv := f.hv; rw [eh] at hv
      have bk := blk_ok po f H
      refine ⟨af.catch H :: l, ⟨⟨f.F, f.val, rfl, ?_, rfl, f.prog, bk.1, fun q => ⟨(f.q q).1, po.quiet _ _ f.prog (f.q q).1 H⟩,
        ⟨(fr.F.block H).inn, ?_, bk.2⟩⟩, sr.2⟩, ⟨?_, ok.2.1, ok.2.2.1, ok.2.2.2⟩, ?_, fun _ _ e => by cases e; rfl⟩
      · show LiveB af.F H = _; rw [f.F]; rfl
      · show mem (af.F.block H).inn = _; rw [f.F]
      · refine catch_ok (by rw [f.F]; exact (po.funcs _ _ f.prog).blocks) ok.1 (by rw [f.F]; exact hv) ?_ ?_
        · rw [f.F]; exact (ca H eh).1
        · rw [f.F]; exact (ca H eh).2
      · intro x m
        rcases List.mem_cons.1 m with rfl | m
        · exact ⟨af, .head _, rfl⟩
        · exact ⟨x, .tail _ m, rfl⟩
    | none =>
      obtain ⟨l', a, b, c, d⟩ := unwind_ok po fs l sr.2 ok.2.2.2 (by
        intro fr' fs' af' l' e e'
        subst e; subst e'
        obtain ⟨d, ed, _⟩ := ok.2.2.1
        exact catch_wait sr.2.1 (sr.2.1.dst.symm.trans ed))
      exact ⟨l', a, b, fun x m => by obtain ⟨y, i, e⟩ := c x m; exact ⟨y, .tail _ i, e⟩, d⟩

theorem good_throw (po : ProgOk P) (g : Good P s) {t fr below} (st : (s.tasks t).stack = fr :: below)
    (tt : fr.rest = [] → fr.term = .throw) :
    Good P (s.setTask t { s.tasks t with stack := unwind (fr :: below) }) := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  have rt := r.tasks t
  have k := h.tk t; rw [sa] at k
  obtain ⟨l', a, b, e, d⟩ := unwind_ok po (fr :: below) (af :: bl) ⟨f, fb⟩ k (by
    intro fr' fs' af' l' e e'
    cases e; cases e'
    intro H eh
    rw [f.L, live_run sn, eU, eh]
    rw [eh] at c
    cases er : fr.rest with
    | nil =>
      rw [er, tt er] at c; simp only [checkOps, Bool.and_eq_true] at c
      rw [tt er]
      exact ⟨fun v m => mem_sub c.2 m, fun v l => .throw l⟩
    | cons op ops =>
      rw [er] at c
      exact ⟨fun v m => (mem_remove.1 (mem_sub (checkOps_cons.1 c).2.1 m)).1, fun v l => .opThrows l⟩)
  exact ⟨_, h.setStack t l' b (by rw [sa]; exact e), r.upd r.heap r.hn r.glob r.tn rfl rfl ⟨rt.self, rt.more, rt.handle, a, d⟩⟩

/-! ## The collector and finalizers -/

theorem Rel.marked (r : Rel P s A) {M} (m : Marked s M) : AMarked A M where
  live t af v a i l p av := by
    obtain ⟨fr, j, f⟩ := (r.tasks t).stack.mem af i
    refine m.live t fr v a j (by rw [← f.L]; exact l) ?_ (by rw [← f.val]; exact av)
    unfold AF.isPtr Func.isPtr at p; rw [f.F] at p; simpa using p
  opn t af k a i o av := by
    obtain ⟨fr, j, f⟩ := (r.tasks t).stack.mem af i
    exact m.opn t fr k a j (by rw [← f.opn]; exact o) (by rw [← f.val]; exact av)
  glob := by rw [r.glob]; exact m.glob
  more t a e n := m.more t a (by rw [← (r.tasks t).self]; exact e) (by rw [← (r.tasks t).more]; exact n)
  closed := by rw [r.heap]; exact m.closed

theorem good_collect (g : Good P s) {M a} (m : Marked s M) (fi : ∀ o, (s.heap o).fins ≠ [] → M o) (n : ¬ M a) (lt : a < s.hn) :
    Good P { s with heap := upd s.heap a { s.heap a with collected := true } } := by
  obtain ⟨A, h, r⟩ := g
  exact ⟨_, h.collect (r.marked m) (by rw [r.heap]; exact fi) n (by rw [r.hn]; exact lt), by simp only [r.heap], r.hn, r.glob, r.tn, r.tasks⟩

/-- Start the finalizers of `o`. -/
theorem fin_start (h : Inv P A) (r : Rel P s A) {o} (nf : (s.heap o).fins ≠ []) (nn : ∀ k, ¬ A.N k o) :
    Good P { s with
      heap := upd s.heap o { s.heap o with fins := [] }
      tn := s.tn + 1
      tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } } := by
  have nf' : (A.heap o).fins ≠ [] := by rw [r.heap]; exact nf
  obtain ⟨f0, m0⟩ := List.exists_mem_of_ne_nil _ nf'
  have so := (h.fn o f0 m0).1
  have lt : o < A.hn := by
    apply Classical.byContradiction; intro c
    rw [h.un o (Nat.le_of_not_lt c)] at m0; cases m0
  have cases_o : ∀ (Q : Obj → Prop) a, (a = o → Q { A.heap o with fins := [] }) → (a ≠ o → Q (A.heap a)) →
      Q (Borrowck.upd A.heap o { A.heap o with fins := [] } a) := by
    intro Q a x y; by_cases e : a = o
    · subst e; rw [upd_same]; exact x rfl
    · rw [upd_ne e]; exact y e
  have h1 := h.flags (Borrowck.upd A.heap o { A.heap o with fins := [] })
    { fields := fun a => cases_o (fun x => x.fields = (A.heap a).fields) a (fun e => by rw [e]) (fun _ => rfl)
      res := fun a => cases_o (fun x => x.res = (A.heap a).res) a (fun e => by rw [e]) (fun _ => rfl)
      slots := fun a => cases_o (fun x => x.slots = (A.heap a).slots) a (fun e => by rw [e]) (fun _ => rfl)
      shared := fun a => cases_o (fun x => x.shared = (A.heap a).shared) a (fun e => by rw [e]) (fun _ => rfl)
      size := fun a => cases_o (fun x => x.size = (A.heap a).size) a (fun e => by rw [e]) (fun _ => rfl) }
    (fun a le => upd_ne (fun e => absurd lt (by rw [← e]; exact Nat.not_lt.2 le)))
    (fun a => cases_o (fun x => x.released = true → _) a (fun e x => .inl (by rw [e]; exact x)) (fun _ x => .inl x))
    (fun a f => cases_o (fun x => f ∈ x.fins → _) a (fun e x => by cases x) (fun _ x => .inl x))
    (fun a m => cases_o (fun x => x.collected = false) a (fun e => by have := h.m4 a m; rw [e] at this; exact this) (fun _ => h.m4 a m))
  have h2 := h1.newTask { self := some o, more := (A.heap o).fins } rfl (fun a e => by
      cases e
      refine ⟨?_, ?_, lt, nn, h.m2 o nf', fun t e => nf' (h.sf t o e).2.1⟩
      · unfold AS.sh; simp only [upd_same]; exact so
      · simp only [upd_same])
    rfl (fun f m => (h.fn o f m).2)
  refine ⟨_, h2, ⟨by simp only [r.heap], r.hn, r.glob, by simp only [r.tn], fun t => ?_⟩⟩
  simp only [r.tn, r.heap]
  by_cases e : t = s.tn
  · subst e; rw [upd_same, upd_same]; exact ⟨rfl, rfl, rfl, trivial, fun _ _ e => by cases e⟩
  · rw [upd_ne e, upd_ne e]; exact r.tasks t

theorem Rel.withN (r : Rel P s A) (N') : Rel P s { A with N := N' } := ⟨r.heap, r.hn, r.glob, r.tn, r.tasks⟩

theorem good_finGC (g : Good P s) {M o} (m : Marked s M) (n : ¬ M o) (nf : (s.heap o).fins ≠ []) :
    Good P { s with
      heap := upd s.heap o { s.heap o with fins := [] }
      tn := s.tn + 1
      tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } } := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨f0, m0⟩ := List.exists_mem_of_ne_nil _ nf
  obtain ⟨N', h', nn⟩ := h.unmarked (r.marked m) n (h.fn o f0 (by rw [r.heap]; exact m0)).1
  exact fin_start h' (r.withN N') nf nn

theorem good_finRel (g : Good P s) {o} (rl : (s.heap o).released = true) (nf : (s.heap o).fins ≠ []) :
    Good P { s with
      heap := upd s.heap o { s.heap o with fins := [] }
      tn := s.tn + 1
      tasks := upd s.tasks s.tn { self := some o, more := (s.heap o).fins } } := by
  obtain ⟨A, h, r⟩ := g
  obtain ⟨N', h', nb⟩ := h.refine
  refine fin_start h' (r.withN N') nf (fun k n => ?_)
  have x := h.rl o (by rw [r.heap]; exact rl)
  rcases (nb k o n).2 with y | ⟨t, af, q, m, _, e⟩ | ⟨_, c, i, f, e⟩
  · exact x.1 y
  · exact x.2.1 t af q m e
  · exact x.2.2 c i f e

theorem fin_frame (po : ProgOk P) (h : Inv P A) {t : Nat} {o : Addr} {f : Nat} {G : Func} (sl : (A.tasks t).self = some o) (m : A.M o)
    (eG : P.funcs[f]? = some G) (fs : finSig G = true) {τ nx} (lt : A.next < nx) :
    FrameOk (A.later τ A.tn nx) (some o) []
      (AF.start G (finArg G o) (fun g => (A.next, g))) := by
  have sf := h.sf t o sl
  have fo := po.funcs _ _ eG
  unfold finSig at fs
  split at fs
  · next p ep =>
    simp only [Bool.and_eq_true, beq_iff_eq] at fs
    obtain ⟨⟨kp, fp⟩, _⟩ := fs
    have key : ∀ {v x}, x ∈ finArg G o v → v = p ∧ x = o := by
      intro v x i
      unfold finArg at i; rw [ep] at i
      by_cases e : v = p
      · subst e; simp only [upd_same] at i; exact ⟨rfl, List.mem_singleton.1 i⟩
      · simp only [upd_ne e] at i; cases i
    have rp : G.reg p ≠ 0 := by intro z; exact notFin_of_zero z fp
    constructor
    · intro v x i; rw [(key i).2]; exact sf.2.2
    · intro v l; exact live_block fo.blocks l
    · intro v x _ i
      obtain ⟨rfl, rfl⟩ := key i
      refine ⟨fun z => absurd z rp, fun _ => .inr rfl, fun _ n => absurd fp n, fun q => ?_⟩
      have q : (G.kind v).isPtr = true := q
      rw [kp] at q; cases q
    · intro v x _ i K n e
      obtain ⟨rfl, rfl⟩ := key i
      have e : G.kind v = _ := e
      rw [kp] at e; cases e
    · intro k o; cases o
    · intro k u e
      have := fo.entry k u; rw [ep] at this; cases List.mem_singleton.1 this
      have e : G.kind p = _ := e
      rw [kp] at e; cases e
    · intro r r' n e; exact absurd (congrArg Prod.snd e) n
    · intro r; exact lt
    · intro v x _ _ i; rw [(key i).2]; exact m
    · intro k a o; cases o
    · intro v x _ s i
      obtain ⟨rfl, rfl⟩ := key i
      exact absurd (s fp) sf.1
  · cases fs

theorem good_finNext (po : ProgOk P) (g : Good P s) {t o f fs G} (st : (s.tasks t).stack = []) (sl : (s.tasks t).self = some o)
    (mo : (s.tasks t).more = f :: fs) (eG : P.funcs[f]? = some G) :
    Good P (s.setTask t { s.tasks t with
      more := fs
      stack := [Frame.start f G (finArg G o)] }) := by
  obtain ⟨A, h, r⟩ := g
  have rt := r.tasks t
  have sa : (A.tasks t).stack = [] := by have := rt.stack; rw [st] at this; exact this.nil
  have sl' := rt.self.trans sl
  have mo' := rt.more.trans mo
  have isf := h.fm t f (by rw [mo']; exact .head _)
  have m := h.m3 t o sl' (by rw [mo']; exact List.cons_ne_nil _ _)
  have lt : t < A.tn := by
    apply Classical.byContradiction; intro c
    have := h.emp t (Nat.le_of_not_lt c); rw [this] at sl'; cases sl'
  unfold isFinalizer at isf; rw [eG] at isf; simp only [Bool.and_eq_true] at isf
  have fo := fin_frame (τ := A.tasks) po h sl' m eG isf.2 (Nat.lt_succ_self _)
  obtain ⟨h1, fr⟩ := h.bump
  have h2 := h1.push (t := t) lt (AF.start G (finArg G o) (fun g => (A.next, g))) (by
    show StackOk _ _ (_ :: (A.tasks t).stack)
    rw [sa]; rw [show ({ A with next := A.next + 1 } : AS).tasks t = A.tasks t from rfl, sl']
    exact ⟨fo, List.forall_mem_nil _, trivial, trivial⟩) (fun g => .inl (fr g))
  simp only [sa] at h2
  have h3 := h2.setTasks (upd A.tasks t { A.tasks t with more := fs, stack := [AF.start G (finArg G o) (fun g => (A.next, g))] })
    (fun t' => by
      have := h2.tk t'
      by_cases e : t' = t
      · subst e; simp only [upd_same] at this ⊢; exact this
      · simp only [upd_ne e] at this ⊢; exact this)
    (fun t' af i => by
      by_cases e : t' = t
      · subst e; simp only [upd_same] at i ⊢; exact ⟨af, i, rfl⟩
      · simp only [upd_ne e] at i ⊢; exact ⟨af, i, rfl⟩)
    (fun t' => by
      by_cases e : t' = t
      · subst e; simp only [upd_same]
      · simp only [upd_ne e])
    (fun t' => by
      by_cases e : t' = t
      · subst e; simp only [upd_same]
      · simp only [upd_ne e])
    (fun t' f' i => by
      by_cases e : t' = t
      · subst e; simp only [upd_same] at i ⊢; rw [mo']; exact .tail _ i
      · simp only [upd_ne e] at i ⊢; exact i)
  refine ⟨_, h3, r.upd r.heap r.hn r.glob r.tn rfl rfl ⟨rt.self, rfl, rt.handle, ⟨start_rel po eG (fun _ => isf.1), trivial⟩, fun _ _ e => by cases e; rfl⟩⟩

/-! ## No errors -/

/-- What is known about an object that a task is about to access. -/
theorem Good.touch (h : Inv P A) (r : Rel P s A) {t fr op a w} (i : s.at t fr op) (tc : Touch fr.F (fr.ls s) op a w) :
    a < A.hn ∧ A.M a ∧ (A.sh a ∨ (A.tasks t).self = some a ∨
      ((∃ af q, af ∈ (A.tasks t).stack ∧ A.inst a = af.I q) ∧ A.N (A.tasks t).self.isSome a)) ∧ (w = true → ¬ A.sh a) := by
  obtain ⟨below, rest, st, er⟩ := i
  obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
  rw [er] at c
  have ok := (checkOps_cons.1 c).1
  have lk : ∀ {v x}, v ∈ op.uses → x ∈ fr.val v → Look A (A.tasks t).self bl af v x := by
    intro v x m i
    exact h.look sa (by rw [f.L, live_run sn, er]; exact .use m) (by rw [f.val]; exact i)
  have gen : ∀ {v x}, Look A (A.tasks t).self bl af v x → x < A.hn ∧ A.M x ∧ (A.sh x ∨ (A.tasks t).self = some x ∨
      ((∃ af q, af ∈ (A.tasks t).stack ∧ A.inst x = af.I q) ∧ A.N (A.tasks t).self.isSome x)) := by
    intro v x l
    refine ⟨l.lt, l.m, ?_⟩
    by_cases z : af.F.reg v = 0
    · exact .inl (l.ty.zero z)
    · by_cases fi : af.fin v
      · exact (l.ty.self fi).imp id .inl
      · rcases l.ty.inst z fi with y | y
        · exact .inl y
        · exact .inr (.inr ⟨⟨af, _, by rw [sa]; exact .head _, y⟩, l.n (fun x => absurd x fi)⟩)
  have use : ∀ {v x}, v ∈ op.uses → x ∈ fr.val v → (w = true → ¬ A.sh x) → x < A.hn ∧ A.M x ∧ (A.sh x ∨ (A.tasks t).self = some x ∨
      ((∃ af q, af ∈ (A.tasks t).stack ∧ A.inst x = af.I q) ∧ A.N (A.tasks t).self.isSome x)) ∧ (w = true → ¬ A.sh x) := by
    intro v x m i n
    have y := gen (lk m i); exact ⟨y.1, y.2.1, y.2.2, n⟩
  have nsh : ∀ {x}, (s.heap x).shared = false → w = true → ¬ A.sh x := by
    intro x e _; unfold AS.sh; rw [r.heap, e]; exact Bool.false_ne_true
  have rd : w = false → w = true → ¬ A.sh a := by intro x y; rw [x] at y; cases y
  cases tc with
  | load i => exact use (.head _) i (rd rfl)
  | read i => exact use (.head _) i (rd rfl)
  | write i e => exact use (.head _) i (nsh e)
  | store i e => exact use (.head _) i (nsh e)
  | storeAtomic i _ => exact use (.head _) i (rd rfl)
  | join i => exact use (.head _) i (rd rfl)
  | send i => exact use (.head _) i (rd rfl)
  | recv i => exact use (.head _) i (rd rfl)
  | ptr i => exact use (.head _) i (rd rfl)
  | fin i e => exact use (.head _) i (nsh e)
  | @pacc p off len w a i =>
    refine use (.head _) i (fun ew => ?_)
    subst ew
    simp only [opOk, Bool.and_eq_true, Bool.not_true, Bool.false_or] at ok
    have l := lk (.head _) i
    refine (l.ty.ptr ?_).2 (by rw [f.F]; exact ok.2)
    unfold AF.isPtr Func.isPtr; rw [f.F]
    have := ok.1.2
    split at this
    · next e => rw [e]; rfl
    · cases this
  | @release id vs a o =>
    simp only [opOk, List.all_eq_true, Bool.and_eq_true] at ok
    have key : a < A.hn ∧ A.M a ∧ ¬ A.sh a ∧ (∃ q, A.inst a = af.I q) ∧ A.N (A.tasks t).self.isSome a := by
      clear rd
      induction o with
      | base i e =>
        obtain ⟨v, m, i⟩ := i
        have l := lk m i
        have o := (ok v m).2
        have nf : ¬ af.fin v := by unfold AF.fin; rw [f.F]; exact notFin_of_owned o
        have ns := nsh e rfl
        exact ⟨l.lt, l.m, ns, ⟨_, (l.ty.inst (by rw [f.F]; exact (owned_modes o).1) nf).resolve_left ns⟩, l.n (fun x => absurd x nf)⟩
      | step _ e e' ih =>
        have e : Edge1 s.heap _ _ := e
        rw [← r.heap] at e
        have ns := nsh e' rfl
        obtain ⟨a1, a2, a3, ⟨q, a4⟩, a5⟩ := ih
        exact ⟨h.e1 _ _ (.inl e), h.m1 _ _ a2 (.inl e), ns, ⟨q, ((h.e3 _ _ a3 e).resolve_left ns).trans a4⟩, h.n1 _ _ _ a5 e⟩
    exact ⟨key.1, key.2.1, .inr (.inr ⟨key.2.2.2.1.elim fun q e => ⟨af, q, by rw [sa]; exact .head _, e⟩, key.2.2.2.2⟩), fun _ => key.2.2.1⟩

theorem good_step (po : ProgOk P) (g : Good P s) {c} (st : Step P (.ok s) c) : ∃ s', c = .ok s' ∧ Good P s' := by
  cases st with
  | op a b e => exact ⟨_, rfl, good_op po g a b e⟩
  | call a b e => exact ⟨_, rfl, good_call po g a b e⟩
  | spawn a b e => exact ⟨_, rfl, good_spawn po g a b e⟩
  | goto a b e m => exact ⟨_, rfl, good_goto po g a b e m⟩
  | ret a b c d e f => exact ⟨_, rfl, good_ret po g a b c d e f⟩
  | finish a b c d => exact ⟨_, rfl, good_finish g a b c d⟩
  | throw a b => exact ⟨_, rfl, good_throw po g a b⟩
  | collect a b c d => exact ⟨_, rfl, good_collect g a b c d⟩
  | finGC a b c => exact ⟨_, rfl, good_finGC g a b c⟩
  | finRel a b => exact ⟨_, rfl, good_finRel g a b⟩
  | finNext a b c d => exact ⟨_, rfl, good_finNext po g a b c d⟩
  | errCollected i tc c =>
    obtain ⟨A, h, r⟩ := g
    have x := Good.touch h r i tc
    have := h.m4 _ x.2.1; rw [r.heap, c] at this; cases this
  | errReleased i tc c n =>
    obtain ⟨A, h, r⟩ := g
    have x := Good.touch h r i tc
    have y := h.rl _ (by rw [r.heap]; exact c)
    rcases x.2.2.1 with x | x | ⟨⟨af, q, m, e⟩, _⟩
    · exact absurd x y.1
    · exact absurd ((r.tasks _).self.symm.trans x) n
    · exact absurd e (y.2.1 _ af q m)
  | errRace ne i i' tc tc' sh =>
    obtain ⟨A, h, r⟩ := g
    have x := Good.touch h r i tc
    have x' := Good.touch h r i' tc'
    have ns := x.2.2.2 rfl
    rcases x.2.2.1 with y | y | ⟨⟨af, q, m, e⟩, n⟩
    · exact absurd y ns
    · rcases x'.2.2.1 with y' | y' | ⟨_, n'⟩
      · exact absurd y' ns
      · exact absurd (h.su _ _ _ y y') ne
      · exact absurd n' (h.n4 _ _ _ y)
    · rcases x'.2.2.1 with y' | y' | ⟨⟨af', q', m', e'⟩, _⟩
      · exact absurd y' ns
      · exact absurd n (h.n4 _ _ _ y')
      · exact absurd (e.symm.trans e') (h.x1 _ _ _ _ _ _ ne m m')
  | @errBounds _ t fr p off len w a i m lt =>
    obtain ⟨A, h, r⟩ := g
    obtain ⟨below, rest, st, er⟩ := i
    obtain ⟨af, bl, U, sa, f, fb, sn, eU, c⟩ := r.top st
    rw [er] at c
    have ok := (checkOps_cons.1 c).1
    simp only [opOk, Bool.and_eq_true] at ok
    have l := h.look sa (v := p) (a := a) (by rw [f.L, live_run sn, er]; exact .use (.head _)) (by rw [f.val]; exact m)
    have ok := ok.1.2
    split at ok
    · next K n e =>
      have := (l.pt K n (by rw [f.F]; exact e)).1
      rw [r.heap] at this
      exact absurd lt (Nat.not_lt.2 (Nat.le_trans (of_decide_eq_true ok) this))
    · cases ok
  | errSharedWrite i tc c =>
    obtain ⟨A, h, r⟩ := g
    exact absurd (by unfold AS.sh; rw [r.heap]; exact c) ((Good.touch h r i tc).2.2.2 rfl)

/-! ## The start -/

theorem init_good (po : ProgOk P) (i : Init P s) : Good P s := by
  obtain ⟨F, val, eF, e0, vp, own, o1, o2, o3⟩ := i.task
  obtain ⟨F', eF', en⟩ := po.entry
  rw [eF] at eF'; cases eF'
  have fo := po.funcs _ _ eF
  let Q : Addr → Nat → Inst := fun c i => if c < s.hn then (1 + c, i) else (0, 0)
  let inst : Addr → Inst := fun a => match own a with
    | .arg r => (0, r)
    | .slot c i => Q c i
    | .nobody => (0, 0)
  let τ : Nat → AT := fun t => if t = 0 then { stack := [AF.start F val (fun r => (0, r))] } else {}
  have τ0 : ∀ {t af}, af ∈ (τ t).stack → t = 0 ∧ af = AF.start F val (fun r => (0, r)) := by
    intro t af m
    by_cases e : t = 0
    · simp only [τ, e, if_true] at m; exact ⟨e, List.mem_singleton.1 m⟩
    · simp only [τ, e, if_false] at m; cases m
  have τs : ∀ t, (τ t).self = none ∧ (τ t).more = [] ∧ (τ t).handle = none := by
    intro t; by_cases e : t = 0 <;> simp [τ, e]
  have full : ∀ {c i}, (∃ S, Slot s.heap c i S) → Q c i = (1 + c, i) := by
    rintro c j ⟨S, sl⟩
    have : c < s.hn := by
      apply Classical.byContradiction; intro n
      unfold Slot at sl; rw [i.unused c (Nat.le_of_not_lt n)] at sl; cases sl
    simp only [Q, this, if_true]
  have q1 : ∀ c i, (Q c i).1 < s.hn + 1 := by
    intro c i; simp only [Q]; split
    · next h => rw [Nat.add_comm]; exact Nat.succ_lt_succ h
    · exact Nat.succ_pos _
  have se : ∀ {t} {a : Addr} {C : Prop}, (τ t).self = some a → C := by
    intro t a C e; rw [(τs t).1] at e; cases e
  refine ⟨{ heap := s.heap, hn := s.hn, glob := s.glob, tasks := τ, tn := s.tn, inst, Q, next := s.hn + 1, M := fun _ => True, N := fun _ _ => True }, ?_, ?_⟩
  · refine
      { tk := fun t => ?_
        emp := fun t le => ?_
        x1 := fun t t' af af' r r' ne m m' => absurd ((τ0 m).1.trans (τ0 m').1.symm) ne
        x2 := fun t af r c j m f e => ?_
        x3 := fun c j c' j' f f' e => ?_
        e1 := i.edge
        e2 := i.shared
        e3 := fun a b ns e => (o2 a b (by simpa using ns) e).imp id (fun e => by simp only [inst, e])
        e4 := fun c j S b sl m => (o3 c j S b sl m).imp id (fun e => by simp only [inst, e])
        s1 := fun a => ?_
        s2 := q1
        un := i.unused
        rl := fun a e => by have := (i.live a).2; simp only at e; rw [this] at e; cases e
        fn := fun a f m => ⟨by have := (i.fins a f m).1; unfold AS.sh; simp only [this]; exact Bool.false_ne_true, (i.fins a f m).2⟩
        fm := fun t f m => by simp only at m; rw [(τs t).2.1] at m; cases m
        gl := fun l a m m' => ⟨(i.glob l a m m').1, (i.glob l a m m').2, trivial, trivial⟩
        m1 := fun _ _ _ _ => trivial
        m2 := fun _ _ => trivial
        m3 := fun _ _ _ _ => trivial
        m4 := fun a _ => (i.live a).1
        n1 := fun _ _ _ _ _ => trivial
        n2 := fun _ _ _ _ _ _ _ => trivial
        n3 := fun _ _ => trivial
        n4 := fun t a k e => se e
        n5 := fun t a e => by simp only at e; rw [(τs t).2.2] at e; cases e
        hs := fun t a e => (τs t).1
        sf := fun t a e => se e
        su := fun t t' a e => se e }
    · show StackOk _ (τ t).self (τ t).stack
      by_cases e : t = 0
      · subst e
        show StackOk _ none [AF.start F val _]
        refine ⟨?_, List.forall_mem_nil _, trivial, trivial⟩
        constructor
        · intro v a m; exact (o1 v a m).1
        · intro v l; exact live_block fo.blocks l
        · intro v a u m
          have x := en v (fo.entry v u)
          refine ⟨fun z => (o1 v a m).2.resolve_right (fun y => y.1 z), fun f => absurd f x.2, fun z _ => (o1 v a m).2.imp id (fun y => ?_), fun p => ?_⟩
          · simp only [inst, y.2]; rfl
          · have p : (F.kind v).isPtr = true := p
            rw [x.1] at p; cases p
        · intro v a u m K n e
          have e : F.kind v = _ := e
          rw [(en v (fo.entry v u)).1] at e; cases e
        · intro k o; cases o
        · intro k u e
          have e : F.kind k = _ := e
          rw [(en k (fo.entry k u)).1] at e; cases e
        · intro r r' n e; exact absurd (congrArg Prod.snd e) n
        · intro r; exact Nat.succ_pos _
        · intros; trivial
        · intros; trivial
        · intros; trivial
      · simp only [τ, e, if_false]; trivial
    · have := i.tn
      have : t ≠ 0 := by intro e; subst e; exact absurd this (Nat.not_lt.2 le)
      simp only [τ, this, if_false]
    · rw [(τ0 m).2] at e; have e : ((0, r) : Inst) = Q c j := e
      rw [full f] at e
      have := congrArg Prod.fst e; simp only at this; omega
    · have e : Q c j = Q c' j' := e
      rw [full f, full f'] at e
      have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
      exact ⟨Nat.add_left_cancel a, b⟩
    · show (inst a).1 < _
      simp only [inst]; split
      · exact Nat.succ_pos _
      · exact q1 _ _
      · exact Nat.succ_pos _
  · refine ⟨rfl, rfl, rfl, rfl, fun t => ?_⟩
    by_cases e : t = 0
    · subst e; rw [e0]
      exact ⟨rfl, rfl, rfl, ⟨start_rel po eF (fun q => by cases q), trivial⟩, fun _ _ e => by cases e; rfl⟩
    · rw [i.others t e]; simp only [τ, e, if_false]; exact ⟨rfl, rfl, rfl, trivial, fun _ _ e => by cases e⟩

/-- An accepted program has no execution that ends in an error. -/
theorem check_sound (P : Program) (ok : check P = true) : Safe P := by
  have po := check_ok ok
  intro s i e st
  have key : ∀ c, Steps P (.ok s) c → ∃ s', c = .ok s' ∧ Good P s' := by
    intro c st
    generalize hc : Conf.ok s = c0 at st
    induction st with
    | refl => exact ⟨s, hc.symm, init_good po i⟩
    | tail _ st ih =>
      obtain ⟨s', rfl, g⟩ := ih
      exact good_step po g st
  obtain ⟨_, x, _⟩ := key _ st
  cases x

end Borrowck

import Borrowck.Code
/-! # Operations other than calls preserve the invariant -/
namespace Borrowck

variable {P : Program} {A : AS}

theorem Inv.marked (h : Inv P A) : AMarked A A.M where
  live t af v a m l p i := by obtain ⟨_, f, _⟩ := (h.tk t).frame af m; exact f.lm v a l p i
  opn t af k a m o i := by obtain ⟨_, f, _⟩ := (h.tk t).frame af m; exact f.om k a o i
  glob l a m i := (h.gl l a m i).2.2.1
  more := h.m3
  closed := h.m1

/-- What is known about the values of a live variable. -/
structure Look (A : AS) (slf : Option Addr) (bl : List AF) (af : AF) (v : Var) (a : Addr) : Prop where
  lt : a < A.hn
  ty : Typed A slf af v a
  pt : PtrOk A bl af v a
  m : A.M a
  n : (af.fin v → A.sh a) → A.N slf.isSome a

theorem Inv.look (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) {v a} (l : af.L v) (i : a ∈ af.val v) :
    Look A (A.tasks t).self bl af v a := by
  have k := h.tk t; rw [st] at k
  exact ⟨k.1.al v a i, k.1.ty v a (k.1.lu v l) i, k.1.pt v a (k.1.lu v l) i, h.marked.frame h (by rw [st]; exact .head _) l i,
    fun f => k.1.ln v a l f i⟩

theorem Typed.congr {A A' : AS} {slf af af' v a} (t : Typed A slf af v a) (F : af'.F = af.F) (I : af'.I = af.I)
    (s : A'.sh a ↔ A.sh a) (i : A.inst a = af.I (af.F.reg v) → A'.inst a = af.I (af.F.reg v)) : Typed A' slf af' v a := by
  constructor <;> simp only [AF.fin, AF.isPtr, F, I]
  · exact fun z => s.2 (t.zero z)
  · exact fun z => (t.self z).imp s.2 id
  · exact fun z y => (t.inst z y).imp s.2 i
  · exact fun z => ⟨(t.ptr z).1, fun w x => (t.ptr z).2 w (s.1 x)⟩

/-- Assign `rs` to `d` in the running frame, and forget about some variables. -/
def AF.assign (af : AF) (d : Option Var) (rs : List Addr) (U L : Var → Prop) : AF :=
  { af with val := setOpt af.val d rs, U := U, L := L }

theorem Inv.assign (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) (d : Option Var) (rs : List Addr) (U L : Var → Prop)
    (hd : ∀ d', d = some d' → af.F.kind d' ≠ .tok)
    (hU : ∀ v, U v → d ≠ some v → af.U v) (hL : ∀ v, L v → d ≠ some v → af.L v) (lu : ∀ v, L v → U v)
    (vr : ∀ d', d = some d' → ∀ a, a ∈ rs → Look A (A.tasks t).self bl af d' a) :
    Inv P { A with tasks := upd A.tasks t { A.tasks t with stack := af.assign d rs U L :: bl } } := by
  have k := (h.tk t); rw [st] at k
  have f := k.1
  have old : ∀ v, d ≠ some v → (af.assign d rs U L).val v = af.val v := by
    intro v n; unfold AF.assign setOpt; cases d with
    | none => rfl
    | some d => exact upd_ne (fun e => n (by rw [e]))
  have new : ∀ d', d = some d' → (af.assign d rs U L).val d' = rs := by
    intro d' e; subst e; exact upd_same
  have notok : ∀ K, af.F.kind K = .tok → d ≠ some K := fun K e e' => hd K e' e
  have prot : ∀ K a, Prot A af K a → Prot A (af.assign d rs U L) K a := by
    rintro K a ⟨o, x⟩
    refine ⟨o, ?_⟩; rw [old K (notok K (f.tok K o))]; exact x
  have ptrok : ∀ v a, PtrOk A bl af v a → PtrOk A bl (af.assign d rs U L) v a := by
    intro v a p K n e; exact ⟨(p K n e).1, (p K n e).2.imp (fun x => ⟨x.1, prot K a x.2⟩) id⟩
  refine h.setTop st _ rfl rfl ?_
  have tyc : ∀ v a, Typed A (A.tasks t).self af v a → Typed A (A.tasks t).self (af.assign d rs U L) v a :=
    fun v a x => x.congr rfl rfl Iff.rfl id
  constructor
  · intro v a i; by_cases e : d = some v
    · rw [new v e] at i; exact (vr v e a i).lt
    · rw [old v e] at i; exact f.al v a i
  · exact lu
  · intro v a u i; by_cases e : d = some v
    · rw [new v e] at i; exact tyc v a (vr v e a i).ty
    · rw [old v e] at i; exact tyc v a (f.ty v a (hU v u e) i)
  · intro v a u i; by_cases e : d = some v
    · rw [new v e] at i; exact ptrok v a (vr v e a i).pt
    · rw [old v e] at i; exact ptrok v a (f.pt v a (hU v u e) i)
  · exact f.tok
  · intro k u e; exact f.ot k (hU k u (notok k e)) e
  · exact f.inj
  · exact f.st
  · intro v a l p i; by_cases e : d = some v
    · rw [new v e] at i; exact (vr v e a i).m
    · rw [old v e] at i; exact f.lm v a (hL v l e) p i
  · intro k a o i; rw [old k (notok k (f.tok k o))] at i; exact f.om k a o i
  · intro v a l p i; by_cases e : d = some v
    · rw [new v e] at i; exact (vr v e a i).n p
    · rw [old v e] at i; exact f.ln v a (hL v l e) p i

/-- The state after an operation of task `t`. `F`, `val`, ... are those of its running frame. -/
structure OpRes (P : Program) (A : AS) (t : Nat) (af : AF) (bl : List AF) (l : LS) (U L : Var → Prop) (A' : AS) (af' : AF) : Prop where
  inv : Inv P A'
  heap : A'.heap = l.heap
  hn : A'.hn = l.hn
  glob : A'.glob = A.glob
  tn : A'.tn = A.tn
  tasks : A'.tasks = upd A.tasks t { A.tasks t with stack := af' :: bl }
  F : af'.F = af.F
  val : af'.val = l.val
  opn : af'.opn = l.opn
  U : af'.U = U
  L : af'.L = L
  dst : af'.dst = af.dst

theorem upd_upd {α} {f : Nat → α} {i x y} : upd (upd f i x) i y = upd f i y := by
  funext j; unfold upd; split <;> rfl

/-- Variables that cannot be written through a pointer below, and are only held by this frame. -/
theorem Inv.sole (h : Inv P A) {t af bl} (st : (A.tasks t).stack = af :: bl) {r} (w : af.F.writable r = true)
    (np : ∀ p, af.U p → af.isPtr p → af.F.reg p ≠ r) :
    ∀ t' af' v, af' ∈ (A.tasks t').stack → af'.U v → af'.isPtr v → af.I r ≠ af'.I (af'.F.reg v) := by
  intro t' af' v m u p e
  have k := h.tk t; rw [st] at k
  have wm := writable_modes w
  by_cases q : t' = t
  · subst q; rw [st] at m
    rcases List.mem_cons.1 m with rfl | m
    · exact wm.2.1 (k.1.inj _ _ (Ne.symm (np v u p)) e).1
    · rcases k.2.1 af' m _ _ e with x | ⟨_, x⟩
      · exact wm.2.1 x
      · exact x v u p rfl
  · exact h.x1 _ _ _ _ _ _ (Ne.symm q) (by rw [st]; exact .head _) m e

theorem writable_ne {F : Func} {r} (w : F.writable r = true) : r ≠ 0 := (writable_modes w).1

theorem exec_ok (h0 : Inv P A) {t af bl op U L l} (st : (A.tasks t).stack = af :: bl) (eU : af.U = mem U)
    (ok : opOk P af.F U op = true) (ul : ∀ v, v ∈ op.uses → af.L v)
    (q : (A.tasks t).self.isSome = true → quietOp P af.F op = true)
    (hL : ∀ v, L v → op.dst ≠ some v → af.L v) (lu : ∀ v, L v → mem (after P af.F U op) v)
    (e : Exec A.glob af.F op ⟨A.heap, A.hn, af.val, af.opn⟩ l) :
    ∃ A' af', OpRes P A t af bl l (mem (after P af.F U op)) L A' af' := by
  obtain ⟨N', h, nb⟩ := h0.refine
  -- `N` does not matter for the result
  suffices x : ∃ A' af', OpRes P { A with N := N' } t af bl l (mem (after P af.F U op)) L A' af' by
    obtain ⟨A', af', x⟩ := x
    exact ⟨A', af', x.inv, x.heap, x.hn, x.glob, x.tn, x.tasks, x.F, x.val, x.opn, x.U, x.L, x.dst⟩
  replace h : Inv P { A with N := N' } := h
  generalize hB : ({ A with N := N' } : AS) = B at h
  have st : (B.tasks t).stack = af :: bl := by rw [← hB]; exact st
  have q : (B.tasks t).self.isSome = true → quietOp P af.F op = true := by rw [← hB]; exact q
  have e : Exec B.glob af.F op ⟨B.heap, B.hn, af.val, af.opn⟩ l := by rw [← hB]; exact e
  have nb : ∀ k a, B.N k a → a < B.hn ∧ Held B k a := by rw [← hB]; exact nb
  clear hB h0
  have k := h.tk t; rw [st] at k
  have amem : af ∈ (B.tasks t).stack := by rw [st]; exact .head _
  have look : ∀ v, v ∈ op.uses → ∀ a, a ∈ af.val v → Look B (B.tasks t).self bl af v a :=
    fun v m a i => h.look st (ul v m) i
  have hU : ∀ v, mem (after P af.F U op) v → op.dst ≠ some v → af.U v := by
    intro v m n; rw [eU]; exact ((mem_after.1 m).resolve_right n).1
  have hK : ∀ v, mem (after P af.F U op) v → op.dst ≠ some v → opKill P af.F op v = false := by
    intro v m n; exact ((mem_after.1 m).resolve_right n).2
  -- only variables change
  have simple : ∀ (d : Option Var) (rs : List Addr), op.dst = d → l = ⟨B.heap, B.hn, setOpt af.val d rs, af.opn⟩ →
      (∀ d', d = some d' → af.F.kind d' ≠ .tok) →
      (∀ d', d = some d' → ∀ a, a ∈ rs → Look B (B.tasks t).self bl af d' a) →
      ∃ A' af', OpRes P B t af bl l (mem (after P af.F U op)) L A' af' := by
    intro d rs ed el hd vr
    subst ed el
    exact ⟨_, _, ⟨h.assign st _ rs _ L hd hU hL lu vr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have nochange : op.dst = none → l = ⟨B.heap, B.hn, af.val, af.opn⟩ →
      ∃ A' af', OpRes P B t af bl l (mem (after P af.F U op)) L A' af' :=
    fun ed el => simple none [] ed el (fun _ e => by cases e) (fun _ e => by cases e)
  have objPt : ∀ {d a}, af.F.kind d = .obj → PtrOk B bl af d a := fun e K n e' => by rw [e] at e'; cases e'
  have objNp : ∀ {d}, af.F.kind d = .obj → ¬ af.isPtr d := fun e e' => by
    unfold AF.isPtr Func.isPtr at e'; rw [e] at e'; cases e'
  -- a shared or suitably owned value for an object variable
  have mkLook : ∀ {d a}, af.F.kind d = .obj → ¬ af.fin d → a < B.hn → (af.F.reg d = 0 → B.sh a) →
      (af.F.reg d ≠ 0 → B.sh a ∨ B.inst a = af.I (af.F.reg d)) → B.M a → B.N (B.tasks t).self.isSome a →
      Look B (B.tasks t).self bl af d a := by
    intro d a kd nf lt z i m n
    exact ⟨lt, ⟨z, fun f => absurd f nf, fun r _ => i r, fun p => absurd p (objNp kd)⟩, objPt kd, m, fun _ => n⟩
  -- the instance of an object in a variable
  have instOf : ∀ v, v ∈ op.uses → ¬ af.fin v → ∀ a, a ∈ af.val v → B.sh a ∨ B.inst a = af.I (af.F.reg v) := by
    intro v m nf a i
    have x := (look v m a i).ty
    by_cases z : af.F.reg v = 0
    · exact .inl (x.zero z)
    · exact x.inst z nf
  cases e with
  | @alloc _ d vs fields size fs =>
    simp only [opOk, Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨od, ovs⟩ := ok
    obtain ⟨kd, nfd⟩ := dstObj_iff.1 od
    have nfv : ∀ v, v ∈ vs → ¬ af.fin v := by
      intro v m f
      rcases fits_iff.1 (ovs v m).2 with e | e
      · unfold AF.fin Func.inFin at f; rw [e] at f; exact nfd f
      · exact notFin_of_zero e f
    have fresh : ∀ l b, l ∈ fields → b ∈ l → b < B.hn ∧ B.M b ∧ B.N (B.tasks t).self.isSome b ∧
        ((af.F.reg d == 0) = true → B.sh b) ∧ (B.sh b ∨ B.inst b = af.I (af.F.reg d)) := by
      intro l b m m'
      obtain ⟨v, mv, i⟩ := fs l m b m'
      have x := look v mv b i
      refine ⟨x.lt, x.m, x.n (fun f => absurd f (nfv v mv)), fun z => ?_, ?_⟩
      · refine x.ty.zero ?_
        rcases fits_iff.1 (ovs v mv).2 with e | e
        · rw [e]; simpa using z
        · exact e
      · rcases fits_iff.1 (ovs v mv).2 with e | e
        · rw [← e]; exact instOf v mv (nfv v mv) b i
        · exact .inl (x.ty.zero e)
    have h1 := h.alloc { shared := af.F.reg d == 0, size, fields } (af.I (af.F.reg d)) (B.tasks t).self.isSome
      (fun k a n => (nb k a n).1) (k.1.st _) rfl rfl rfl rfl rfl fresh
    refine ⟨_, _, ⟨h1.assign st (some d) [B.hn] (mem (after P af.F U (.alloc d vs))) L (fun d' e => ?_) hU hL lu (fun d' e a i => ?_),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · cases e; rw [kd]; exact Kind.noConfusion
    · cases e; cases List.mem_singleton.1 i
      refine ⟨Nat.lt_succ_self _, ⟨fun z => ?_, fun f => absurd f nfd, fun _ _ => .inr ?_, fun p => absurd p (objNp kd)⟩, ?_, .inr rfl,
        fun _ => .inr ⟨rfl, .inl rfl⟩⟩
      · unfold AS.sh; simp only [upd_same, z]; rfl
      · simp only [upd_same]
      · intro K n e; rw [kd] at e; cases e
  | @copy _ d vs rs sub fil =>
    simp only [opOk] at ok
    cases kd : af.F.kind d with
    | tok => rw [kd] at ok; cases ok
    | obj =>
      rw [kd] at ok
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      refine simple (some d) rs rfl rfl (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) (fun d' e a i => ?_)
      cases e
      obtain ⟨v, mv, iv⟩ := sub a i
      have x := look v mv a iv
      have c := (ok v mv).2
      refine ⟨x.lt, ⟨fun z => fil z a i, fun f => ?_, fun z nf => ?_, fun p => absurd p (objNp kd)⟩, objPt kd, x.m, fun nf => ?_⟩
      · rcases c with c | c
        · rcases fits_iff.1 c with e | e
          · refine x.ty.self ?_; unfold AF.fin Func.inFin at *; rw [e]; exact f
          · exact .inl (x.ty.zero e)
        · exact absurd f (notFin_of_zero c)
      · rcases c with c | c
        · rcases fits_iff.1 c with e | e
          · rw [← e]; refine x.ty.inst (by rw [e]; exact z) ?_
            unfold AF.fin Func.inFin at *; rw [e]; exact nf
          · exact .inl (x.ty.zero e)
        · exact absurd c z
      · refine x.n (fun f => ?_)
        rcases c with c | c
        · rcases fits_iff.1 c with e | e
          · refine nf ?_; unfold AF.fin Func.inFin at *; rw [← e]; exact f
          · exact x.ty.zero e
        · exact fil c a i
    | ptr K n =>
      rw [kd] at ok
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
      obtain ⟨⟨nf, _⟩, ok⟩ := ok
      have nf : ¬ af.fin d := by unfold AF.fin; rw [nf]; exact Bool.false_ne_true
      refine simple (some d) rs rfl rfl (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) (fun d' e a i => ?_)
      cases e
      obtain ⟨v, mv, iv⟩ := sub a i
      have x := look v mv a iv
      obtain ⟨⟨_, er⟩, c⟩ := ok v mv
      have nfv : ¬ af.fin v := by unfold AF.fin Func.inFin at *; rw [er]; exact nf
      cases kv : af.F.kind v with
      | obj => rw [kv] at c; cases c
      | tok => rw [kv] at c; cases c
      | ptr K' n' =>
        rw [kv] at c; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
        obtain ⟨rfl, le⟩ := c
        refine ⟨x.lt, ⟨fun z => fil z a i, fun f => absurd f nf, fun z _ => ?_, fun _ => ⟨nf, ?_⟩⟩, ?_, x.m, fun _ => x.n (fun f => absurd f nfv)⟩
        · rw [← er]; exact x.ty.inst (by rw [er]; exact z) nfv
        · rw [← er]; exact (x.ty.ptr (by simp [AF.isPtr, Func.isPtr, kv, Kind.isPtr])).2
        · intro K n e; rw [kd] at e; cases e
          have y := x.pt _ _ kv
          exact ⟨Nat.le_trans le y.1, y.2⟩
  | @load _ d v rs sub fil =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨kd, _⟩, c⟩ := ok
    refine simple (some d) rs rfl rfl (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) (fun d' e a i => ?_)
    cases e
    have mv : v ∈ (Op.load d v).uses := .head _
    -- where `a` comes from
    have src : a < B.hn ∧ B.M a ∧ ((af.fin v → B.sh a) → B.N (B.tasks t).self.isSome a) ∧
        (af.F.reg v = 0 → B.sh a) ∧ (af.F.reg v ≠ 0 → ¬ af.fin v → B.sh a ∨ B.inst a = af.I (af.F.reg v)) := by
      rcases sub a i with i | ⟨o, io, f⟩
      · have x := look v mv a i; exact ⟨x.lt, x.m, x.n, x.ty.zero, x.ty.inst⟩
      · have x := look v mv o io
        refine ⟨h.e1 o a (.inl (.inl f)), h.m1 o a x.m (.inl (.inl f)), fun s => ?_, fun z => h.e2 o a (x.ty.zero z) (.inl f), fun z nf => ?_⟩
        · by_cases c : af.fin v ∧ ¬ B.sh o
          · have y := (x.ty.self c.1).resolve_left c.2
            rw [y]; exact h.n3 a (s c.1)
          · refine h.n1 _ o a (x.n (fun f => ?_)) (.inl f)
            exact Classical.byContradiction (fun n => c ⟨f, n⟩)
        · by_cases s : B.sh o
          · exact .inl (h.e2 o a s (.inl f))
          · rcases h.e3 o a s (.inl f) with y | y
            · exact .inl y
            · rw [y]; exact .inr ((x.ty.inst z nf).resolve_left s)
    obtain ⟨lt, m, n, z0, z1⟩ := src
    refine ⟨lt, ⟨fun z => fil z a i, fun f => ?_, fun z nf => ?_, fun p => absurd p (objNp kd)⟩, objPt kd, m, fun nf => n (fun f => ?_)⟩
    · rcases c with c | ⟨c, nfv⟩
      · exact absurd f (notFin_of_zero c)
      · rcases fits_iff.1 c with e | e
        · unfold AF.fin at f; unfold Func.inFin at f nfv; rw [e] at nfv; rw [f] at nfv; cases nfv
        · exact .inl (z0 e)
    · rcases c with c | ⟨c, nfv⟩
      · exact absurd c z
      · rcases fits_iff.1 c with e | e
        · rw [← e]; exact z1 (by rw [e]; exact z) (by unfold AF.fin; rw [nfv]; exact Bool.false_ne_true)
        · exact .inl (z0 e)
    · rcases c with c | ⟨c, nfv⟩
      · exact fil c a i
      · unfold AF.fin at f; rw [nfv] at f; cases f
  | @store _ v x o f rs io so sub =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨ov, ox⟩, c⟩ := ok
    have mv : v ∈ (Op.store v x).uses := .head _
    have mx : x ∈ (Op.store v x).uses := .tail _ (.head _)
    have lo := look v mv o io
    have h1 := h.assign st none [] (mem (after P af.F U (.store v x))) L (fun _ e => by cases e) hU hL lu (fun _ e => by cases e)
    have nf : ¬ af.fin v := by
      rcases c with c | c
      · exact notFin_of_writable c.1
      · exact notFin_of_zero c.1
    have nfx : ¬ af.fin x := by
      rcases c with c | c
      · rcases fits_iff.1 c.2 with e | e
        · unfold AF.fin Func.inFin at *; rw [e]; exact nf
        · exact notFin_of_zero e
      · exact notFin_of_zero c.2
    have h2 := h1.edges o { B.heap o with fields := (B.heap o).fields.set f rs } lo.lt rfl rfl rfl rfl rfl rfl (fun b e => ?_) ?_
    · refine ⟨_, _, ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · rcases e with ⟨l, m, ib⟩ | e
      · rcases List.mem_or_eq_of_mem_set m with m | rfl
        · exact .inl (.inl ⟨l, m, ib⟩)
        · have lb := look x mx b (sub b ib)
          refine .inr ⟨lb.lt, fun _ => lb.m, fun k' no => ?_, fun s => ?_, fun s => ?_⟩
          · by_cases ek : k' = (B.tasks t).self.isSome
            · subst ek; exact lb.n (fun f => absurd f nfx)
            · rcases c with ⟨w, _⟩ | ⟨z, zx⟩
              · -- nobody else has the object
                exfalso
                have so : ¬ B.sh o := by unfold AS.sh; rw [so]; simp [writable_ne w]
                have io := (lo.ty.inst (writable_ne w) nf).resolve_left so
                rcases (nb k' o no).2 with s | ⟨t', af', r, m, e1, e2⟩ | ⟨_, c, i, fu, e2⟩
                · exact so s
                · refine h.x1 t' t af' af r _ (fun e => ek ?_) m amem (e2.symm.trans io)
                  subst e; exact e1.symm
                · exact h.x2 t af _ c i amem fu (io.symm.trans e2)
              · have sb := lb.ty.zero zx
                cases k' with
                | true => exact h.n3 b sb
                | false =>
                  have : (B.tasks t).self.isSome = true := by
                    cases z : (B.tasks t).self.isSome
                    · exact absurd z.symm ek
                    · rfl
                  have := q this
                  simp only [quietOp, z] at this; cases this
          · rcases c with ⟨w, _⟩ | ⟨z, zx⟩
            · unfold AS.sh at s; simp only at s; rw [so] at s; simp [writable_ne w] at s
            · exact lb.ty.zero zx
          · rcases c with ⟨w, fi⟩ | ⟨z, zx⟩
            · rcases fits_iff.1 fi with e | e
              · refine (instOf x mx nfx b (sub b ib)).imp id (fun y => y.trans ?_)
                rw [e]; exact ((lo.ty.inst (writable_ne w) nf).resolve_left s).symm
              · exact .inl (lb.ty.zero e)
            · exact .inl (lb.ty.zero zx)
      · exact .inl (.inr e)
    · refine .inr (fun t' af' p m u ip s e => ?_)
      rcases c with ⟨w, _⟩ | ⟨z, zx⟩
      · have st1 : ((upd B.tasks t { B.tasks t with stack := af.assign none [] (mem (after P af.F U (.store v x))) L :: bl }) t).stack =
            af.assign none [] (mem (after P af.F U (.store v x))) L :: bl := by rw [upd_same]
        refine h1.sole st1 (r := af.F.reg v) w (fun p u ip => ?_) t' af' p m u ip
          (((lo.ty.inst (writable_ne w) nf).resolve_left s).symm.trans e)
        have := hK p u (by simp [Op.dst])
        intro e; simp only [opKill] at this
        rw [show af.F.isPtr p = true from ip, show af.F.reg p = af.F.reg v from e] at this
        simp [writable_ne w] at this
      · exact s (lo.ty.zero z)
  | storeNone => exact nochange rfl rfl
  | read => exact nochange rfl rfl
  | write => exact nochange rfl rfl
  | @global _ d g =>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at ok
    refine simple (some d) _ rfl rfl (fun d' e => by cases e; rw [ok.1]; exact Kind.noConfusion) (fun d' e a i => ?_)
    cases e
    cases eg : B.glob[g]? with
    | none => rw [eg] at i; cases i
    | some l =>
      rw [eg] at i
      have x := h.gl l a (List.mem_of_getElem? eg) i
      refine mkLook ok.1 (notFin_of_zero ok.2) x.1 (fun _ => x.2.1) (fun _ => .inl x.2.1) x.2.2.1 ?_
      cases (B.tasks t).self.isSome
      · exact x.2.2.2
      · exact h.n3 a x.2.1
  | @join _ d v k rs ik _ sub fil =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨_, z⟩, nf⟩, kd⟩, c⟩ := ok
    have nf : ¬ af.fin v := by unfold AF.fin; rw [nf]; exact Bool.false_ne_true
    have mv : v ∈ (Op.join d v).uses := .head _
    refine simple (some d) rs rfl rfl (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) (fun d' e a i => ?_)
    cases e
    have x := look v mv k ik
    have ed : Edge1 B.heap k a := .inr (sub a i)
    refine mkLook kd ?_ (h.e1 k a ed.edge) (fun z => fil z a i) (fun zd => ?_) (h.m1 k a x.m ed.edge) (h.n1 _ k a (x.n (fun f => absurd f nf)) ed)
    · rcases c with c | c
      · unfold AF.fin Func.inFin at *; rw [c]; exact nf
      · exact notFin_of_zero c
    · rw [c.resolve_right zd]
      by_cases s : B.sh k
      · exact .inl (h.e2 k a s ed)
      · rcases h.e3 k a s ed with y | y
        · exact .inl y
        · rw [y]; exact .inr ((x.ty.inst z nf).resolve_left s)
  | @send _ v x c rs ic sc sub =>
    simp only [opOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨ov, ox⟩, z⟩, ow⟩ := ok
    have mv : v ∈ (Op.send v x).uses := .head _
    have mx : x ∈ (Op.send v x).uses := .tail _ (.head _)
    have lc := look v mv c ic
    have nk : (B.tasks t).self.isSome = false := by
      cases z : (B.tasks t).self.isSome
      · rfl
      · have := q z; simp [quietOp] at this
    have nfx : ¬ af.fin x := by
      rcases ow with c | c
      · exact notFin_of_zero c
      · exact notFin_of_owned c
    -- the values are in the instance `J`, or shared
    by_cases zx : af.F.reg x = 0
    · have h1 := h.assign st none [] (mem (after P af.F U (.send v x))) L (fun _ e => by cases e) hU hL lu (fun _ e => by cases e)
      obtain ⟨h2, fr⟩ := h1.bump
      have h3 := h2.putSlot c rs (B.next, 0) lc.lt (fr 0) (fun b i => ?_)
      · exact ⟨_, _, ⟨h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · have lb := look x mx b (sub b i)
        refine ⟨lb.lt, fun _ => lb.m, fun _ => ?_, .inl (lb.ty.zero zx)⟩
        have := lb.n (fun f => absurd f nfx); rw [nk] at this; exact this
    · have ow := ow.resolve_left zx
      obtain ⟨h1, fr⟩ := h.kill st (fun r => r == af.F.reg x) (fun r e => by rw [beq_iff_eq.1 e]; exact ow)
        (mem (after P af.F U (.send v x))) L (fun p m => ⟨hU p m (by simp [Op.dst]), by
          have := hK p m (by simp [Op.dst]); simp only [opKill] at this; simpa [zx] using this⟩) (fun p l => hL p l (by simp [Op.dst])) lu af.dst
      · have h3 := h1.putSlot c rs (af.I (af.F.reg x)) lc.lt (fr _ (by simp)) (fun b i => ?_)
        · exact ⟨_, _, ⟨h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        · have lb := look x mx b (sub b i)
          refine ⟨lb.lt, fun _ => lb.m, fun _ => ?_, lb.ty.inst zx nfx⟩
          have := lb.n (fun f => absurd f nfx); rw [nk] at this; exact this
  | @recv _ d v c i S rs ic sc sl sub fil =>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨ov, z⟩, od⟩ := ok
    obtain ⟨kd, nfd⟩ := dstObj_iff.1 od
    have mv : v ∈ (Op.recv d v).uses := .head _
    have lc := look v mv c ic
    have nk : (B.tasks t).self.isSome = false := by
      cases z : (B.tasks t).self.isSome
      · rfl
      · have := q z; simp [quietOp] at this
    have nc : B.N false c := by
      have := lc.n (fun f => absurd f (notFin_of_zero z)); rw [nk] at this; exact this
    obtain ⟨h1, fr⟩ := h.takeSlot c i S sl
    have h2 := h1.merge fr (J' := af.I (af.F.reg d)) (k.1.st _)
    refine ⟨_, _, ⟨h2.assign st (some d) rs (mem (after P af.F U (.recv d v))) L (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) hU hL lu
      (fun d' e a ia => ?_), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    cases e
    have ed : Edge B.heap c a := .inr ⟨i, S, sl, sub a ia⟩
    have shc : ∀ a, (upd B.heap c { B.heap c with slots := (B.heap c).slots.set i none } a).shared = (B.heap a).shared := by
      intro a; by_cases e : a = c
      · subst e; rw [upd_same]
      · rw [upd_ne e]
    refine ⟨h.e1 c a ed, ⟨fun z => ?_, fun f => absurd f nfd, fun _ _ => ?_, fun p => absurd p (objNp kd)⟩, ?_, h.m1 c a lc.m ed, fun _ => ?_⟩
    · unfold AS.sh; simp only [shc]; exact fil z a ia
    · unfold AS.sh; simp only [shc]
      exact (h.e4 c i S a sl (sub a ia)).imp id (fun e => by rw [if_pos e])
    · intro K n e; rw [kd] at e; cases e
    · show B.N (B.tasks t).self.isSome a
      rw [nk]; exact h.n2 c i S a nc sl (sub a ia)
  | @pres _ kk v =>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨k0, kt⟩, ov⟩, er⟩, nf⟩ := ok
    have nf : ¬ af.fin v := by unfold AF.fin; rw [nf]; exact Bool.false_ne_true
    have nfk : ¬ af.fin kk := by unfold AF.fin Func.inFin at *; rw [er]; exact nf
    have mv : v ∈ (Op.pres kk v).uses := .head _
    have f := k.1
    have np : ¬ af.isPtr kk := by unfold AF.isPtr Func.isPtr; rw [kt]; exact Bool.false_ne_true
    let af' : AF := { af with val := upd af.val kk (af.val v), opn := upd af.opn kk true, U := mem (after P af.F U (.pres kk v)), L := L }
    have uo : ∀ p, p ≠ kk → af'.U p → af.U p ∧ opKill P af.F (.pres kk v) p = false := fun p n u =>
      ⟨hU p u (by simp [Op.dst, Ne.symm n]), hK p u (by simp [Op.dst, Ne.symm n])⟩
    have prot : ∀ K a, K ≠ kk → Prot B af K a → Prot B af' K a := by
      rintro K a n ⟨o, x⟩; refine ⟨by simp only [af', upd_ne n]; exact o, ?_⟩; simp only [af', upd_ne n]; exact x
    refine ⟨_, af', ⟨h.setTop st af' rfl rfl ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    constructor
    · intro p a i; by_cases e : p = kk
      · subst e; simp only [af', upd_same] at i; exact f.al _ _ i
      · simp only [af', upd_ne e] at i; exact f.al _ _ i
    · exact lu
    · intro p a u i; by_cases e : p = kk
      · subst e; simp only [af', upd_same] at i
        have x := (look v mv a i).ty
        exact ⟨fun z => x.zero (er ▸ z), fun f => absurd f nfk, fun z _ => by have := x.inst (er ▸ z) nf; rw [← er] at this; exact this,
          fun p => absurd p np⟩
      · have uu := (uo p e u).1
        simp only [af', upd_ne e] at i
        exact (f.ty p a uu i).congr rfl rfl Iff.rfl id
    · intro p a u i K n e
      have e' : p ≠ kk := by rintro rfl; rw [show af'.F.kind p = af.F.kind p from rfl, kt] at e; cases e
      have uu := uo p e' u
      simp only [af', upd_ne e'] at i
      have x := f.pt p a uu.1 i K n e
      refine ⟨x.1, x.2.imp (fun y => ⟨y.1, prot K a ?_ y.2⟩) id⟩
      rintro rfl
      have := uu.2; simp only [opKill] at this
      rw [show af.F.kind p = _ from e] at this; simp at this
    · intro K o; by_cases e : K = kk
      · subst e; exact kt
      · simp only [af', upd_ne e] at o; exact f.tok K o
    · intro K u e; by_cases e' : K = kk
      · subst e'; simp only [af', upd_same]
      · simp only [af', upd_ne e']; exact f.ot K (uo K e' u).1 e
    · exact f.inj
    · exact f.st
    · intro p a l np' i; by_cases e : p = kk
      · subst e; simp only [af', upd_same] at i; exact (look v mv a i).m
      · simp only [af', upd_ne e] at i; exact f.lm p a (hL p l (by simp [Op.dst, Ne.symm e])) np' i
    · intro K a o i; by_cases e : K = kk
      · subst e; simp only [af', upd_same] at i; exact (look v mv a i).m
      · simp only [af', upd_ne e] at i o; exact f.om K a o i
    · intro p a l nf' i; by_cases e : p = kk
      · subst e; simp only [af', upd_same] at i; exact (look v mv a i).n (fun f => absurd f nf)
      · simp only [af', upd_ne e] at i; exact f.ln p a (hL p l (by simp [Op.dst, Ne.symm e])) nf' i
  | @ptr _ d kk o a io ca sa sz =>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨k0, uk⟩, kt⟩, er⟩, nf⟩, c⟩ := ok
    have nf : ¬ af.fin d := by unfold AF.fin; rw [nf]; exact Bool.false_ne_true
    have nfk : ¬ af.fin kk := by unfold AF.fin Func.inFin at *; rw [← er]; exact nf
    have mv : kk ∈ (Op.ptr d kk).uses := .head _
    have x := look kk mv o io
    have opn := k.1.ot kk (by rw [eU]; exact uk) kt
    cases kd : af.F.kind d with
    | obj => rw [kd] at c; cases c
    | tok => rw [kd] at c; cases c
    | ptr K n =>
      rw [kd] at c; simp only [beq_iff_eq] at c; subst c
      refine simple (some d) [a] rfl rfl (fun d' e => by cases e; rw [kd]; exact Kind.noConfusion) (fun d' e b i => ?_)
      cases e; cases List.mem_singleton.1 i
      have sa : B.sh a ↔ af.F.reg d = 0 := by unfold AS.sh; rw [sa]; simp
      have pr : K = K → a = o ∨ (¬ B.sh o ∧ ¬ B.sh a ∧ Field B.heap o a) := by
        intro _
        rcases ca with e | ⟨so, f⟩
        · exact .inl e
        · have so : ¬ B.sh o := by unfold AS.sh; rw [so]; exact Bool.false_ne_true
          exact .inr ⟨so, fun s => so (x.ty.zero (er ▸ sa.1 s)), f⟩
      have pr := pr rfl
      have src : a < B.hn ∧ B.M a ∧ B.N (B.tasks t).self.isSome a ∧ (af.F.reg d ≠ 0 → B.sh a ∨ B.inst a = af.I (af.F.reg d)) := by
        have no := x.n (fun f => absurd f nfk)
        rcases pr with rfl | ⟨so, sa', f⟩
        · exact ⟨x.lt, x.m, no, fun z => by have := x.ty.inst (er ▸ z) nfk; rw [← er] at this; exact this⟩
        · refine ⟨h.e1 o a (.inl (.inl f)), h.m1 o a x.m (.inl (.inl f)), h.n1 _ o a no (.inl f), fun z => ?_⟩
          rcases h.e3 o a so (.inl f) with y | y
          · exact .inl y
          · rw [y, er]; exact .inr ((x.ty.inst (er ▸ z) nfk).resolve_left so)
      refine ⟨src.1, ⟨sa.2, fun f => absurd f nf, fun z _ => src.2.2.2 z, fun _ => ⟨nf, fun w s => writable_ne w (sa.1 s)⟩⟩, ?_, src.2.1, fun _ => src.2.2.1⟩
      intro K' n' e; rw [kd] at e; cases e
      exact ⟨sz K n kd, .inl ⟨k0, opn, o, io, pr.imp Eq.symm id⟩⟩
  | pacc => exact nochange rfl rfl
  | @unpres _ kk =>
    simp only [opOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
    have f := k.1
    let af' : AF := { af with opn := upd af.opn kk false, U := mem (after P af.F U (.unpres kk)), L := L }
    have uu : ∀ p, af'.U p → af.U p := fun p u => hU p u (by simp [Op.dst])
    have uk : ∀ p, af'.U p → opKill P af.F (.unpres kk) p = false := fun p u => hK p u (by simp [Op.dst])
    have ll : ∀ p, L p → af.L p := fun p l => hL p l (by simp [Op.dst])
    refine ⟨_, af', ⟨h.setTop st af' rfl rfl ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    refine { f with
      lu := lu, ty := fun p a u i => (f.ty p a (uu p u) i).congr rfl rfl Iff.rfl id, pt := fun p a u i K n e => ?_
      tok := fun K o => ?_, ot := fun K u e => ?_, lm := fun p a l => f.lm p a (ll p l), om := fun K a o => ?_, ln := fun p a l => f.ln p a (ll p l) }
    · have x := f.pt p a (uu p u) i K n e
      refine ⟨x.1, x.2.imp (fun y => ⟨y.1, ?_, y.2.2⟩) id⟩
      have : K ≠ kk := by
        rintro rfl; have := uk p u; simp only [opKill] at this
        rw [show af.F.kind p = _ from e] at this; simp at this
      simp only [af', upd_ne this]; exact y.2.1
    · by_cases e : K = kk
      · subst e; exact ok.2
      · simp only [af', upd_ne e] at o; exact f.tok K o
    · have : K ≠ kk := by rintro rfl; have := uk K u; simp [opKill] at this
      simp only [af', upd_ne this]; exact f.ot K (uu K u) e
    · by_cases e : K = kk
      · subst e; simp only [af', upd_same] at o; cases o
      · simp only [af', upd_ne e] at o; exact f.om K a o
  | @fin _ v g o io so =>
    simp only [opOk, Bool.and_eq_true] at ok
    obtain ⟨⟨ov, w⟩, fz⟩ := ok
    have mv : v ∈ (Op.fin v g).uses := .head _
    have x := look v mv o io
    have so : ¬ B.sh o := by unfold AS.sh; rw [so]; exact Bool.false_ne_true
    have h1 := h.assign st none [] (mem (after P af.F U (.fin v g))) L (fun _ e => by cases e) hU hL lu (fun _ e => by cases e)
    have h2 := h1.flags (upd B.heap o { B.heap o with fins := g :: (B.heap o).fins }) ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, _, ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · constructor <;> intro a <;> by_cases e : a = o <;> simp [upd, e]
    · intro a l; have : a ≠ o := by rintro rfl; exact absurd x.lt (Nat.not_lt.2 l)
      exact upd_ne this
    · intro a r; refine .inl ?_; by_cases e : a = o
      · subst e; simpa [upd_same] using r
      · simpa [upd_ne e] using r
    · intro a g' m; by_cases e : a = o
      · subst e; simp only [upd_same] at m
        rcases List.mem_cons.1 m with rfl | m
        · refine .inr ⟨so, fz, x.m, fun t' s => ?_⟩
          exact h1.n4 t' a _ s (x.n (fun f => absurd f (notFin_of_writable w)))
        · exact .inl m
      · simp only [upd_ne e] at m; exact .inl m
    · intro a m; by_cases e : a = o
      · subst e; simp only [upd_same]; exact h.m4 a m
      · simp only [upd_ne e]; exact h.m4 a m
  | finNone => exact nochange rfl rfl
  | @release _ hid vs S sub =>
    simp only [opOk, List.all_eq_true, Bool.and_eq_true] at ok
    obtain ⟨h1, fr⟩ := h.kill st (fun r => vs.any fun v => r == af.F.reg v)
      (fun r e => by
        obtain ⟨v, m, e⟩ := List.any_eq_true.1 e
        rw [beq_iff_eq.1 e]; exact (ok v m).2)
      (mem (after P af.F U (.release hid vs))) L (fun p m => ⟨hU p m (by simp [Op.dst]), hK p m (by simp [Op.dst])⟩)
      (fun p l => hL p l (by simp [Op.dst])) lu af.dst
    have own : ∀ a, Owned B.heap (fun a => ∃ v, v ∈ vs ∧ a ∈ af.val v) a → ¬ B.sh a ∧ ∃ v, v ∈ vs ∧ B.inst a = af.I (af.F.reg v) := by
      have ns : ∀ {a}, (B.heap a).shared = false → ¬ B.sh a := fun s => by unfold AS.sh; rw [s]; exact Bool.false_ne_true
      intro a o
      induction o with
      | base x s =>
        obtain ⟨v, m, i⟩ := x
        have s := ns s
        exact ⟨s, v, m, (instOf v m (notFin_of_owned (ok v m).2) _ i).resolve_left s⟩
      | step _ e s ih =>
        have s := ns s
        obtain ⟨s', v, m, i⟩ := ih
        exact ⟨s, v, m, ((h.e3 _ _ s' e).resolve_left s).trans i⟩
    have h2 := h1.flags (fun a => if a ∈ S then { B.heap a with released := true } else B.heap a) ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, _, ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · constructor <;> intro a <;> by_cases e : a ∈ S <;> simp [e]
    · intro a l
      have : a ∉ S := by
        intro m; have x := own a (sub a m)
        obtain ⟨_, v, mv, _⟩ := x
        have : B.heap a = {} := h.un a l
        rcases sub a m with ⟨⟨v, mv, i⟩, _⟩ | ⟨_, e, _⟩
        · exact absurd (look v mv a i).lt (Nat.not_lt.2 l)
        · exact absurd (h.e1 _ a e.edge) (Nat.not_lt.2 l)
      simp only [this, if_false]
    · intro a r
      by_cases e : a ∈ S
      · obtain ⟨s, v, m, i⟩ := own a (sub a e)
        refine .inr ⟨s, ?_⟩
        simp only; rw [i]
        exact (fr _ (List.any_eq_true.2 ⟨v, m, by simp⟩)).toUnheld
      · simp only [e, if_false] at r; exact .inl r
    · intro a g m; refine .inl ?_
      by_cases e : a ∈ S <;> simp only [e, if_true, if_false] at m <;> exact m
    · intro a m
      by_cases e : a ∈ S <;> simp only [e, if_true, if_false] <;> exact h.m4 a m

end Borrowck

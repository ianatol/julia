import Borrowck.Syntax
/-!
# The checker

One forward pass over each function, starting from the given sets `Block.inn`. It computes no fixpoint. The rules are those of the
section "Checks" of `borrowck_format.md`.
-/
namespace Borrowck

/-! ## Sets of variables -/

/-- The set of the `v < n` with `p v`. -/
def mask (p : Var → Bool) : Nat → VarSet
  | 0 => 0
  | n + 1 => if p n then mask p n ||| 2 ^ n else mask p n

/-- Remove all `v` with `p v`. -/
def remove (U : VarSet) (p : Var → Bool) : VarSet := U &&& mask (fun v => !p v) (U.log2 + 1)
def insert (U : VarSet) (v : Var) : VarSet := U ||| 2 ^ v
def insertOpt (U : VarSet) : Option Var → VarSet
  | some v => insert U v
  | none => U
def sub (A B : VarSet) : Bool := A &&& B == A
def ofList (l : List Var) : VarSet := l.foldl insert 0

/-! ## Regions -/

/-- The frame may give the region away. -/
def Func.owned (F : Func) (r : Reg) : Bool := r != 0 && (F.mode r == .loc || F.mode r == .move)
def Func.writable (F : Func) (r : Reg) : Bool := r != 0 && (F.mode r == .loc || F.mode r == .move || F.mode r == .mut)
/-- The region of `v` holds the object of a finalizer. -/
def Func.inFin (F : Func) (v : Var) : Bool := F.reg v != 0 && F.mode (F.reg v) == .fin
def Func.isPtr (F : Func) (v : Var) : Bool := (F.kind v).isPtr

/-- `v` may be used as a reference. -/
def useObj (F : Func) (U : VarSet) (v : Var) : Bool := U.testBit v && F.kind v == .obj
/-- What `v` refers to may become part of the region of `d`. -/
def fits (F : Func) (v d : Var) : Bool := F.reg v == F.reg d || F.reg v == 0
/-- `d` may get a reference to something that is not from a `fin` region. -/
def dstObj (F : Func) (d : Var) : Bool := F.kind d == .obj && !F.inFin d

/-! ## Calls -/

/-- The arguments with their parameters: `(p, a)`. -/
def pairs (ps as : List (Option Var)) : List (Var × Var) :=
  (ps.zip as).filterMap fun (p, a) => match p, a with | some p, some a => some (p, a) | _, _ => none

/-- `σ(g)`: the region of the caller that is passed for region `g` of `G`, if not all arguments for it are shared. -/
def sigma (F G : Func) (ps : List (Var × Var)) (g : Reg) : Option Reg :=
  (ps.find? fun (p, a) => G.reg p == g && F.reg a != 0).map fun (_, a) => F.reg a

def argOk (F G : Func) (U : VarSet) (ps : List (Var × Var)) (pa : Var × Var) : Bool :=
  let (p, a) := pa
  let g := G.reg p
  let r := F.reg a
  U.testBit a &&
  (match G.kind p, F.kind a with
    | .obj, .obj => true
    | .ptr k n, .ptr _ m => k == 0 && decide (n ≤ m) && !F.inFin a && !G.inFin p && (g == 0 || r != 0 || G.mode g == .borrow)
    | _, _ => false) &&
  (if g == 0 then r == 0
   else r == 0 && G.mode g != .fin || sigma F G ps g == some r && (match G.mode g with
      | .borrow => F.mode r != .fin
      | .mut => F.writable r
      | .move => F.owned r
      | _ => false))

/-- Two regions of the callee may get the same region only if both are `borrow`. -/
def aliasOk (F G : Func) (pa pb : Var × Var) : Bool :=
  G.reg pa.1 == G.reg pb.1 || F.reg pa.2 == 0 || F.reg pa.2 != F.reg pb.2 ||
    G.mode (G.reg pa.1) == .borrow && G.mode (G.reg pb.1) == .borrow

def shapeOk (G : Func) : List (Option Var) → List (Option Var) → Bool
  | [], [] => true
  | none :: ps, none :: as => shapeOk G ps as
  | some p :: ps, none :: as => G.kind p == .obj && shapeOk G ps as
  | some _ :: ps, some _ :: as => shapeOk G ps as
  | _, _ => false

def argsOk (F G : Func) (U : VarSet) (as : List (Option Var)) : Bool :=
  let ps := pairs G.params as
  shapeOk G G.params as && ps.all (argOk F G U ps) && ps.all fun pa => ps.all (aliasOk F G pa)

def callDstOk (F G : Func) (as : List (Option Var)) : Option Var → Bool
  | none => true
  | some d => dstObj F d && (match G.ret with
    | .none => false
    | .new | .shared => true
    | .reg R => F.reg d == 0 || (match sigma F G (pairs G.params as) R with
      | some r => F.reg d == r
      | none => true))

/-- The variables that a call removes. -/
def callKill (F G : Func) (as : List (Option Var)) (v : Var) : Bool :=
  (pairs G.params as).any fun (p, a) => G.reg p != 0 && F.reg v != 0 && F.reg a == F.reg v &&
    (G.mode (G.reg p) == .move || F.isPtr v && G.mode (G.reg p) == .mut)

/-- `G` may be registered as a finalizer. -/
def finSig (G : Func) : Bool := match G.params with
  | [some p] => G.kind p == .obj && G.inFin p && G.ret == .none
  | _ => false

def isQuiet (P : Program) (f : Nat) : Bool := P.quiet[f]?.getD false

def isFinalizer (P : Program) (f : Nat) : Bool := isQuiet P f && match P.funcs[f]? with
  | some G => finSig G
  | none => false

/-! ## Operations -/

def opOk (P : Program) (F : Func) (U : VarSet) : Op → Bool
  | .alloc d vs => dstObj F d && vs.all fun v => useObj F U v && fits F v d
  | .copy d vs => match F.kind d with
    | .obj => vs.all fun v => useObj F U v && (fits F v d || F.reg d == 0)
    | .ptr k n => !F.inFin d && !vs.isEmpty && vs.all fun v => U.testBit v && F.reg v == F.reg d && (match F.kind v with
      | .ptr k' m => k' == k && decide (n ≤ m)
      | _ => false)
    | .tok => false
  | .load d v => F.kind d == .obj && useObj F U v && (F.reg d == 0 || fits F v d && !F.inFin v)
  | .store v x => useObj F U v && useObj F U x &&
      (F.writable (F.reg v) && fits F x v || F.reg v == 0 && F.reg x == 0)
  | .read v => useObj F U v
  | .write v => useObj F U v && (F.writable (F.reg v) || F.inFin v)
  | .global d _ => F.kind d == .obj && F.reg d == 0
  | .call d f as => match P.funcs[f]? with
    | some G => argsOk F G U as && callDstOk F G as d
    | none => false
  | .spawn d f as => match P.funcs[f]? with
    | some G => argsOk F G U as && dstObj F d && F.reg d != 0 &&
        G.params.all fun
          | some p => G.kind p == .obj && (G.reg p == 0 || G.mode (G.reg p) == .move)
          | none => true
    | none => false
  | .join d v => useObj F U v && F.reg v != 0 && !F.inFin v && F.kind d == .obj && (F.reg d == F.reg v || F.reg d == 0)
  | .send v x => useObj F U v && useObj F U x && F.reg v == 0 && (F.reg x == 0 || F.owned (F.reg x))
  | .recv d v => useObj F U v && F.reg v == 0 && dstObj F d
  | .pres k v => k != 0 && F.kind k == .tok && useObj F U v && F.reg k == F.reg v && !F.inFin v
  | .ptr d k => k != 0 && U.testBit k && F.kind k == .tok && F.reg d == F.reg k && !F.inFin d && (match F.kind d with
    | .ptr k' _ => k' == k
    | _ => false)
  | .pacc p off len w => U.testBit p && (match F.kind p with
    | .ptr _ n => decide (off + len ≤ n)
    | _ => false) && (!w || F.writable (F.reg p))
  | .unpres k => k != 0 && F.kind k == .tok
  | .fin v f => useObj F U v && F.writable (F.reg v) && isFinalizer P f
  | .release _ vs => vs.all fun v => useObj F U v && F.owned (F.reg v)

/-- The variables that an operation removes from `U`. -/
def opKill (P : Program) (F : Func) : Op → Var → Bool
  | .store v _, p => F.reg v != 0 && F.isPtr p && F.reg p == F.reg v
  | .call _ f as, p | .spawn _ f as, p => match P.funcs[f]? with
    | some G => callKill F G as p
    | none => false
  | .send _ x, p => F.reg x != 0 && F.reg p == F.reg x
  | .pres k _, p => match F.kind p with
    | .ptr k' _ => k' == k
    | _ => false
  | .unpres k, p => p == k || (match F.kind p with
    | .ptr k' _ => k' == k
    | _ => false)
  | .release _ vs, p => vs.any fun v => F.reg p == F.reg v
  | _, _ => false

def termOk (F : Func) (U : VarSet) : Term → Bool
  | .goto bs => bs.all fun b => sub (F.block b).inn U
  | .ret none => F.ret == .none
  | .ret (some v) => useObj F U v && !F.inFin v && (match F.ret with
    | .none => false
    | .new => F.reg v == 0 || F.owned (F.reg v)
    | .shared => F.reg v == 0
    | .reg R => F.reg v == 0 || F.reg v == R)
  | .throw => true

/-- What is usable at the start of the handler. -/
def handlerOk (F : Func) (h : Option Nat) (U : VarSet) : Bool := match h with
  | some H => sub (F.block H).inn U
  | none => true

/-- An exception leaves the preserve regions of the frame: no token, and no pointer that is protected by one. -/
def handlerVars (F : Func) (h : Option Nat) : Bool := match h with
  | some H => sub (F.block H).inn (remove (F.block H).inn fun v => match F.kind v with
    | .obj => false
    | .tok => true
    | .ptr k _ => k != 0)
  | none => true

def checkOps (P : Program) (F : Func) (h : Option Nat) : VarSet → List Op → Term → Bool
  | U, [], t => termOk F U t && (match t with | .throw => handlerOk F h U | _ => true)
  | U, op :: ops, t =>
    let U' := remove U (opKill P F op)
    opOk P F U op && handlerOk F h U' && checkOps P F h (insertOpt U' op.dst) ops t

def checkBlock (P : Program) (F : Func) (b : Block) : Bool :=
  handlerVars F b.handler && checkOps P F b.handler b.inn b.ops b.term

/-! ## Programs -/

/-- What a function that a finalizer may run does not do: exchange references with other tasks. -/
def quietOp (P : Program) (F : Func) : Op → Bool
  | .send _ _ | .recv _ _ | .spawn _ _ _ | .join _ _ => false
  | .store v _ => F.reg v != 0
  | .call _ f _ => isQuiet P f
  | _ => true

def noDup : List (Option Var) → Bool
  | [] => true
  | none :: ps => noDup ps
  | some p :: ps => !ps.contains (some p) && noDup ps

/-- Rules about the form of a function. The proof does not need them; they keep out certificates that are likely mistakes of
the exporter. -/
def wellFormed (F : Func) : Bool :=
  !F.blocks.isEmpty && noDup F.params &&
  F.params.all (fun
    | some p => decide (p < F.vars.size) && (F.reg p == 0 || F.mode (F.reg p) != .loc) && F.kind p != .tok
    | none => true) &&
  F.blocks.all (fun b =>
    (match b.handler with | some H => H != 0 && decide (H < F.blocks.size) | none => true) &&
    (match b.term with | .goto bs => !bs.isEmpty && bs.all fun b => b != 0 && decide (b < F.blocks.size) | _ => true))

def checkFunc (P : Program) (F : Func) : Bool :=
  wellFormed F &&
  sub (F.block 0).inn (ofList (F.params.filterMap id)) &&
  F.blocks.all (checkBlock P F)

def checkQuiet (P : Program) : Bool :=
  (List.range P.funcs.size).all fun f => !isQuiet P f || (match P.funcs[f]? with
    | some F => F.blocks.all fun b => b.ops.all (quietOp P F)
    | none => true)

/-- The entry point is called with separate regions, and has no pointer parameters. -/
def entryOk (P : Program) : Bool := match P.funcs[P.entry]? with
  | some F => F.params.all fun
    | some p => F.kind p == .obj && !F.inFin p
    | none => true
  | none => false

def check (P : Program) : Bool := P.funcs.all (checkFunc P) && checkQuiet P && entryOk P

end Borrowck

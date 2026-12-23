import Borrowck.Syntax
/-!
# The executable checker

`check P cs` inspects a program and a certificate: per function the loan sets and, per program point, the
escaped, owned and live sets. The certificate is untrusted; the checker only tests that it is a (post)
fixpoint of the constraints of the contract and that each drop is allowed. Everything is local to one
function, given the signatures of the functions it calls.
-/
namespace Borrowck

/-- `p (t + i)` for all bits `i` of `S`, given `S ≤ fuel`. -/
def bitsFrom (p : Nat → Bool) : (fuel S t : Nat) → Bool
  | 0, _, _ => true
  | f + 1, S, t => S == 0 || ((S % 2 == 0 || p t) && bitsFrom p f (S / 2) (t + 1))

/-- `p t` for all bits `t` of `S`. -/
def bitsAll (S : BitSet) (p : Nat → Bool) : Bool := bitsFrom p S S 0

def sub (a b : BitSet) : Bool := a &&& b == a
def disj (a b : BitSet) : Bool := a &&& b == 0

structure FCert where
  /-- `L(v)`; must be closed under `contents` -/
  loans : Array BitSet
  /-- `C(a)` -/
  contents : Array BitSet
  /-- `B(a)`: loans of what may be directly referenced by a buffer-typed field of `a` -/
  bufs : Array BitSet
  /-- `H(a)`: the arguments (bit `i` for parameter `i+1`) in whose graph objects of site `a` may end up -/
  home : Array BitSet
  /-- Per node, before its operation: may-escaped sites, owned sites, sites with intact buffers, and live
  variables. -/
  esc : Array BitSet
  own : Array BitSet
  deep : Array BitSet
  live : Array BitSet
  /-- Nodes from which the function does not return normally (it throws or runs forever). What happens there
  is not part of the signature: the callers will not resume. -/
  doom : BitSet
deriving Repr, Inhabited

abbrev Certificate := Array FCert

namespace FCert
variable (c : FCert)
def L (v : Var) : BitSet := c.loans.getD v 0
def C (a : Site) : BitSet := c.contents.getD a 0
def B (a : Site) : BitSet := c.bufs.getD a 0
def H (a : Site) : BitSet := c.home.getD a 0
def E (n : Nat) : BitSet := c.esc.getD n 0
def O (n : Nat) : BitSet := c.own.getD n 0
def D (n : Nat) : BitSet := c.deep.getD n 0
def V (n : Nat) : BitSet := c.live.getD n 0
def X (n : Nat) : Bool := c.doom.testBit n
/-- `{a} ∪ B(a)` -/
def F (a : Site) : BitSet := 2 ^ a ||| c.B a
end FCert

def Sig.arg (s : Sig) (i : Nat) : ArgSig := s.args[i]?.getD {}

def sigOf (P : Program) (g : Nat) : Sig := match P[g]? with
  | some F => F.sig
  | none => { args := [] }

/-- Loans of the arguments that the callee may let escape. -/
def escArgs (c : FCert) : List Var → List ArgSig → BitSet
  | v :: vs, s :: ss => (if s.esc then c.L v else 0) ||| escArgs c vs ss
  | _, _ => 0

/-- `Esc` after an operation. It is never killed. -/
def escAfter (P : Program) (c : FCert) (e : BitSet) : Op → BitSet
  | .escape v => e ||| c.L v
  | .store w x => if disj (c.L w) e then e else e ||| c.L x
  | .call _ g args => e ||| escArgs c args (sigOf P g).args
  | _ => e

/-- Sites that an operation frees. -/
def freed (c : FCert) : Op → BitSet
  | .drop a deep => if deep then c.F a else 2 ^ a
  | _ => 0

/-- Sites that an operation creates a new owned object of. -/
def ownGen (P : Program) : Op → Var → Bool
  | .alloc d _ _, a => a == d
  | .call d g _, a => a == d && (sigOf P g).fresh
  | _, _ => false

/-- Requirements for passing `v` as an argument with signature `s`; `e'` is `Esc` after the call and `x` says
that the caller is doomed. -/
def checkArg (sig : Sig) (c : FCert) (x : Bool) (e' : BitSet) (d v : Var) (s : ArgSig) : Bool :=
  (!s.esc || x || bitsAll (c.L v) fun t => c.H t == 0) &&
  (!s.ret || sub (c.L v) (c.L d)) &&
  (!s.ext || bitsAll (c.L v) fun t =>
    (t == 0 || (c.C t).testBit 0) && (x || !e'.testBit t || bitsAll (c.H t) fun i => (sig.arg i).ext)) &&
  (!s.taint || bitsAll (c.L v) fun t =>
    (t == 0 || (c.B t).testBit 0) && (x || !e'.testBit t || bitsAll (c.H t) fun i => (sig.arg i).taint))

def checkArgs (sig : Sig) (c : FCert) (x : Bool) (e' : BitSet) (d : Var) : List Var → List ArgSig → Bool
  | v :: vs, s :: ss => checkArg sig c x e' d v s && checkArgs sig c x e' d vs ss
  | [], [] => true
  | _, _ => false

/-- Storing `x` into something that may not be private: either everything in `x` counts as external from now
on, which the signature must admit for the arguments that may be written to, or `x` is fresh and becomes
part of the graphs of these arguments. -/
def checkStoreEsc (sig : Sig) (c : FCert) (e : BitSet) (buf : Bool) (w x : Var) : Bool :=
  (bitsAll (c.L x) (fun b => c.H b == 0) &&
    bitsAll (c.L w) fun t => !e.testBit t ||
      bitsAll (c.H t) fun i => (sig.arg i).ext && (!buf || (sig.arg i).taint)) ||
  (disj (c.L x) e &&
    bitsAll (c.L w) fun t => !e.testBit t ||
      (c.H t != 0 && bitsAll (c.L x) fun b => sub (c.H t) (c.H b)))

def checkOp (P : Program) (F : Func) (c : FCert) (n : Nat) : Op → Bool
  | .alloc d _ args =>
    d != 0 && (c.L d).testBit d &&
    args.all fun x => sub (c.L x) (c.C d) && (!F.mayBuf.testBit x || sub (c.L x) (c.B d))
  | .copy d srcs => srcs.all fun x => sub (c.L x) (c.L d)
  | .load d w => sub (c.L w) (c.L d)
  | .store w x =>
    bitsAll (c.L w) (fun t => t == 0 ||
      (sub (c.L x) (c.C t) && (!F.mayBuf.testBit x || sub (c.L x) (c.B t)))) &&
    (disj (c.L w) (c.E n) || c.X n || checkStoreEsc F.sig c (c.E n) (F.mayBuf.testBit x) w x)
  | .call d g args =>
    (P[g]?).isSome && d != 0 && (c.L d).testBit d &&
    checkArgs F.sig c (c.X n) (escAfter P c (c.E n) (.call d g args)) d args (sigOf P g).args &&
    (!(sigOf P g).retExt || (c.L d).testBit 0) &&
    (!(sigOf P g).retTaint || (c.B d).testBit 0)
  | .extern d => (c.L d).testBit 0
  | .use _ => true
  | .escape v => c.X n || bitsAll (c.L v) fun t => c.H t == 0
  | .drop a deep =>
    (c.O n).testBit a && (!deep || (c.D n).testBit a) && disj (freed c (.drop a deep)) (c.E n)
  | .phi ms => ms.all fun m => m.2.all fun x => sub (c.L x) (c.L m.1)
  | .ret v =>
    !c.X n && (bitsAll (c.L v) fun t => !(c.E n).testBit t ||
      ((c.H t != 0 || F.sig.retExt) && bitsAll (c.H t) fun i => (F.sig.arg i).ret)) &&
    (!F.sig.fresh || disj (c.L v) (c.E n) || ((c.O n).testBit v && !(c.E n).testBit v &&
      (F.sig.retTaint || ((c.D n).testBit v && disj (c.F v) (c.E n)))))

def checkSucc (P : Program) (c : FCert) (n : Nat) (op : Op) (m : Nat) : Bool :=
  sub (escAfter P c (c.E n) op) (c.E m) && (!c.X n || c.X m) &&
  (bitsAll (c.V m) fun v => ((c.V n).testBit v || op.defs.contains v) && disj (c.L v) (freed c op)) &&
  (bitsAll (c.O m) fun a => ownGen P op a ||
    ((c.O n).testBit a && !op.defs.contains a && !(freed c op).testBit a)) &&
  (bitsAll (c.O m &&& c.D m) fun a => ownGen P op a ||
    ((c.D n).testBit a && disj (c.F a) (freed c op)))

def checkInstr (P : Program) (F : Func) (c : FCert) (n : Nat) (i : Instr) : Bool :=
  (c.E n).testBit 0 && (i.op.uses.all fun v => (c.V n).testBit v) &&
  checkOp P F c n i.op && i.succs.all fun m => checkSucc P c n i.op m

def checkParam (F : Func) (c : FCert) (i : Nat) : Bool :=
  if (F.sig.arg i).esc then (c.L (i + 1)).testBit 0
  else (c.L (i + 1)).testBit (i + 1) && (c.H (i + 1)).testBit i && (c.E 0).testBit (i + 1)

def checkFunc (P : Program) (F : Func) (c : FCert) : Bool :=
  c.H 0 == 0 && (c.E 0).testBit 0 && c.O 0 == 0 &&
  (List.range c.loans.size).all (fun v => bitsAll (c.L v) fun t => sub (c.C t) (c.L v)) &&
  (List.range F.sig.args.length).all (checkParam F c) &&
  (List.range F.code.size).all fun n => match F.code[n]? with
    | some i => checkInstr P F c n i
    | none => true

/-- The whole program: each function on its own, assuming only the signatures of the others. -/
def check (P : Program) (cs : Certificate) : Bool :=
  (List.range P.size).all fun g => match P[g]? with
    | some F => checkFunc P F (cs.getD g default)
    | none => true

end Borrowck

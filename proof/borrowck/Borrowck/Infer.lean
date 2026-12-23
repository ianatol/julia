import Borrowck.Checker
/-!
# Untrusted certificate inference

Computes the loan sets and flow sets for `check`. Nothing is proven about this file, and nothing needs to
be: a wrong certificate is rejected by the checker.
-/
namespace Borrowck

private def bits (S : BitSet) : List Nat := (List.range (Nat.log2 S + 1)).filter S.testBit
private def orAt (a : Array BitSet) (i : Nat) (S : BitSet) : Array BitSet := a.modify i (· ||| S)
private def andNot (a b : BitSet) : BitSet := a &&& (a ^^^ b)

/-- One round of the flow-insensitive constraints. -/
private def lcb (P : Program) (F : Func) (c0 : FCert) : FCert := Id.run do
  let mut c := c0
  for i in F.code do
    match i.op with
    | .alloc d _ args =>
      c := { c with loans := orAt c.loans d (2 ^ d) }
      for x in args do
        c := { c with contents := orAt c.contents d (c.L x) }
        if F.mayBuf.testBit x then c := { c with bufs := orAt c.bufs d (c.L x) }
    | .copy d srcs => for x in srcs do c := { c with loans := orAt c.loans d (c.L x) }
    | .load d w => c := { c with loans := orAt c.loans d (c.L w) }
    | .extern d => c := { c with loans := orAt c.loans d 1 }
    | .phi ms => for m in ms do for x in m.2 do c := { c with loans := orAt c.loans m.1 (c.L x) }
    | .store w x =>
      for t in bits (c.L w) do
        if t != 0 then
          c := { c with contents := orAt c.contents t (c.L x) }
          if F.mayBuf.testBit x then c := { c with bufs := orAt c.bufs t (c.L x) }
    | .call d g args =>
      let s := sigOf P g
      c := { c with loans := orAt c.loans d (2 ^ d ||| (if s.retExt then 1 else 0)) }
      if s.retTaint then c := { c with bufs := orAt c.bufs d 1 }
      for (x, a) in args.zip s.args do
        if a.ret then c := { c with loans := orAt c.loans d (c.L x) }
        for t in bits (c.L x) do
          if t != 0 then
            if a.ext then c := { c with contents := orAt c.contents t 1 }
            if a.taint then c := { c with bufs := orAt c.bufs t 1 }
    | _ => pure ()
  for v in [0:c.loans.size] do
    for t in bits (c.L v) do c := { c with loans := orAt c.loans v (c.C t) }
  return c

/-- Homes: only for stores that the signature does not declare as `ext`. -/
private def homes (F : Func) (c0 : FCert) : FCert := Id.run do
  let mut c := c0
  for i in F.code do
    if let .store w x := i.op then
      let hs := (bits (c.L w)).foldl (fun a t => a ||| c.H t) 0
      let buf := F.mayBuf.testBit x
      unless (bits hs).all (fun i => (F.sig.arg i).ext && (!buf || (F.sig.arg i).taint)) do
        for b in bits (c.L x) do if b != 0 then c := { c with home := orAt c.home b hs }
  return c

private partial def iter [BEq α] (f : α → α) (x : α) : α := let y := f x; if y == x then x else iter f y

private instance : BEq FCert where
  beq a b := a.loans == b.loans && a.contents == b.contents && a.bufs == b.bufs && a.home == b.home &&
    a.esc == b.esc && a.own == b.own && a.deep == b.deep && a.live == b.live && a.doom == b.doom

private def flow (P : Program) (F : Func) (sites : List Nat) (c0 : FCert) : FCert := Id.run do
  let mut c := c0
  for n in [0:F.code.size] do
    let i := F.code[n]!
    let fr := freed c i.op
    let gen := (sites.filter (ownGen P i.op ·)).foldl (fun a t => a ||| 2 ^ t) 0
    let defs := i.op.defs.foldl (fun a t => a ||| 2 ^ t) 0
    let own := andNot (andNot (c.O n) defs) fr ||| gen
    let ruined := if fr == 0 then 0 else
      (sites.filter fun a => !disj (c.F a) fr).foldl (fun a t => a ||| 2 ^ t) 0
    let deep := andNot (c.D n) ruined ||| gen
    for m in i.succs do
      c := { c with
        esc := orAt c.esc m (escAfter P c (c.E n) i.op)
        own := c.own.modify m (· &&& own)
        deep := c.deep.modify m (· &&& deep) }
  for k in [0:F.code.size] do
    let n := F.code.size - 1 - k
    let i := F.code[n]!
    let out := i.succs.foldl (fun a m => a ||| c.V m) 0
    let defs := i.op.defs.foldl (fun a t => a ||| 2 ^ t) 0
    let uses := i.op.uses.foldl (fun a t => a ||| 2 ^ t) 0
    c := { c with live := orAt c.live n (andNot out defs ||| uses) }
  return c

/-- The nodes from which no `ret` is reachable. -/
private def doomed (F : Func) : BitSet :=
  let step (r : BitSet) : BitSet := (List.range F.code.size).reverse.foldl (fun (r : BitSet) (n : Nat) =>
    match F.code[n]? with
    | some i =>
      let isRet := match i.op with | .ret _ => true | _ => false
      if isRet || i.succs.any r.testBit then r ||| 2 ^ n else r
    | none => r) r
  (2 ^ F.code.size - 1) ^^^ iter step 0

def infer (P : Program) (F : Func) : FCert :=
  let nargs := F.sig.args.length
  let vs := F.code.foldl (fun a i => max a ((i.op.defs ++ i.op.uses).foldl max 0)) nargs
  let nv := vs + 1
  let zero := (List.replicate nv 0).toArray
  let sites := F.code.toList.flatMap fun i => match i.op with
    | .alloc d _ _ => [d] | .call d _ _ => [d] | _ => []
  let ps := List.range nargs
  let c : FCert := {
    loans := ps.foldl (fun a i => a.setIfInBounds (i + 1) (if (F.sig.arg i).esc then 1 else 2 ^ (i + 1))) zero
    contents := zero, bufs := zero
    home := ps.foldl (fun a i => a.setIfInBounds (i + 1) (if (F.sig.arg i).esc then 0 else 2 ^ i)) zero
    esc := #[], own := #[], deep := #[], live := #[], doom := 0 }
  let c := iter (homes F) (iter (lcb P F) c)
  let k := F.code.size
  let all := sites.foldl (fun a t => a ||| 2 ^ t) 0
  let e0 := ps.foldl (fun a i => if (F.sig.arg i).esc then a else a ||| 2 ^ (i + 1)) 1
  let c := { c with
    esc := ((List.replicate k 1).toArray).setIfInBounds 0 e0
    own := ((List.replicate k all).toArray).setIfInBounds 0 0
    deep := ((List.replicate k all).toArray).setIfInBounds 0 0
    live := (List.replicate k 0).toArray, doom := doomed F }
  iter (flow P F sites) c

def inferAll (P : Program) : Certificate := P.map (infer P)

/-- Which part of the check of a function fails; for messages only. -/
def explain (P : Program) (F : Func) (c : FCert) : List String :=
  let ps := (List.range F.sig.args.length).filter (fun i => !checkParam F c i)
  let ns := (List.range F.code.size).filterMap fun n => match F.code[n]? with
    | some i =>
      if checkInstr P F c n i then none
      else some s!"node {n}: {repr i.op}: {if checkOp P F c n i.op then "flow sets" else "operation rejected"}"
    | none => none
  ps.map (fun i => s!"parameter {i + 1}") ++ ns

end Borrowck

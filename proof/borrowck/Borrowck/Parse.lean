import Borrowck.Checker
/-!
# Parser for the text format of `Compiler/src/ssair/borrowck_format.md`

This is trusted in the sense that it decides which program is checked. It is not verified.
-/
namespace Borrowck.Parse

structure RawCall where
  callee : Option String
  sig : Sig
deriving Inhabited

/-- An operation of the file. Calls refer to `calls` of the function by index. -/
inductive ROp
  | op (o : Op)
  | call (dst : Var) (args : List Var) (c : RawCall)
deriving Inhabited

structure RBlock where
  succs : List Nat := []
  /-- destination and `(predecessor, variable)` list -/
  phis : List (Var × List (Nat × Var)) := []
  ops : Array ROp := #[]
deriving Inhabited

structure RFunc where
  name : String := ""
  nargs : Nat := 0
  nvars : Nat := 0
  sig : Option Sig := none
  maybuf : List Var := []
  /-- variables with a `loans` line -/
  loans : List Var := []
  blocks : Array RBlock := #[]
deriving Inhabited

def nat (s : String) : Except String Nat := match s.toNat? with
  | some n => .ok n
  | none => .error s!"expected a number: {s}"

def flag (key s : String) : Except String Bool :=
  if s == key ++ "=1" then .ok true else if s == key ++ "=0" then .ok false
  else .error s!"expected {key}=0 or {key}=1: {s}"

def argFlags (s : String) : Except String ArgSig := do
  let mut a : ArgSig := {}
  for c in s.toList do
    match c with
    | 'e' => a := { a with esc := true }
    | 'r' => a := { a with ret := true }
    | 'x' => a := { a with ext := true }
    | 't' => a := { a with taint := true }
    | 'm' | '-' => pure ()
    | _ => throw s!"unknown argument flag {c}"
  return a

def freshness : String → Except String Bool
  | "fresh" => .ok true
  | "alias" => .ok false
  | s => .error s!"expected fresh or alias: {s}"

def line (f : RFunc) (l : String) : Except String RFunc := do
  let ws := l.split Char.isWhitespace |>.filter (· ≠ "")
  -- variable 0 of the file is the external constant
  let var (s : String) : Except String Var := do let n ← nat s; return if n == 0 then f.nvars + 1 else n
  -- variables that are assigned; `nvars + 1` and `nvars + 2` are used by `layout`
  let dst (s : String) : Except String Var := do
    let n ← nat s
    if n == 0 || n > f.nvars then throw s!"cannot assign to variable {n}"
    return n
  let adds (os : List ROp) : Except String RFunc :=
    if f.blocks.isEmpty then .error "operation outside of a block"
    else .ok { f with blocks := f.blocks.modify (f.blocks.size - 1) fun b => { b with ops := b.ops ++ os } }
  let add (o : ROp) := adds [o]
  match ws with
  | [] => return f
  | "name" :: r => return { f with name := "_".intercalate r }
  | ["nargs", n] => return { f with nargs := ← nat n }
  | ["nvars", n] => return { f with nvars := ← nat n }
  | "maybuf" :: r => return { f with maybuf := ← r.mapM var }
  | "sig" :: r :: e :: t :: as =>
    return { f with sig := some {
      args := ← as.mapM argFlags, fresh := ← freshness r, retExt := ← flag "ext" e, retTaint := ← flag "taint" t } }
  | "block" :: n :: r =>
    unless (← nat n) == f.blocks.size + 1 do throw "blocks must be numbered consecutively"
    let ss ← match r.dropWhile (· ≠ "succs") with
      | _ :: ss => ss.mapM nat
      | [] => throw "block without succs"
    return { f with blocks := f.blocks.push { succs := ss.filter (· ≠ 0) } }
  | "alloc" :: d :: b :: r => add (.op (.alloc (← dst d) (b == "1") (← r.mapM var)))
  | "copy" :: d :: r => add (.op (.copy (← dst d) (← r.mapM var)))
  | ["load", d, w] => add (.op (.load (← dst d) (← var w)))
  | ["store", w, x] => add (.op (.store (← var w) (← var x)))
  | "use" :: r => add (.op (.use (← r.mapM var)))
  | "escape" :: r => adds ((← r.mapM var).map (fun v => .op (.escape v)))
  | ["ret"] => add (.op (.ret (f.nvars + 2)))
  | ["ret", v] => add (.op (.ret (← var v)))
  | ["drop", a, k] =>
    unless k == "deep" || k == "shallow" do throw s!"unknown drop {k}"
    add (.op (.drop (← nat a) (k == "deep")))
  | "phi" :: d :: r =>
    if f.blocks.isEmpty then throw "operation outside of a block"
    unless f.blocks.back!.ops.isEmpty do throw "phi after another operation"
    let es ← r.mapM fun s => match s.splitOn ":" with
      | [p, v] => return ((← nat p), (← var v))
      | _ => throw s!"bad phi operand {s}"
    let d ← dst d
    return { f with blocks := f.blocks.modify (f.blocks.size - 1) fun b => { b with phis := b.phis ++ [(d, es)] } }
  | "call" :: d :: k :: e :: t :: r =>
    let (callee, r) := match r with
      | s :: r' => if s.startsWith "fn=" then (some (s.drop 3), r') else (none, r)
      | [] => (none, r)
    let as ← r.mapM fun s => match s.splitOn ":" with
      | [v, fl] => return ((← var v), (← argFlags fl))
      | [v] => return ((← var v), {})
      | _ => throw s!"bad argument {s}"
    -- a call without arguments whose result is unknown: what remains of an unknown call after its `escape`s
    if callee.isNone && as.isEmpty && !(← freshness k) && (← flag "ext" e) then
      discard <| flag "taint" t
      return ← add (.op (.extern (← dst d)))
    -- arguments that the callee lets escape are escaped right before the call
    let before := (f.blocks.back?.map (·.ops.toList.reverse)).getD []
    let escd := (before.takeWhile fun o => match o with | .op (.escape _) => true | _ => false).filterMap
      fun o => match o with | .op (.escape v) => some v | _ => none
    let as := as.map fun (v, a) => (v, { a with esc := a.esc || escd.contains v })
    add (.call (← dst d) (as.map (·.1)) {
      callee, sig := { args := as.map (·.2), fresh := ← freshness k, retExt := ← flag "ext" e, retTaint := ← flag "taint" t } })
  -- only used to see which arguments hold references at all; the loans are recomputed
  | "loans" :: v :: _ => return { f with loans := (← nat v) :: f.loans }
  -- parts of the compiler's certificate; recomputed here
  | w :: _ =>
    if w ∈ ["site", "direct", "contents", "dcontents", "bufs", "escaped"] then return f
    else throw s!"unknown line: {l}"

def file (text : String) : Except String (Array RFunc) := do
  let mut fs := #[]
  let mut cur : Option RFunc := none
  let mut n := 0
  for l in text.splitOn "\n" do
    n := n + 1
    match cur, l.trim with
    | none, "" => pure ()
    | none, "borrowck 1" => cur := some {}
    | none, _ => throw s!"line {n}: expected `borrowck 1`"
    | some f, "end" => fs := fs.push f; cur := none
    | some f, l => match line f l with
      | .ok f => cur := some f
      | .error e => throw s!"line {n}: {e}"
  if cur.isSome then throw "missing `end`"
  return fs

/-- The compiler's `er` means that the result may be *anything reachable from* an escaped argument. The model
has no such notion: it is weakened to an external result. This is applied to a function and its calls alike. -/
def weaken (s : Sig) : Sig :=
  if s.args.any (fun a => a.esc && a.ret) then { s with retExt := true, retTaint := true } else s

def defSig (f : RFunc) : Sig :=
  weaken (f.sig.getD { args := List.replicate f.nargs { esc := true }, retExt := true, retTaint := true })

/-- The variables that an operation reads, renamed. -/
def rename (r : Var → Var) : Op → Op
  | .alloc d b as => .alloc d b (as.map r)
  | .copy d ss => .copy d (ss.map r)
  | .load d w => .load d (r w)
  | .store w x => .store (r w) (r x)
  | .call d g as => .call d g (as.map r)
  | .extern d => .extern d
  | .use vs => .use (vs.map r)
  | .escape v => .escape (r v)
  | .drop a d => .drop a d
  | .phi ms => .phi (ms.map fun (d, vs) => (d, vs.map r))
  | .ret v => .ret (r v)

/-- Lay out the control flow graph. Node 0 defines the external constant. Every block starts with a no-op;
the phi nodes of a block become one parallel assignment on each incoming edge. `fn` gives a call its
function index. Without a `sig` line the arguments are external and the result unconstrained. Arguments without
a `loans` line are plain bits according to the compiler: their uses are replaced by a variable that is never
assigned, `nvars + 2`. -/
def layout (f : RFunc) (fn : RawCall → Nat) : Except String Func := do
  if f.blocks.isEmpty then throw "no blocks"
  let sig := defSig f
  unless sig.args.length == f.nargs do throw "sig and nargs disagree"
  let mut starts := #[]
  let mut n := 1
  for b in f.blocks do
    starts := starts.push n
    n := n + 1 + b.ops.size
  -- a block without successors that does not return throws after its last operation: it goes to this node
  let halt := n
  let base := n + 1
  -- edges with phi nodes get a node of their own
  let mut extra : Array Instr := #[]
  let mut code : Array Instr := #[⟨.extern (f.nvars + 1), [starts[0]!]⟩]
  for bi in [0:f.blocks.size] do
    let b := f.blocks[bi]!
    let mut ss := []
    for s in b.succs do
      let some t := f.blocks[s - 1]? | throw s!"no block {s}"
      if t.phis.isEmpty then ss := ss ++ [starts[s - 1]!]
      else
        let ms := t.phis.map fun (d, es) => (d, es.filterMap fun (p, v) => if p == bi + 1 then some v else none)
        ss := ss ++ [base + extra.size]
        extra := extra.push ⟨.phi ms, [starts[s - 1]!]⟩
    let mut k := starts[bi]!
    let mut last : Op := .use []
    for o in b.ops do
      code := code.push ⟨last, [k + 1]⟩
      k := k + 1
      last := match o with
        | .op o => o
        | .call d args c => .call d (fn c) args
    let isRet := match last with | .ret _ => true | _ => false
    code := code.push ⟨last, if isRet then [] else if ss.isEmpty then [halt] else ss⟩
  let r (v : Var) : Var := if 1 ≤ v && v ≤ f.nargs && !f.loans.contains v then f.nvars + 2 else v
  return { sig, code := (code.push ⟨.use [], []⟩ ++ extra).map (fun i => { i with op := rename r i.op }), mayBuf := f.maybuf.foldl (fun a v => a ||| 2 ^ v) 0 }

/-- Escaping arguments are `escape`d before the call, whose flags do not repeat that. -/
def compatible (s c : Sig) : Bool :=
  s.fresh == c.fresh && s.retExt == c.retExt && s.retTaint == c.retTaint && s.args.length == c.args.length &&
  (s.args.zip c.args).all fun (a, b) => { a with esc := false } == { b with esc := false }

structure Loaded where
  prog : Program
  names : Array String
  /-- functions `nreal ..` are assumed signatures, not checked bodies -/
  nreal : Nat

def program (fs : Array RFunc) : Except String Loaded := do
  let mut assumed : Array Sig := #[]
  for i in [0:fs.size] do
    if fs.findIdx? (·.name == fs[i]!.name) != some i then
      throw s!"two functions with the name {fs[i]!.name}: calls would be ambiguous"
  let resolve (c : RawCall) : Option Nat := do
    let n ← c.callee
    let i ← fs.findIdx? (·.name == n)
    some i
  for f in fs do
    for b in f.blocks do
      for o in b.ops do
        if let .call _ _ c := o then
          if let some i := resolve c then
            unless compatible (fs[i]!.sig.getD (defSig fs[i]!)) c.sig do
              throw s!"{f.name}: a call of {fs[i]!.name} does not match its signature"
          if (resolve c).isNone && !assumed.contains (weaken c.sig) then
            assumed := assumed.push (weaken c.sig)
  let asm := assumed
  let fn (c : RawCall) : Nat := match resolve c with
    | some i => i
    | none => fs.size + (asm.indexOf? (weaken c.sig) |>.map (·.val) |>.getD 0)
  let mut prog := #[]
  for f in fs do
    match layout f fn with
    | .ok F => prog := prog.push F
    | .error e => throw s!"{f.name}: {e}"
  return {
    prog := prog ++ asm.map fun s => { sig := s, code := #[], mayBuf := 0 }
    names := fs.map (·.name), nreal := fs.size }

end Borrowck.Parse

import Borrowck.Checker
import Std.Data.HashMap
/-!
# Reading certificates

From the text format to `Program`. Nothing here is proven. What the reader does besides reading:

* numbers of variables, regions and functions become indices, and blocks count from 0;
* each trusted function gets the most general body for its signature (`trusted`), and is then checked like the others;
* `Program.quiet`, a hint for the checker, is computed from the calls.

Anything that is unknown, undeclared, repeated or missing is an error.
-/
namespace Borrowck.Parse
open Std (HashMap)

/-- An error, with the number of the line. -/
abbrev M := Except String

def fail {α} (line : Nat) (msg : String) : M α := throw s!"line {line}: {msg}"

inductive Status | checked | library | model | trusted
deriving DecidableEq, Repr, Inhabited

/-- What the reports need besides the program. -/
structure FnInfo where
  name : String
  status : Status := .checked
  reason : String := ""
  /-- the signature, for reports -/
  sig : String := ""
  /-- names of the variables -/
  vars : Array String := #[]
  /-- the text of the operations and of the end of each block -/
  text : Array (Array String) := #[]
deriving Inhabited

structure File where
  optimized : Bool
  prog : Program
  info : Array FnInfo
deriving Inhabited

abbrev Line := Nat × List String

structure SrcBlock where
  handler : Option Line := none
  no : Nat := 0
  inn : Line := (0, [])
  ops : Array Line := #[]
  term : Line := (0, [])
deriving Inhabited

structure SrcFn where
  line : Nat := 0
  name : String := ""
  status : Status := .checked
  reason : String := ""
  regions : Array Line := #[]
  vars : Array Line := #[]
  params : Line := (0, [])
  ret : Line := (0, [])
  blocks : Array SrcBlock := #[]
deriving Inhabited

def lines (s : String) : List Line := Id.run do
  let mut out : Array Line := #[]
  let mut n := 0
  for l in s.splitOn "\n" do
    n := n + 1
    unless l.startsWith "#" do out := out.push (n, l.splitOn " ")
  -- the text ends with a newline
  if out.back? == some (n, [""]) then out := out.pop
  return out.toList

def nat (line : Nat) (s : String) : M Nat :=
  if s.length > 9 then fail line s!"number expected, not '{s}'" else
  match s.toNat? with
  | some n => if toString n == s then pure n else fail line s!"number expected, not '{s}'"
  | none => fail line s!"number expected, not '{s}'"

/-- Lines from `l` as long as the first token is `key`. -/
def takeKey (key : String) (l : List Line) : Array Line × List Line := go #[] l
where
  go (acc : Array Line) : List Line → Array Line × List Line
    | (n, k :: ts) :: l => if k == key then go (acc.push (n, ts)) l else (acc, (n, k :: ts) :: l)
    | l => (acc, l)

def one (key : String) : List Line → M (Line × List Line)
  | (n, k :: ts) :: l => if k == key then pure ((n, ts), l) else fail n s!"'{key}' expected"
  | (n, []) :: _ => fail n s!"'{key}' expected"
  | [] => throw s!"the file ends where '{key}' is expected"

def isTerm (s : String) : Bool := s == "goto" || s == "ret" || s == "throw"

partial def blocks (acc : Array SrcBlock) : List Line → M (Array SrcBlock × List Line)
  | (n, "block" :: ts) :: l => do
    let h ← match ts with
      | [b] => if b == toString (acc.size + 1) then pure none else fail n s!"block {acc.size + 1} expected"
      | [b, "handler", h] => if b == toString (acc.size + 1) then pure (some (n, [h])) else fail n s!"block {acc.size + 1} expected"
      | _ => fail n "form of a block: block B [handler H]"
    let (i, l) ← one "in" l
    let rec ops (o : Array Line) : List Line → M (Array Line × Line × List Line)
      | (n, k :: ts) :: l => if isTerm k then pure (o, (n, k :: ts), l) else ops (o.push (n, k :: ts)) l
      | (n, []) :: _ => fail n "operation expected"
      | [] => throw "the file ends inside of a block"
    let (o, t, l) ← ops #[] l
    blocks (acc.push { handler := h, no := n, inn := i, ops := o, term := t }) l
  | l => pure (acc, l)

def func (l : List Line) : M (SrcFn × List Line) := do
  let ((n, ts), l) ← one "fn" l
  let (name, st, reason) ← match ts with
    | [name, "checked"] => pure (name, Status.checked, "")
    | [name, "library"] => pure (name, Status.library, "")
    | [name, "model"] => pure (name, Status.model, "")
    | name :: "trusted" :: r => pure (name, Status.trusted, " ".intercalate r)
    | _ => fail n "form of a function: fn NAME checked|library|model|trusted [REASON]"
  if name == "_" || name == "" then fail n "this is no name of a function"
  let (regions, l) := takeKey "region" l
  let (vars, l) := takeKey "var" l
  let (params, l) ← one "params" l
  let (ret, l) ← one "ret" l
  let (bs, l) ← if st == .trusted then pure (#[], l) else blocks #[] l
  if st != .trusted && bs.isEmpty then fail n s!"{name} has no blocks"
  let ((e, ts), l) ← one "end" l
  unless ts.isEmpty do fail e "'end' expected"
  return ({ line := n, name, status := st, reason, regions, vars, params, ret, blocks := bs }, l)

structure Src where
  optimized : Bool
  entry : Line
  fns : Array SrcFn

partial def funcs (acc : Array SrcFn) (l : List Line) : M (Array SrcFn) := match l with
  | [(_, ["end"])] => pure acc
  | (_, ["end"]) :: (n, _) :: _ => fail n "nothing expected after the end of the file"
  | [] => throw "the file has no 'end'"
  | l => do let (f, l) ← func l; funcs (acc.push f) l

def file (s : String) : M Src := do
  let l := lines s
  let ((n, v), l) ← one "borrowck" l
  unless v == ["2"] do fail n "only version 2 of the format is supported"
  let ((n, st), l) ← one "stage" l
  let opt ← match st with
    | ["typed"] => pure false
    | ["optimized"] => pure true
    | _ => fail n "stage typed or optimized expected"
  let (e, l) ← one "entry" l
  return { optimized := opt, entry := e, fns := ← funcs #[] l }

/-! ## Names to indices -/

structure Env where
  fns : HashMap String Nat
  globs : HashMap String Nat
  regs : HashMap Nat Reg
  vars : HashMap Nat Var
  nblocks : Nat

def Env.var (e : Env) (n : Nat) (s : String) : M Var := do
  match e.vars[← nat n s]? with
  | some v => pure v
  | none => fail n s!"variable {s} is not declared"

def Env.ovar (e : Env) (n : Nat) (s : String) : M (Option Var) := if s == "_" then pure none else some <$> e.var n s

def Env.fn (e : Env) (n : Nat) (s : String) : M Nat := match e.fns[s]? with
  | some f => pure f
  | none => fail n s!"function {s} is not in the file"

def Env.reg (e : Env) (n : Nat) (s : String) : M Reg := do
  match e.regs[← nat n s]? with
  | some r => pure r
  | none => fail n s!"region {s} is not declared"

/-- A block that has predecessors. -/
def Env.block (e : Env) (n : Nat) (s : String) : M Nat := do
  let b ← nat n s
  if b == 1 then fail n "block 1 has no predecessors" else
  if b == 0 || b > e.nblocks then fail n s!"there is no block {s}" else pure (b - 1)

def op (e : Env) : Line → M Op
  | (n, "alloc" :: d :: vs) => return .alloc (← e.var n d) (← vs.mapM (e.var n))
  | (n, "copy" :: d :: vs) => return .copy (← e.var n d) (← vs.mapM (e.var n))
  | (n, ["load", d, v]) => return .load (← e.var n d) (← e.var n v)
  | (n, ["store", v, x]) => return .store (← e.var n v) (← e.var n x)
  | (n, ["read", v]) => return .read (← e.var n v)
  | (n, ["write", v]) => return .write (← e.var n v)
  | (n, ["global", d, g]) => return .global (← e.var n d) (e.globs[g]?.getD 0)
  | (n, "call" :: d :: f :: vs) => return .call (← e.ovar n d) (← e.fn n f) (← vs.mapM (e.ovar n))
  | (n, "spawn" :: d :: f :: vs) => return .spawn (← e.var n d) (← e.fn n f) (← vs.mapM (e.ovar n))
  | (n, ["join", d, v]) => return .join (← e.var n d) (← e.var n v)
  | (n, ["send", v, x]) => return .send (← e.var n v) (← e.var n x)
  | (n, ["recv", d, v]) => return .recv (← e.var n d) (← e.var n v)
  | (n, ["pres", k, v]) => return .pres (← e.var n k) (← e.var n v)
  | (n, ["ptr", d, k]) => return .ptr (← e.var n d) (← e.var n k)
  | (n, ["pacc", p, off, len, m]) => do
    let w ← if m == "r" then pure false else if m == "w" then pure true else fail n "r or w expected"
    return .pacc (← e.var n p) (← nat n off) (← nat n len) w
  | (n, ["unpres", k]) => return .unpres (← e.var n k)
  | (n, ["fin", v, f]) => return .fin (← e.var n v) (← e.fn n f)
  | (n, "release" :: i :: vs) => return .release (← nat n i) (← vs.mapM (e.var n))
  | (n, ts) => fail n s!"unknown operation '{" ".intercalate ts}'"

def term (e : Env) : Line → M Term
  | (n, "goto" :: bs) => if bs.isEmpty then fail n "goto needs a block" else return .goto (← bs.mapM (e.block n))
  | (_, ["ret"]) => return .ret none
  | (n, ["ret", v]) => return .ret (some (← e.var n v))
  | (_, ["throw"]) => return .throw
  | (n, ts) => fail n s!"unknown end of a block '{" ".intercalate ts}'"

def distinct (n : Nat) (what : String) (l : List Nat) : M Unit := do
  let mut seen : HashMap Nat Unit := {}
  for x in l do
    if seen.contains x then fail n s!"{what} {x} is repeated"
    seen := seen.insert x ()

/-! ## Trusted functions -/

/-- The most general body for a signature without `fin` regions. `F` has the declared variables, `rs` are the regions of the
parameters other than 0. `globals` is the function that returns any global. -/
def trusted (F : Func) (rs : List Reg) (globals : Nat) : Func := Id.run do
  let n := F.vars.size
  let ps := F.params.filterMap id
  let ptrs := ps.filterMap fun p => match F.kind p with | .ptr _ n => some (p, n) | _ => none
  let objs (r : Reg) := ps.filter fun p => F.kind p == .obj && F.reg p == r
  let loc := F.modes.size
  let rs' := loc :: rs
  -- variables: `s0`, `x0` in region 0, and `t r`, `x r` in each other region
  let s0 := n
  let x0 := n + 1
  let regs := rs'.zip (List.range rs'.length) |>.map fun (r, i) => (r, n + 2 + 2 * i, n + 3 + 2 * i)
  let vars := F.vars ++ #[(0, .obj), (0, .obj)] ++ (regs.map fun (r, _, _) => #[(r, Kind.obj), (r, .obj)]).foldl (· ++ ·) #[]
  let G := { F with vars, modes := F.modes.push .loc }
  let small := s0 :: regs.map fun (_, t, _) => t
  let free (r : Reg) := !ptrs.any fun (p, _) => F.reg p == r
  -- what can happen while the pointers in `r` with `ok r` are not needed any more
  let steps (ok : Reg → Bool) : List (List Op) :=
    [[.load x0 s0, .copy s0 [s0, x0]], [.alloc x0 [s0], .copy s0 [s0, x0]], [.call (some x0) globals [], .copy s0 [s0, x0]], [.read s0]] ++
    (regs.map fun (r, t, x) =>
      [[.load t t], [.copy t [t, s0]], [.alloc x [t, s0], .copy t [t, x]], [.load x0 t, .copy s0 [s0, x0]], [.copy s0 [s0, t]], [.read t]] ++
      (if G.writable r then [[.write t]] else []) ++
      (if G.writable r && ok r then [[.store t t]] else []) ++
      (if G.owned r && ok r then [[.release 0 [t], .copy t [s0]]] else [])).flatten
  let rets : List Term := match F.ret with
    | .none => [.ret none]
    | .shared => [.ret (some s0)]
    | .new => .ret (some s0) :: (regs.filter fun (r, _, _) => G.owned r).map fun (_, t, _) => .ret (some t)
    | .reg R => .ret (some s0) :: (regs.filter fun (r, _, _) => r == R).map fun (_, t, _) => .ret (some t)
  let ends := .throw :: rets
  let start : Block := {
    inn := ofList ps
    ops := .copy s0 (objs 0) :: regs.map fun (r, t, _) => .copy t (objs r)
    term := .goto [1] }
  -- a hub at block `at`, from where each of the blocks `bs` can be reached, and then block `next` if it is not 0
  let phase (at' : Nat) (inn : VarSet) (steps : List (List Op)) (next : Bool) : Array Block :=
    let k := steps.length + ends.length
    #[{ inn, term := .goto ((List.range k).map (at' + 1 + ·) ++ if next then [at' + 1 + k] else []) }] ++
    (steps.map fun ops => { inn, ops, term := .goto [at'] }).toArray ++
    (ends.map fun t => { inn := inn, term := t }).toArray
  if ptrs.isEmpty then
    return { G with blocks := #[start] ++ phase 1 (ofList small) (steps fun _ => true) false }
  let acc := (ptrs.map fun (p, n) => [Op.pacc p 0 n false] :: if G.writable (F.reg p) then [[.pacc p 0 n true]] else []).flatten
  let first := phase 1 (ofList (small ++ ptrs.map (·.1))) (acc ++ steps free) true
  return { G with blocks := #[start] ++ first ++ phase (1 + first.size) (ofList small) (steps fun _ => true) false }

/-! ## Programs -/

def fn (fns globs : HashMap String Nat) (globals : Nat) (f : SrcFn) : M (Func × FnInfo) := do
  -- regions
  let mut regs : HashMap Nat Reg := HashMap.empty.insert 0 0
  let mut modes : Array Mode := #[.loc]
  for (n, ts) in f.regions do
    let [r, m] := ts | fail n "form of a region: region R borrow|mut|move|fin"
    let r ← nat n r
    if regs.contains r then fail n s!"region {r} is repeated, or 0"
    let m ← match m with
      | "borrow" => pure Mode.borrow | "mut" => pure .mut | "move" => pure .move | "fin" => pure .fin
      | _ => fail n "borrow, mut, move or fin expected"
    regs := regs.insert r modes.size
    modes := modes.push m
  let nparam := modes.size
  -- variables
  let mut ids : HashMap Nat Var := {}
  let mut names : Array String := #["0"]
  for (n, ts) in f.vars do
    let v :: _ := ts | fail n "form of a variable: var V R [token | ptr K N]"
    let i ← nat n v
    if i == 0 || ids.contains i then fail n s!"variable {i} is repeated, or 0"
    ids := ids.insert i names.size
    names := names.push v
  let mut vars : Array (Reg × Kind) := #[(0, .obj)]
  for (n, ts) in f.vars do
    let _ :: r :: k := ts | fail n "form of a variable: var V R [token | ptr K N]"
    let r ← nat n r
    unless regs.contains r do
      regs := regs.insert r modes.size
      modes := modes.push .loc
    let k ← match k with
      | [] => pure Kind.obj
      | ["token"] => pure Kind.tok
      | ["ptr", "0", m] => pure (Kind.ptr 0 (← nat n m))
      | ["ptr", k, m] => match ids[← nat n k]? with
        | some i => pure (Kind.ptr i (← nat n m))
        | none => fail n s!"variable {k} is not declared"
      | _ => fail n "form of a variable: var V R [token | ptr K N]"
    vars := vars.push (regs[r]?.getD 0, k)
  let e : Env := { fns, globs, regs, vars := ids, nblocks := f.blocks.size }
  -- signature
  let (n, ps) := f.params
  let params ← ps.mapM (e.ovar n)
  distinct n "parameter" (params.filterMap id)
  let (n, r) := f.ret
  let ret ← match r with
    | ["none"] => pure Ret.none
    | ["new"] => pure .new
    | ["0"] => pure .shared
    | [r] =>
      let r ← e.reg n r
      if r < nparam then pure (.reg r) else fail n "the result is in a region without a 'region' line"
    | _ => fail n "form of the result: ret none|new|0|R"
  let mut F : Func := { vars, modes, params, ret, blocks := #[] }
  for p in params.filterMap id do
    if F.reg p ≥ nparam then fail n s!"parameter {names[p]!} is in a region without a 'region' line"
    if F.kind p == .tok then fail n s!"parameter {names[p]!} is a token"
  let show1 (p : Option Var) : String := match p with
    | none => "_"
    | some p =>
      let m := if F.reg p == 0 then "shared" else match F.mode (F.reg p) with
        | .borrow => s!"borrow:{F.reg p}" | .mut => s!"mut:{F.reg p}" | .move => s!"move:{F.reg p}" | .fin => s!"fin:{F.reg p}" | .loc => "?"
      match F.kind p with | .ptr _ n => s!"{m}(pointer, {n} bytes)" | _ => m
  let sret := match ret with | .none => "none" | .new => "new" | .shared => "shared" | .reg r => s!"in {r}"
  let info : FnInfo := { name := f.name, status := f.status, reason := f.reason, vars := names,
                         sig := s!"({", ".intercalate (params.map show1)}) -> {sret}" }
  if f.status == .trusted then
    if modes.contains .fin then fail f.line s!"the trusted function {f.name} has a 'fin' region"
    let rs := ((params.filterMap id).map F.reg).eraseDups.filter (· != 0)
    let body := trusted F rs globals
    return (body, { info with text := body.blocks.map fun b => (b.ops.map fun o => reprStr o).toArray.push (reprStr b.term) })
  let mut bs : Array Block := #[]
  let mut text : Array (Array String) := #[]
  for b in f.blocks do
    let h ← b.handler.mapM fun (n, h) => e.block n (h.headD "")
    let inn ← b.inn.2.mapM (e.var b.inn.1)
    distinct b.inn.1 "variable" inn
    bs := bs.push { handler := h, inn := ofList inn, ops := ← b.ops.toList.mapM (op e), term := ← term e b.term }
    text := text.push ((b.ops.push b.term).map fun (n, ts) => s!"line {n}: {" ".intercalate ts}")
  F := { F with blocks := bs }
  return (F, { info with text })

def Op.quiet (F : Func) : Op → Bool
  | .send _ _ | .recv _ _ | .spawn _ _ _ | .join _ _ => false
  | .store v _ => F.reg v != 0
  | _ => true

/-- The largest set of functions that satisfies `checkQuiet`. -/
def quiet (fs : Array Func) : Array Bool := Id.run do
  let mut q := fs.map fun F => F.blocks.all fun b => b.ops.all (Op.quiet F)
  let mut callers : Array (List Nat) := fs.map fun _ => []
  for i in [0:fs.size] do
    for b in fs[i]!.blocks do
      for o in b.ops do
        if let .call _ f _ := o then callers := callers.modify f (i :: ·)
  let mut work := (List.range fs.size).filter (!q[·]!)
  -- each function enters `work` at most once
  for _ in [0:fs.size] do
    let f :: w := work | break
    work := w
    for c in callers[f]! do
      if q[c]! then
        q := q.set! c false
        work := c :: work
  return q

def program (s : Src) : M File := do
  let mut fns : HashMap String Nat := {}
  let mut globs : HashMap String Nat := {}
  for f in s.fns do
    if fns.contains f.name then fail f.line s!"function {f.name} is repeated"
    fns := fns.insert f.name fns.size
    for b in f.blocks do
      for (_, ts) in b.ops do
        if let ["global", _, g] := ts then
          unless globs.contains g do globs := globs.insert g globs.size
  -- returns any of the globals, or one that the program does not name
  let anyGlobal : Func := {
    vars := #[(0, .obj)]
    modes := #[.loc]
    params := []
    ret := .shared
    blocks := #[{ term := .goto ((List.range (globs.size + 1)).map (· + 1)) }] ++
      (List.range (globs.size + 1)).toArray.map fun g => { ops := [.global 0 g], term := .ret (some 0) } }
  let mut fs : Array Func := #[]
  let mut info : Array FnInfo := #[]
  for f in s.fns do
    let (F, i) ← fn fns globs s.fns.size f
    fs := fs.push F
    info := info.push i
  fs := fs.push anyGlobal
  info := info.push { name := "(any global)", status := .library, text := anyGlobal.blocks.map fun b => (b.ops.map fun o => reprStr o).toArray.push (reprStr b.term) }
  let (n, e) := s.entry
  let entry ← match e with
    | [e] => match fns[e]? with
      | some e => pure e
      | none => fail n s!"the entry point {e} is not in the file"
    | _ => fail n "form of the entry point: entry NAME"
  return { optimized := s.optimized, info, prog := { funcs := fs, entry, quiet := quiet fs } }

def parse (s : String) : M File := do program (← file s)

end Borrowck.Parse

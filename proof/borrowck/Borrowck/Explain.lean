import Borrowck.Parse
/-! # Why a program was rejected. Only for messages: the verdict is that of `check`. -/
namespace Borrowck
open Parse

def members (U : VarSet) (n : Nat) : List Var := (List.range n).filter U.testBit

def explainVars (I : FnInfo) (vs : List Var) : String := ", ".intercalate (vs.map fun v => I.vars[v]?.getD s!"v{v}")

/-- Which arguments of a call are wrong. -/
def explainArgs (F G : Func) (I : FnInfo) (U : VarSet) (as : List (Option Var)) : String := Id.run do
  unless shapeOk G G.params as do return "the arguments do not fit to the parameters in number or kind"
  let ps := pairs G.params as
  for (p, a) in ps do
    unless argOk F G U ps (p, a) do
      let m := match G.mode (G.reg p) with | .borrow => "borrow" | .mut => "mut" | .move => "move" | .fin => "fin" | .loc => "shared"
      return s!"argument {I.vars[a]?.getD ""} cannot be passed to a '{m}' parameter of this kind, or belongs to another region than other arguments for the same region"
  for x in ps do
    for y in ps do
      unless aliasOk F G x y do
        return s!"arguments {I.vars[x.2]?.getD ""} and {I.vars[y.2]?.getD ""} are in one region, but the callee keeps them apart"
  return "the result is in the wrong region"

def explainOp (P : Program) (F : Func) (I : FnInfo) (U : VarSet) (o : Op) : String :=
  let bad := o.uses.filter (!U.testBit ·)
  if !bad.isEmpty then s!"{explainVars I bad} cannot be used here: it was given away, released, invalidated, or not assigned"
  else match o with
  | .call _ f as => match P.funcs[f]? with
    | some G => explainArgs F G I U as
    | none => "no such function"
  | .spawn _ f as => match P.funcs[f]? with
    | some G => if argsOk F G U as then "a task takes no pointer, 'borrow' or 'mut' argument, and its handle is in a region of this function"
      else explainArgs F G I U as
    | none => "no such function"
  | .fin _ f => if isFinalizer P f then "the object is not writable here" else
      "the function cannot be a finalizer: it needs one parameter in a 'fin' region, 'ret none', and no communication with other tasks"
  | _ => "this operation is not allowed for the regions or kinds of its operands"

def explainFn (P : Program) (F : Func) (I : FnInfo) : List String := Id.run do
  let mut msgs : Array String := #[]
  let n := F.vars.size
  unless wellFormed F do msgs := msgs.push s!"{I.name}: malformed function"
  unless sub (F.block 0).inn (ofList (F.params.filterMap id)) do msgs := msgs.push s!"{I.name}: 'in' of block 1 has more than the parameters"
  for i in [0:F.blocks.size] do
    let b := F.block i
    let txt (k : Nat) := (I.text[i]?.bind (·[k]?)).getD ""
    let handler (U : VarSet) (k : Nat) : Array String := match b.handler with
      | some H => if sub (F.block H).inn U then #[] else
          #[s!"{I.name}, {txt k}: the handler, block {H + 1}, needs {explainVars I (members (remove (F.block H).inn U.testBit) n)}"]
      | none => #[]
    unless handlerVars F b.handler do
      msgs := msgs.push s!"{I.name}, block {i + 1}: the handler needs a token, or a pointer into a preserve region of this function"
    let mut U := b.inn
    let mut k := 0
    for o in b.ops do
      unless opOk P F U o do msgs := msgs.push s!"{I.name}, {txt k}: {explainOp P F I U o}"
      let U' := remove U (opKill P F o)
      msgs := msgs ++ handler U' k
      U := insertOpt U' o.dst
      k := k + 1
    unless termOk F U b.term do
      match b.term with
      | .goto bs => for c in bs do
          unless sub (F.block c).inn U do
            msgs := msgs.push s!"{I.name}, {txt k}: block {c + 1} needs {explainVars I (members (remove (F.block c).inn U.testBit) n)}"
      | _ => msgs := msgs.push s!"{I.name}, {txt k}: the result does not fit to the signature, or cannot be used here"
    if b.term == .throw then msgs := msgs ++ handler U k
  return msgs.toList

def explain (f : File) : List String := Id.run do
  let P := f.prog
  let mut msgs : List String := []
  for i in [0:P.funcs.size] do
    let F := P.funcs[i]!
    unless checkFunc P F do msgs := msgs ++ explainFn P F f.info[i]!
  unless checkQuiet P do msgs := msgs ++ ["internal error in the reader: wrong set of quiet functions"]
  unless entryOk P do msgs := msgs ++ ["the entry point has a pointer or a finalizer argument"]
  return msgs

end Borrowck

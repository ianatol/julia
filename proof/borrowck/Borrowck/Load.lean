import Borrowck.Parse
import Lean
/-! `certificate "FILE"` is the program in a file, as read by `Parse` when this is compiled. The path starts at this package. -/
namespace Borrowck
open Lean Elab Term

elab "certificate " file:str : term => do
  let text ← IO.FS.readFile file.getString
  match Parse.parse text with
  | .error e => throwErrorAt file "{file.getString}: {e}"
  | .ok f =>
    let src := (repr f.prog).pretty 100000
    match Parser.runParserCategory (← getEnv) `term src with
    | .error e => throwErrorAt file "cannot quote the program: {e}"
    | .ok stx => elabTermEnsuringType stx (some (mkConst ``Program))

end Borrowck

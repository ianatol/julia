import Borrowck.Infer
import Borrowck.Parse
open Borrowck

/-- `borrowck-verify FILE...`: check the functions in each file. Exit code 1 if one is rejected. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: borrowck-verify [-v] FILE..."
    return 2
  let verbose := args.contains "-v"
  let mut bad := false
  for a in args.filter (· ≠ "-v") do
    let text ← IO.FS.readFile a
    match Parse.file text >>= Parse.program with
    | .error e => IO.println s!"{a}: {e}"; bad := true
    | .ok l =>
      let cs := inferAll l.prog
      let mut allok := true
      for i in [0:l.nreal] do
        let F := l.prog[i]!
        let c := cs[i]!
        let drops := F.code.foldl (fun n i => match i.op with | .drop .. => n + 1 | _ => n) 0
        if checkFunc l.prog F c then
          IO.println s!"ok        {l.names[i]!} ({drops} drops)"
        else
          IO.println s!"REJECTED  {l.names[i]!} ({drops} drops)"
          allok := false
          if verbose then for m in explain l.prog F c do IO.println s!"          {m}"
      if !allok then bad := true
      else if l.nreal == l.prog.size then
        -- the hypothesis of `check_sound` for the whole program
        if check l.prog cs then IO.println s!"{a}: whole program checked"
        else IO.println s!"{a}: whole program REJECTED"; bad := true
      else IO.println s!"{a}: checked, assuming {l.prog.size - l.nreal} callee signatures"
  return if bad then 1 else 0

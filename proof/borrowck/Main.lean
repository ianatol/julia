import Borrowck.Explain
import Borrowck.Axioms
open Borrowck Borrowck.Parse

def usage : String := "usage: borrowck-verify [-q] FILE...
Check certificates of the borrow checker (Compiler/src/ssair/borrowck_format.md).
Exit code: 0 if all are accepted, 1 if one is not accepted, 2 if one cannot be read. -q prints only one line for each file."

/-- Check one file and return the exit code. -/
def verify (quiet : Bool) (name : String) : IO UInt32 := do
  let text ← try some <$> IO.FS.readFile name catch e => do IO.println s!"{name}: UNREADABLE: {e}"; pure none
  let some text := text | return 2
  match parse text with
  | .error e =>
    IO.println s!"{name}: MALFORMED: {e}"
    return 2
  | .ok f =>
    let entry := f.info[f.prog.entry]!.name
    let what := if f.optimized then s!"hints of {entry}" else s!"program {entry}"
    -- `check_sound f.prog : check f.prog = true → Safe f.prog`
    if check f.prog then
      let count (s : Status) := (f.info.filter (·.status == s)).size
      IO.println s!"{name}: {if f.optimized then "ACCEPTED" else "PROVEN"}: {what} ({count .checked} checked, {count .library - 1} library, {count .model} model, {count .trusted} trusted functions)"
      unless quiet do
        if f.optimized then
          IO.println "  This is about one compiled function. It assumes the signatures below, which the typed certificate has to prove."
        for i in f.info do
          if i.status == .trusted then IO.println s!"  trusted: {i.name}{i.sig}{if i.reason == "" then "" else " : " ++ i.reason}"
        for i in f.info do
          if i.status == .model then IO.println s!"  model: {i.name}{i.sig} : assumed to do the same as the function that it replaces"
      return 0
    else
      IO.println s!"{name}: REJECTED: {what}"
      unless quiet do
        let msgs := explain f
        for m in msgs.take 50 do IO.println s!"  {m}"
        if msgs.length > 50 then IO.println s!"  ... and {msgs.length - 50} more"
      return 1

def main (args : List String) : IO UInt32 := do
  let quiet := args.contains "-q"
  let files := args.filter (· != "-q")
  if files.isEmpty || files.any (·.startsWith "-") then
    IO.eprintln usage
    return 2
  let mut rc := 0
  for a in files do rc := max rc (← verify quiet a)
  return rc

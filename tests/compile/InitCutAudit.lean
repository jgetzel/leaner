import Leaner.Annot.Expect
import Hpl.Back.Startup
open Lean

def nmOut (args : Array String) : IO (List (List String)) := do
  let r ← IO.Process.output { cmd := "nm", args }
  return (r.stdout.splitOn "\n").map (fun l => (l.splitOn " ").filter (· ≠ "")) |>.filter (· ≠ [])

@[expect elab] def audit : IO Unit := do
  let pre := (← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }).stdout.trimAscii.toString
  let lib := pre ++ "/lib/lean"
  let init : Std.HashSet String := Std.HashSet.ofList <| (← nmOut #["--defined-only", lib ++ "/libInit.a"]).filterMap fun
    | [_, t, n] => if t.length == 1 && "TDBR".contains t.front then some n else none
    | _ => none
  let rtDef : Std.HashSet String := Std.HashSet.ofList <| (← nmOut #["--defined-only", lib ++ "/libleanrt.a"]).filterMap fun
    | [_, _, n] => some n
    | _ => none
  let rtUndef := (← nmOut #["-u", lib ++ "/libleanrt.a"]).filterMap (·[1]?)
  let used := (rtUndef.filter fun s => !rtDef.contains s && init.contains s).eraseDups
  unless used.length > 20 do throw (IO.userError "nm found no runtime calls into Init")
  for s in used do
    unless Hpl.Startup.runtimeCallsInit.contains s do
      throw (IO.userError s!"the runtime calls {s} of Init, which Startup.runtimeCallsInit does not list (re-audit for this toolchain)")

#eval audit

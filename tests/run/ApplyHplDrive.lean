import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive Harness.Strip System

@[expect script "{dir}", msg "^ok: ApplyHpl: "]
def main (args : List String) : IO UInt32 := finish "ApplyHpl" do
  let d ← fresh args.head!
  let live ← cc "tests/Harness/live.c" #[] (some (d / "live.o"))
  let livehpl ← cc "tests/Harness/live.c" #["-DHPL_RUNTIME_HPL"] (some (d / "livehpl.o"))
  for (k, p) in [("shared", "Closure"), ("compile", "Lambda")] do
    let src := d / s!"{p}.lean"
    IO.FS.writeFile src (stripExpect (← IO.FS.readFile s!"tests/{k}/{p}.lean"))
    let refc := d / s!"{p}.ref.c"
    discard <| ok (← exec "lean" #["-c", refc.toString, src.toString]) s!"lean {p}"
    linkOk #[← cc refc] (d / s!"{p}.ref") #[live.toString]
    let h ← hplOk d p src.toString #["--runtime", "leaner", "-Z", "allow-rt", "--root", "hpl_rt_live_blocks"]
    must (has (← IO.FS.readFile h.c) "hpl_rt_apply_1(lean_object* f") s!"{p}'s C has no hpl_rt_apply_1 (HplRt.Apply's glue)"
    linkOk #[← cc h.c] (d / p) #[livehpl.toString]
    let a ← runRaw d s!"{p}.ref" (d / s!"{p}.ref")
    let b ← runRaw d p (d / p)
    sameRaw a b s!"{p}'s stdout, stderr or exit code under --runtime leaner"
    if p == "Lambda" then
      must (hasLn b.text "leak 0") "Lambda's second round leaves more live blocks under --runtime leaner"
  return "tests/shared/Closure.lean and tests/compile/Lambda.lean under --runtime leaner (HplRt.Apply's glue in their C) print Lean's stdout, stderr and exit code; Lambda leaks nothing in a second round"

import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def refRun (d : FilePath) (tag file : String) (args : Array String) : IO String := do
  let rc := d / s!"{tag}-ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, file]) s!"lean {file}"
  let bin := (d / s!"{tag}-ref").toString
  discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", "armv7-linux", rc.toString, bin])) s!"Lean's C of {file} did not build for armv7-linux"
  return (← ok (← exec "runtime/leanrt/cross.sh" (#["run", "armv7-linux", bin] ++ args)) s!"ref run {file}").out

def hplRun (d : FilePath) (tag file : String) (extra args : Array String) : IO String := do
  let rt := #["--runtime", "leaner", "-Z", "allow-rt", "--target", "armv7-linux"]
  let h ← hplOk d tag file (rt ++ extra)
  let bin := (d / tag).toString
  discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", "armv7-linux", h.c.toString, bin]) #[("HPL_CROSS_CFLAGS", some "-fsanitize=shift,signed-integer-overflow -fsanitize-trap=all")]) s!"hpl's C of {file} ({tag}) did not build for armv7-linux"
  let q ← exec "runtime/leanrt/cross.sh" (#["run", "armv7-linux", bin] ++ args)
  must (q.code == 0) s!"hpl's build of {file} ({tag}) failed on armv7-linux (exit {q.code}; 132: a sanitizer trap)\n{q.out}{q.err}"
  return q.out

def sameC (d : FilePath) (tag file : String) : IO Unit := do
  let rt := #["--runtime", "leaner", "-Z", "allow-rt"]
  let x86 ← hplOk d s!"{tag}-x86" file (rt ++ #["--target", "x86_64-linux"])
  let none' ← hplOk d s!"{tag}-none" file rt
  must ((← IO.FS.readFile x86.c) == (← IO.FS.readFile none'.c)) s!"--target x86_64-linux changed the C of {file}"

@[expect script "{dir}", msg "^ok: Usize32: "]
def main (args : List String) : IO UInt32 := finish "Usize32" do
  let d ← fresh args.head!
  let probes : List (String × String × List (Array String)) :=
    [("Usize32", "tests/shared/Usize32.lean", [#[], #["-Z", "soa=all"]]),
     ("Usize32Soa", "tests/shared/Usize32Soa.lean", [#[], #["-Z", "soa=all"]]),
     ("Usize32Nat", "tests/shared/Usize32Nat.lean", [#[]])]
  let mut runs := 0
  for (tag, file, variants) in probes do
    for a in ["7", "1000"] do
      let ref ← refRun d s!"{tag}-{a}" file #[a]
      for (extra, i) in variants.zipIdx do
        let out ← hplRun d s!"{tag}-{a}-{i}" file extra #[a]
        must (out == ref) s!"{file} {extra} {a} on armv7-linux: leaner --target armv7-linux prints other than Lean's build for armv7-linux\n{ref}\n---\n{out}"
        runs := runs + 1
    sameC d tag file
  return s!"USize wraparound at 2^32, shifts by 31/32/63/64, max values, a 32-bit loop, a List.foldr with a USize land (Fuse.Foldr's forward fold and its unit) and planar arrays of USize fields (-Z soa=all) print Lean's output for armv7-linux under leaner --target ({runs} builds under qemu-user with shift traps), --target x86_64-linux keeps the C"

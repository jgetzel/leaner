import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def strict : Array String := #["-Werror=implicit-function-declaration", "-Werror=implicit-int", "-Werror=int-conversion"]

def cParts (d : FilePath) (tag : String) : IO (Array FilePath) := do
  let parts := (← d.readDir).filter (fun e => e.fileName.startsWith s!"{tag}.part" && e.fileName.endsWith ".c")
  return #[d / s!"{tag}.c"] ++ parts.map (·.path)

@[expect script "{dir}", msg "^ok: HelperDecl: "]
def main (args : List String) : IO UInt32 := finish "HelperDecl" do
  let d ← fresh args.head!
  let rt := #["--runtime", "leaner", "-Z", "allow-rt"]
  let mut n := 0
  for (f, tag) in [("tests/shared/Cross32.lean", "cr"), ("tests/run/HandleLeak.lean", "hl"), ("tests/run/FileIO.lean", "fi"), ("tests/run/TaskHpl.lean", "th")] do
    for (mode, flags) in [("single", #[]), ("rt", rt), ("split", rt ++ #["--split", "3"])] do
      let sd := d / s!"{tag}-{mode}"
      IO.FS.createDirAll sd
      discard <| hplOk sd tag f flags
      for c in ← cParts sd tag do
        discard <| ok (← exec "leanc" (strict ++ #["-fsyntax-only", c.toString])) s!"{f} under {mode}: {c} uses a helper it does not declare"
        n := n + 1
  for tg in ["armv7-linux", "aarch64-linux"] do
    for (f, tag) in [("tests/shared/Cross32.lean", "cr")] do
      let sd := d / s!"{tag}-{tg}"
      IO.FS.createDirAll sd
      let h ← hplOk sd tag f (rt ++ #["--target", tg])
      discard <| ok (← exec "runtime/leanrt/cross.sh" ((← jobsFlag) ++ #["cc", tg, h.c.toString, (sd / "bin").toString]) #[("HPL_CROSS_CFLAGS", some (" ".intercalate strict.toList))]) s!"{f} for {tg}: the C uses a helper it does not declare"
      n := n + 1
  return s!"{n} translation units declare every helper they use"

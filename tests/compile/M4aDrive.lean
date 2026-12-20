import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let c := (d / "bmm.c").toString
  discard <| runOk "hpl Matmul" hplExe #["tests/corpus/lean/Matmul.lean", "-o", c, "--decl", "matmul", "--decl", "fill"]
  if ← emitOnly then return "emit only"
  let ls := (← IO.FS.readFile c).splitOn "\n"
  let hdr := ls.zipIdx.filter fun (l, _) => l.startsWith "/* hpl: " && l.endsWith "matmul.spec_1._redArg._hpl_t._hpl_fast */"
  let some (_, i) := hdr.head? | fail "no fast inner loop of matmul"
  let lo := i + 1
  let hi := (ls.zipIdx.find? fun (l, k) => k > i && l.startsWith "/* hpl: ").map (·.2 + 1) |>.getD (ls.length + 1)
  let (rc, _, err) ← R.parts <$> leancRaw #["--cc=clang", "--plain", "-O3", "-DNDEBUG", "-c", c, "-o", (d / "bmm.o").toString, "-Rpass=loop-vectorize"]
  unless rc == 0 do fail s!"leanc exits {rc}\n{tailOf err}"
  let vec := (err.splitOn "\n").filterMap fun l =>
    match l.splitOn "bmm.c:" with
    | _ :: r :: _ =>
      match r.splitOn ": remark: vectorized loop" with
      | pos :: _ :: _ =>
        match (pos.splitOn ":").head?.bind String.toNat? with
        | some ln => if ln > lo && ln < hi then some ("bmm.c:" ++ r) else none
        | none => none
      | _ => none
    | _ => none
  match vec with
  | [] => fail s!"clang did not vectorize the inner loop (lines {lo}-{hi})\n{tailOf err}"
  | v :: _ => return s!"{v}"

@[expect script "{dir}", msg "^ok: M4a: "]
def main (args : List String) : IO UInt32 := finish "M4a" (check args.head!)

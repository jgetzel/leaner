import Lean
import Harness.Base
import Harness.Strip
import Harness.BorrowEntry
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def xid (t : String) : List String :=
  let key := "error["
  (t.splitOn key).drop 1 |>.filterMap fun p =>
    match p.splitOn "] keep@" with
    | a :: b :: _ =>
      let d := b.toList.takeWhile Char.isDigit
      let rest := String.ofList (b.toList.drop d.length)
      if !a.isEmpty && a.all (fun c => ('a' ≤ c && c ≤ 'z') || c == '.' || c == '-') && !d.isEmpty && rest.startsWith ": parameter 0 of bump"
      then some s!"error[{a}] keep@{String.ofList d}: parameter 0 of bump" else none
    | _ => none

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let root ← IO.currentDir
  let xu := root / d
  for e in ← (FilePath.mk "tests/reject/m3/xmod").readDir do
    IO.FS.writeFile (xu / e.fileName) (← IO.FS.readFile e.path)
  IO.FS.createDirAll (xu / "hpli")
  let pfx := (← runOk "prefix" "lean" #["--print-prefix"]).trimAscii.toString
  let xp := s!"{xu}:{root}/.lake/build/lib/lean"
  let env := #[("LEAN_PATH", some xp)]
  let hplx := (root / hplExe).toString
  let xh (args : Array String) : IO (UInt32 × String) := R.merged <$> exec hplx (#["--runtime", "lean"] ++ args) env xu
  let must (what : String) (r : UInt32 × String) : IO String := do
    unless r.1 == 0 do fail s!"{what}\n{tailOf r.2}"
    return r.2
  discard <| runOk "XUniqLib" "lean" #["-o", "XUniqLib.olean", "-c", "lib.ref.c", "XUniqLib.lean"] env xu
  discard <| must "the library does not build" (← xh #["XUniqLib.lean", "-o", "lib.c"])
  IO.FS.writeFile (xu / "hpli" / "XUniqLib.hpli") (← IO.FS.readFile (xu / "lib.hpli"))
  let hl ← IO.FS.readFile (xu / "lib.hpli")
  let bumpW := (lns hl).filter fun l => seqIn l ["\"fn\":\"bump\",\"kind\":\"worker\"", "\"params\":[{\"borrow\":false,\"mode\":\"unique\",", "\"ret\":{\"mode\":\"unique\","]
  if bumpW.isEmpty then fail "bump's worker record lacks its unique modes"
  let rs ← records (xu / "lib.hpli")
  let bs ← symOf rs "bump" "worker"
  let lc := lns (← IO.FS.readFile (xu / "lib.c"))
  let entry := lc.zipIdx.filter fun (l, _) => l.startsWith s!"LEAN_EXPORT lean_object* {bs}(" && l.endsWith ") {"
  let okEntry := entry.any fun (_, i) => has (" ".intercalate (lc.drop i |>.take 3)) s!"x_0 = hpl_ensure_exclusive(x_0); return {bs}___hpl_u(x_0, x_1);"
  unless okEntry do fail s!"bump's exported worker {bs} is not an entry that makes its unique argument exclusive"
  let be ← Harness.BorrowEntry.check #[(xu / "lib.hpli").toString]
  unless be.isEmpty do fail s!"an exported entry makes a borrowed parameter exclusive\n{"\n".intercalate be.toList}"
  discard <| must "Accept is rejected" (← xh #["Accept.lean", "-o", "Accept.c", "-Z", "disable=clone", "--hpli", "hpli"])
  let rsym ← symOf rs "bump" "refined"
  let n := ((lns (← IO.FS.readFile (xu / "Accept.c"))).filter fun l => has l s!"= {bs}(" || has l s!"= {rsym}(").length
  unless n ≥ 2 do fail "Accept does not call bump's worker (or refined clone) twice"
  let (c1, e1) ← xh #["Reject.lean", "-o", "Reject.c", "-Z", "disable=clone", "--hpli", "hpli"]
  if c1 == 0 then fail "Reject is accepted"
  if ← (xu / "Reject.c").pathExists then fail "Reject wrote C"
  discard <| must "Accept is rejected with library copies" (← xh #["Accept.lean", "-o", "AcceptCopy.c", "--hpli", "hpli"])
  if (← xh #["Reject.lean", "-o", "RejectCopy.c", "--hpli", "hpli"]).1 == 0 then fail "Reject is accepted with library copies"
  let lib := (← IO.FS.readFile (xu / "XUniqLib.lean")).splitOn "\n" |>.filter (!·.startsWith "import XUniqLib")
  let rj := (← IO.FS.readFile (xu / "Reject.lean")).splitOn "\n" |>.filter (!·.startsWith "import")
  IO.FS.writeFile (xu / "One.lean") ("\n".intercalate (lib ++ rj) ++ "\n")
  let (c2, e2) ← xh #["One.lean", "-o", "One.c"]
  if c2 == 0 then fail "Reject in one module is accepted"
  if (xid e1).isEmpty || xid e1 != xid e2 then fail s!"Reject's diagnostic is not the one-module program's\n{tailOf e1}\n{tailOf e2}"
  if (← xh #["Accept.lean", "-o", "NoI.c", "-Z", "disable=clone"]).1 == 0 then fail "Accept is accepted without the interface"
  discard <| must "Shared is rejected" (← xh #["Shared.lean", "-o", "Shared.c", "-Z", "disable=clone", "--hpli", "hpli"])
  let sc ← IO.FS.readFile (xu / "Shared.c")
  for f in ["fill", "Tab.put"] do
    let s ← symOf rs f "worker"
    unless has sc s!"= {s}(" do fail s!"Shared does not call the worker {s}"
  let ir := (root / ".lake" / "build" / "ir" / "Hpl").toString
  let mut outs : Array (String × String × String) := #[]
  for v in ["ref", "hpl"] do
    let x := if v == "ref" then ".ref" else ""
    leanc "cc lib" #["-O3", "-c", (xu / s!"lib{x}.c").toString, "-o", (xu / s!"lib.{v}.o").toString]
    for m in ["Accept", "Shared"] do
      if v == "ref" then discard <| runOk "lean -c" "lean" #["-c", s!"{m}.ref.c", s!"{m}.lean"] env xu
      leanc "cc" #["-O3", "-c", (xu / s!"{m}{x}.c").toString, "-o", (xu / s!"{m}.{v}.o").toString]
      leanc "link" #[(xu / s!"{m}.{v}.o").toString, (xu / s!"lib.{v}.o").toString, s!"{ir}/Annot.c.o.export", s!"{ir}/Annot/NoAlloc.c.o.export", s!"{ir}/Annot/Ext.c.o.export", s!"{ir}/Annot/ExpectClause.c.o.export", s!"{pfx}/lib/lean/libmimalloc_paranoid.a", "-o", (xu / s!"{m}.{v}").toString]
      let (c, o) ← R.merged <$> exec "timeout" #["120", (xu / s!"{m}.{v}").toString] (#[("LEAN_BACKTRACE", some "0")])
      unless c == 0 do fail s!"{m} ({v}) failed or timed out"
      outs := outs.push (m, v, o)
  for m in ["Accept", "Shared"] do
    let o (v : String) := (outs.find? fun (a, b, _) => a == m && b == v).map (·.2.2)
    unless o "ref" == o "hpl" do fail s!"{m}: output differs from Lean's"
  return "another module's unique parameter and result hold through the interface (Accept: output equal; Reject: the one-module diagnostic, no C); bump's exported worker is an entry that makes its argument exclusive; shared arrays passed to the workers of fill and Tab.put: output equal"

@[expect script "{dir}", msg "^ok: XUniq: "]
def main (args : List String) : IO UInt32 := finish "XUniq" (check args.head!)

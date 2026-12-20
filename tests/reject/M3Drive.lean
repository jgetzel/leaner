import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def count (d : FilePath) : IO Nat := return (← d.readDir).filter (·.fileName.endsWith ".lean") |>.size

@[expect script "{dir}", msg "^ok: M3: "]
def main (args : List String) : IO UInt32 := finish "M3" do
  let d ← absDir (← fresh args.head!)
  let lp ← IO.getEnv "LEAN_PATH"
  let lean := #[("LEAN_PATH", some (s!"{(← IO.currentDir) / ".lake/build/lib/lean"}" ++ (match lp with | some v => ":" ++ v | none => "")))]
  let nr ← count "tests/reject/m3/reject"
  let na ← count "tests/reject/m3/accept"
  must (nr ≥ 25 && na ≥ 25) s!"the suites need 25 programs each (reject {nr}, accept {na})"
  IO.FS.writeFile (d / "ExplainCmd.lean") (← IO.FS.readFile "tests/reject/m3/ExplainCmd.lean")
  let c ← exec "lean" #["ExplainCmd.lean"] lean (cwd := some d)
  must (c.code == 0 && hasLine (c.out ++ c.err) (·.startsWith "ExplainCmd.lean:2 var sumTo@0.x_0 x_0 n shared") && hasLine (c.out ++ c.err) (has · " site ")) s!"#hpl_explain printed no records\n{tailOf (c.out ++ c.err)}"
  let ed (n : String) : IO String := do
    let r ← exec "python3" #["-I", "server.py", s!"{n}.lean"] #[] (cwd := some "tests/reject/m3/editor")
    must (r.code == 0) s!"editor {n}: exit {r.code}\n{tailOf r.both}"
    return r.out
  let ok ← ed "EditorOk"
  for w in ["hint 3:26 after `(xs` label `<borrowed>`", "hint 3:45 after `(k` label `<shared>`", "hint 4:24 after `(ys` label `<unique>`", "hint 4:49 after `(n` label `<shared>`"] do
    must (has ok w) s!"editor: missing {w}\n{ok}"
  let an ← ed "EditorAnnotate"
  must (has an "action 4:24-4:33 `Array Nat` -> `unique (Array Nat)`") s!"editor: no annotate quick fix\n{an}"
  let cp ← ed "EditorCopy"
  must (has cp "action 5:16-5:18 `xs` -> `(copy xs)`" && has cp "action 6:2-6:4 `xs` -> `(copy xs)`") s!"editor: no copy quick fix\n{cp}"
  let ann := d / "ann"
  IO.FS.createDirAll ann
  let mut mods := 0
  for e in (← FilePath.readDir "tests/corpus/annotated").qsort (·.fileName < ·.fileName) do
    let m := e.fileName
    if m.endsWith ".lean" && m.front.isUpper then
      IO.FS.writeFile (ann / m) (← IO.FS.readFile e.path)
      let h ← hplAt ann (ann / s!"{m}.c") m #["--report"]
      must (h.code == 0) s!"tests/corpus/annotated/{m}: rejected\n{h.text}"
      mods := mods + 1
  IO.FS.writeFile (ann / "Mutant.lean") ((← IO.FS.readFile "tests/corpus/annotated/Matmul.lean") ++ "\n@[noinline] def twice (a b : unique FloatArray) : FloatArray × FloatArray := (a.push 0.0, b.push 0.0)\n@[noinline] def bad (c : unique FloatArray) : FloatArray × FloatArray := twice c c\n")
  let mu ← hplAt ann (ann / "Mutant.c") "Mutant.lean" #["--report"]
  refused mu "unique.aliased-arg" ["error[unique.aliased-arg] bad@", "nothing written"] "tests/corpus/annotated/Matmul.lean with a violated annotation"
  return s!"{na} accept and {nr} reject programs present; #hpl_explain records; editor: 4 inlay hints, annotate quick fix, 2 copy quick fixes; tests/corpus/annotated: {mods} modules accepted, a violated annotation refused with unique.aliased-arg"

import Leaner.Annot.Expect
import Hpl.Back.EmitC.Program
import Hpl.Pass.DeclFacts
import Harness.Drive
open Harness.Base Harness.Drive System

private def emitOnce (o : Hpl.Decl) (suffix : String) : IO String := do
  let p := Hpl.DeclFacts.program .lp64 { decls := [o] }
  let items ← IO.ofExcept (Hpl.EmitC.cItems (fun n => pure (n.mangle "l_" ++ suffix)) p {})
  return String.join (items.map Hpl.C.Item.print)

private def sharedArray (ct m : String) : IO (String × String) := do
  let blocks := (ct.splitOn "/* hpl: ").drop 1
  let readers := blocks.filter fun b => ((b.takeWhile (· != ' ')).toString.splitOn ".").contains "findPairs"
  for b in blocks do
    unless b.contains " hpl_once_" do continue
    let name := (b.takeWhile (· != ' ')).toString.toName
    let stem := name.mangle "hpl_l_"
    let some head := (lns b).find? (fun l => l.contains (" " ++ stem) && l.endsWith "(void) {") | continue
    let sym := ((head.dropEnd "(void) {".length).toString.splitOn " ").getLast!
    let call := "= " ++ sym ++ "();"
    unless (readers.filter (·.contains call)).length ≥ 2 do continue
    let suffix := (sym.drop stem.length).toString
    let o : Hpl.Decl := {
      name, formals := [], ret := .internal, once := true, internal := true
      body := .let 0 .nat false (.lit (.nat 0)) (.let 1 .internal false (.prim `Array.mkEmpty [0]) (.ret 1))
      baked := some { root := .obj 0, objs := #[.arr #[]] } }
    let original ← emitOnce o suffix
    if ct.contains original then
      let copy ← emitOnce { o with name := name ++ `_hpl_k } suffix
      return (original, copy)
  fail s!"findPairs and its copies do not share a baked empty array ({m})"

private def withCopy (d : FilePath) (m ct : String) : IO FilePath := do
  let (original, copy) ← sharedArray ct m
  must ((← grepN d "static const .* hpl_once_[0-9a-f]*_0 = " ct) ≥ 2 &&
    (← grepN d "static const .* hpl_once_[0-9a-f]*_0 = " (original ++ copy)) == 2 &&
    (← grepQ d "_hpl__k[_a-zA-Z0-9]*\\(void\\) \\{$" copy))
    s!"missing baked declaration or layout copy ({m})"
  let both := d / s!"{m}-copy.c"
  IO.FS.writeFile both (ct ++ "\n" ++ copy)
  return both

@[expect script "{dir}", msg "^ok: OnceCopy: "]
def main (args : List String) : IO UInt32 := finish "OnceCopy" do
  let d ← fresh args.head!
  let g := "tests/run/runtime-wall/game2-pairs/Main.lean"
  let refC := d / "ref.c"
  let refB := d / "ref"
  discard <| okTail (← exec "lean" #["-c", refC.toString, g]) "Lean's build: lean -c"
  discard <| okTail (← exec "leanc" #["-O1", refC.toString, "-o", refB.toString]) "Lean's build: leanc"
  let ref ← okTail (← exec refB.toString #["3", "2", "pairs"]) "Lean's build: ref 3 2 pairs"
  let stub := d / "stub.o"
  discard <| okTail (← exec "leanc" #["-c", "tests/shared/annot_stub.c", "-o", stub.toString]) "leanc annot_stub.c"
  for (m, f) in [("lean", #["--runtime", "lean"]), ("hpl", #["--runtime", "leaner", "-Z", "allow-rt"])] do
    let c := d / s!"{m}.c"
    discard <| okTail (← hplBin (#[g, "-o", c.toString] ++ f)) s!"hpl ({m})"
    let ct ← IO.FS.readFile c
    let both ← withCopy d m ct
    for src in [c, both] do
      let o := src.withExtension "o"
      let bin := src.withExtension ""
      discard <| okTail (← exec "leanc" #["-O1", "-c", src.toString, "-o", o.toString]) s!"game2's C does not compile ({src})"
      discard <| okTail (← exec "leanc" #[o.toString, stub.toString, "-o", bin.toString]) s!"game2's C does not link ({src})"
      let r ← okTail (← exec bin.toString #["3", "2", "pairs"]) s!"{bin} 3 2 pairs"
      must (r.out == ref.out) s!"output differs from Lean's ({bin})\n--- lean\n{tailOf ref.out}\n--- hpl\n{tailOf r.out}"
  return "game2-pairs shares its baked array and matches Lean with and without an emitted layout copy in both runtimes"

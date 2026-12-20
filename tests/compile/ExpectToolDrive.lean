import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def subLead (p r l : String) : String := if l.startsWith p then r ++ (l.drop p.length).toString else l

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let src := "tests/compile/Expect.lean"
  let ex := #["--decl", "sumLoop", "--decl", "cons"]
  let (c1, w1, _) ← R.parts <$> exec hplExe (#[src, "--expect-write"] ++ ex)
  let (c2, w2, _) ← R.parts <$> exec hplExe (#[src, "--expect-write"] ++ ex)
  let wl := w1.splitOn "\n"
  let wls := nonEmpty w1
  let consPrefix := "cons alloc<=1 box<=0 uniq<=0 cat<=0 conv<=0 bignum<=0 lean-call<=0 miss="
  let consBudget (l : String) := ((l.dropPrefix? consPrefix).bind fun s => s.toString.toNat?).isSome
  let consSite : List Tk := [.lit "cons", .opt "._hpl", .lit "#", .dig]
  unless c1 == 0 && c2 == 0 && w1 == w2
      && wl.contains "sumLoop alloc<=0 box<=0 uniq<=0 cat<=0 conv<=0 bignum<=0 lean-call<=0 miss=0"
      && wl.any consBudget
      && wls == (wls.toArray.qsort (· < ·)).toList do
    fail s!"expect: --expect-write\n{w1}"
  let wf := (d / "ex.w").toString
  IO.FS.writeFile wf w1
  let exc := d / "ex.c"
  let (c3, o3, _) ← R.parts <$> exec hplExe (#[src, "--expect", wf] ++ ex ++ #["-o", exc.toString])
  unless c3 == 0 && o3.isEmpty && (← exc.pathExists) && (← bytes exc) > 0 do fail s!"expect: the written file is not accepted\n{o3}"
  let bad0 := (d / "ex.bad0").toString
  let bad := (d / "ex.bad").toString
  IO.FS.writeFile bad0 "# budget\nsumLoop alloc<=0 uniq<=0 conv<=0 miss=0\ncons alloc<=0\n"
  IO.FS.writeFile bad "# budget\nsumLoop alloc<=0 uniq<=0 conv<=0 miss=0\ncons alloc<=0\nbump alloc<=0\nnope alloc<=0\n"
  let ex2 := d / "ex2.c"
  let (c4, e4) ← R.merged <$> exec hplExe (#[src, "--expect", bad] ++ ex ++ #["-o", ex2.toString])
  let l4 := e4.splitOn "\n"
  unless c4 != 0 && !(← ex2.pathExists)
      && l4.any (tkLine ([.lit s!"{src}:", .dig, .lit ": error[expect.alloc] cons: 1 > 0 per iteration; site "] ++ consSite ++ [.lit " alloc ctor=1 ", .any, .lit "; fix: "]))
      && l4.any (tkIn [.lit "error[expect.gone] bump: ", .any, .lit "Lean inlined it"])
      && l4.any (tkIn [.lit "error[expect.gone] nope: "])
      && !l4.any (has · "sumLoop") do
    fail s!"expect: rejected budget\n{e4}"
  let (_, j5) ← R.merged <$> exec hplExe (#[src, "--expect", bad0] ++ ex ++ #["--json"])
  let rs ← jsonLines "expect --json" ("\n".intercalate ((j5.splitOn "\n").filter (·.startsWith "{")))
  let (c6, _) ← R.merged <$> exec hplExe (#[src, "--expect", bad0] ++ ex)
  let (c7, _) ← R.merged <$> exec hplExe (#[src, "--expect", wf] ++ ex)
  unless !rs.isEmpty && rs.all (fun r => jstr r "record" == "diag" && (jstr r "id").startsWith "expect.")
      && jstr rs[0]! "node" == "cons" && tkIn (.lit "site " :: consSite ++ [.lit " alloc "]) (jstr rs[0]! "msg") && c6 != 0 && c7 == 0 do
    fail s!"expect: JSON diag / exit codes\n{j5}"
  let better := (d / "ex.better").toString
  IO.FS.writeFile better "sumLoop alloc<=2\n"
  let (_, _, e8) ← R.parts <$> exec hplExe (#[src, "--report", "--expect", better] ++ ex ++ #["--explain"])
  unless (e8.splitOn "\n").any (has · "ex.better:1: note[expect.better] sumLoop: alloc 0 < 2") do fail s!"expect: better-than-budget note\n{tailOf e8}"
  let conv := d / "ex.conv"
  let convSrc := d / "ExpectConv.lean"
  let convC := d / "conv.c"
  IO.FS.writeFile conv "countAfterPush conv<=0\n"
  IO.FS.writeFile convSrc r#"@[extern "expect_foreign_count"] opaque foreignCount (a : @& Array UInt64) : USize

def countAfterPush (a : Array UInt64) (x : UInt64) : USize := foreignCount (a.push x)
"#
  let (c9, e9) ← R.merged <$> exec hplExe #[convSrc.toString, "--runtime", "lean", "--expect", conv.toString, "-o", convC.toString]
  unless c9 != 0 && !(← convC.pathExists) && (e9.splitOn "\n").any (tkIn [
      .lit "error[expect.conv] countAfterPush: 1 > 0 in the function; site countAfterPush", .nsp,
      .lit "#", .dig, .lit " conv box Array_(UInt64) O(n) for=foreignCount "]) do
    fail s!"expect: conv names the callee\n{tailOf e9}"
  let ea := "tests/compile/ExpectAttr.lean"
  let okc := d / "ok.c"
  let (c10, o10, _) ← R.parts <$> exec hplExe #[ea, "--decl", "sumLoop", "--decl", "cons", "-o", okc.toString]
  unless c10 == 0 && o10.isEmpty && (← okc.pathExists) && (← bytes okc) > 0 do fail s!"expect attr: sumLoop's budget is not accepted\n{o10}"
  let atxt ← IO.FS.readFile ea
  let tightened := replaceFirstPerLine atxt "expect alloc 1" "expect alloc 0"
  changed "cons" atxt tightened
  let rejTxt := mapLines tightened (subLead "@[inline] def bump" "@[inline, expect alloc 0] def bump")
  changed "bump" tightened rejTxt
  let rej := d / "Rej.lean"
  IO.FS.writeFile rej rejTxt
  let rejc := d / "rej.c"
  let (c11, e11) ← R.merged <$> exec hplExe #[rej.toString, "--decl", "sumLoop", "--decl", "cons", "-o", rejc.toString]
  let l11 := e11.splitOn "\n"
  unless c11 != 0 && !(← rejc.pathExists)
      && l11.any (tkIn ([.lit "Rej.lean:", .dig, .lit ": error[expect.alloc] cons: 1 > 0 per iteration; site "] ++ consSite ++ [.lit " alloc "]))
      && l11.any (has · "error[expect.gone] bump: ") && !l11.any (has · "sumLoop") do
    fail s!"expect attr: rejected budget\n{e11}"
  let keyTxt := mapLines atxt (subLead "@[expect alloc 0, conv 0, lean_call 0, miss 0]" "@[expect allocs 0]")
  changed "Key" atxt keyTxt
  let key := d / "Key.lean"
  IO.FS.writeFile key keyTxt
  let keyc := d / "key.c"
  let (c12, e12) ← R.merged <$> exec hplExe #[key.toString, "--decl", "sumLoop", "-o", keyc.toString]
  unless c12 != 0 && !(← keyc.pathExists) && has e12 "unknown expect key `allocs`" do fail s!"expect attr: unknown key\n{e12}"
  let bothTxt := mapLines atxt (subLead "@[expect alloc 0, conv 0, lean_call 0, miss 0]" "@[expect alloc 1]")
  changed "Both" atxt bothTxt
  let both := d / "Both.lean"
  IO.FS.writeFile both bothTxt
  let bexp := (d / "both.exp").toString
  IO.FS.writeFile bexp "sumLoop alloc<=0\ncons alloc<=0\n"
  let (c13, e13) ← R.merged <$> exec hplExe #[both.toString, "--decl", "sumLoop", "--decl", "cons", "--expect", bexp, "-o", (d / "both.c").toString]
  let l13 := e13.splitOn "\n"
  unless c13 != 0 && l13.any (has · "error[expect.alloc] cons: ") && !l13.any (has · "sumLoop") do
    fail s!"expect attr: file and attribute together\n{e13}"
  return "the written file is accepted, rejections carry positions, JSON diagnostics, the better-than-budget note, the conv callee, an unknown key"

@[expect script "{dir}", msg "^ok: ExpectTool: "]
def main (args : List String) : IO UInt32 := finish "ExpectTool" (check args.head!)

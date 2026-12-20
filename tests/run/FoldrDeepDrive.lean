import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FoldrDeep: "]
def main (args : List String) : IO UInt32 := finish "FoldrDeep" do
  let d ← fresh args.head!
  let f := "tests/run/FoldrDeep.lean"
  lean d false "ref.c" f
  let ref := d / "ref"
  linkOk #[← cc (d / "ref.c")] ref
  let (h, lb) ← build d "fd" f #["--runtime", "lean", "--explain"]
  for fn in ["mapped", "branchy", "keep"] do
    must (hasLine h.text fun l => l.startsWith s!"fuse\t{fn}\t" && (l.splitOn "\t")[3]? == some "bounded") s!"{fn}: Foldr did not bound the backward fold\n{h.text}"
  let (_, hb) ← build d "fdh" f #["--runtime", "leaner", "--stack", "65536"]
  for n in ["0", "1", "100", "3000000"] do
    let r ← run ref [n]
    must (r.code == 0) s!"Lean's build fails on {n}\n{r.out}{r.err}"
    same r (← run lb [n]) s!"FoldrDeep {n} (--runtime lean)"
    same r (← run hb [n]) s!"FoldrDeep {n} (--runtime leaner --stack 65536)"
  return "tests/run/FoldrDeep.lean (foldr with non-associative steps: under map, with a branch, building a list) is bounded by Foldr and prints Lean's lines on lists of 0, 1, 100 and 3000000 elements under --runtime lean and under --runtime leaner with a 64 KiB stack, where the deep list must take the array fallback"

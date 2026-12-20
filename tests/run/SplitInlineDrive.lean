import Leaner.Annot.Expect
import Harness.Drive

open Harness.Base Harness.Drive System

def checkParts (d : FilePath) (src : String) : IO String := do
  let parts ← listOf d "Rules.part" ".c"
  let mut callers := 0
  for part in parts do
    let lines ← readLines (d / part)
    let sym := "hpl_l_HplRt_String_append"
    let named (l : String) : Bool := has l s!"{sym}(" || has l s!"{sym}___hpl_in_"
    if lines.any fun l => has l " = " && named l then
      let defs := lines.filter fun l => named l && l.endsWith ") {"
      must (defs.length == 1 && defs.head!.startsWith "static inline __attribute__((always_inline))") s!"{part} calls append without its inline definition"
      callers := callers + 1
  must (callers ≥ 2) s!"only {callers} parts call append"
  let objs ← (#["Rules.c"] ++ parts).mapM fun (file : String) => cc (d / file)
  let bin := d / "rules"
  linkOk objs bin
  for n in ["0", "1000"] do
    let stock ← ok (← exec "lean" #["--run", src, n]) "lean Rules"
    same stock (← run bin [n]) s!"Rules {n}"
  return s!"{callers} parts inline append and the linked program matches Lean"

@[expect script "{dir}", msg "^ok: SplitInline: "]
def main (args : List String) : IO UInt32 := finish "SplitInline" do
  let d ← fresh args.head!
  let src := "tests/corpus/real/lean/Rules.lean"
  hplTo d src "Rules.c" #["--split", "auto"]
  checkParts d src

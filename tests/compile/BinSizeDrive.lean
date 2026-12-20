import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def posAfter (l p : String) : Bool :=
  l.startsWith p && (match (l.toList.drop p.length).head? with
    | some c => c ≥ '1' && c ≤ '9'
    | none => false)

def sumBytes (j : Lean.Json) (k : String) : Except String Nat := do
  let a ← (← j.getObjVal? k).getArr?
  a.foldlM (fun n r => do return n + (← r.getObjValAs? Nat "bytes")) 0

def totals (txt js : String) : Except String Bool := do
  let j ← Lean.Json.parse js
  let some t := (lns txt).find? (·.startsWith "binsize total ") | throw "no binsize total line"
  let mut p : List (String × String) := []
  for w in ((t.splitOn " ").drop 2).filter (· != "") do
    match w.splitOn "=" with
    | [k, v] => p := (k, v) :: p
    | _ => throw s!"not k=v: {w}"
  let get := fun (k : String) => ((p.lookup k).bind String.toNat?).getD 0
  let f := get "file"
  let o ← sumBytes j "origins"
  let s ← sumBytes j "sections"
  let tot ← j.getObjValAs? Nat "total"
  return f == tot && get "origins" == o && get "sections" == s && o + s ≤ f && f - o - s < 65536 && p.lookup "file" != none

@[expect script "{dir}", msg "^ok: BinSize: "]
def main (args : List String) : IO UInt32 := finish "BinSize" do
  let d ← fresh args.head!
  let src ← stripped d "tests/compile/RtInit.lean"
  let c := d / "RtInit.c"
  discard <| okTail (← hplBin #[src.toString, "--runtime", "lean", "-o", c.toString]) "hpl tests/compile/RtInit.lean"
  if ← emitOnly then return "emit only"
  let o := d / "bs.o"
  let bin := d / "bs"
  let map := d / "bs.map"
  discard <| okTail (← exec "leanc" #["--plain", "-O3", "-c", c.toString, "-o", o.toString]) "leanc --plain -O3 -c RtInit.c"
  discard <| okTail (← exec "leanc" #[o.toString, "-o", bin.toString, s!"-Wl,-Map={map}"]) "leanc bs.o"
  let txt := (← okTail (← exec "python3" #["-I", "tests/compile/binsize.py", map.toString, bin.toString]) "tests/compile/binsize.py").out
  let js := (← okTail (← exec "python3" #["-I", "tests/compile/binsize.py", map.toString, bin.toString, "--json"]) "tests/compile/binsize.py --json").out
  for og in ["leanrt", "Init", "gmp", "uv", "bs.o"] do
    must (hasLine txt (posAfter · s!"binsize origin={og} bytes=")) s!"no origin {og}\n{txt}"
  must (hasLine txt (posAfter · "binsize section=.symtab bytes=")) s!"no .symtab line\n{txt}"
  match totals txt js with
  | .ok true => pure ()
  | .ok false => fail s!"totals do not add up (or text and JSON differ)\n{txt}"
  | .error e => fail s!"totals do not add up (or text and JSON differ): {e}\n{txt}"
  return "tests/compile/binsize.py origins and sections add up to the file, text and JSON agree"

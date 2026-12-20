import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplBin hplExe lean leanc run workDir finish)
open Harness.Checks

def cutLast (s sep : String) : String :=
  match s.splitOn sep with
  | [_] => s
  | ps => sep.intercalate ps.dropLast

def uOf (s : String) : String :=
  match s.splitOn "._hpl_t." with
  | [a, b] =>
    match b.splitOn "." with
    | c :: rest => if c.startsWith "_hpl_cp_" then a ++ "._hpl_u." ++ ".".intercalate rest else a ++ "._hpl_u." ++ b
    | [] => s
  | _ => s

def cpFree (s : String) : String :=
  ".".intercalate ((s.splitOn ".").filter (!·.startsWith "_hpl_cp_"))

def lastCount (l : String) : Option Nat :=
  match l.splitOn "\"count\":" with
  | _ :: _ :: _ => (String.ofList ((l.splitOn "\"count\":").getLast!.toList.takeWhile Char.isDigit)).toNat?
  | _ => none

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let src ← stageSrc d "tests/compile/Version.lean"
  let vd := #["--decl", "sumRange", "--decl", "loopN", "--decl", "loopS", "--decl", "rowSum", "--decl", "scaleRow", "--decl", "matmul", "--decl", "keepRange"]
  let rep := (← okTail (← hplBin (#[src, "--report"] ++ vd)) s!"hpl {src} --report").out
  let pc := (d / "vprof.c").toString
  discard <| runOk "profile build" hplExe (#[src, "-o", pc, "--profile"] ++ vd)
  if ← emitOnly then
    lean d false "vref.c" src
    return "emit only"
  leanc "cc vprof" #["-O3", pc, "-o", (d / "vprof").toString]
  let jl := d / "vprof.jsonl"
  let prof ← okTail (← run (d / "vprof") [] #[("HPL_PROFILE", some jl.toString)]) "profile executable"
  lean d false "vref.c" src
  leanc "cc vref" #["-O3", (d / "vref.c").toString, "-o", (d / "vref").toString]
  let ref ← okTail (← run (d / "vref")) "Lean reference executable"
  unless prof.out == ref.out do fail "profile build changes the output"
  let pls := (← IO.FS.readFile jl).splitOn "\n"
  let vc ← IO.FS.readFile pc
  let countOf (id : String) : Nat :=
    (pls.filter (has · s!"\"site\":\"{id}\",")).foldl (fun s l => s + (lastCount l).getD 0) 0
  let mut nv := 0
  let mut vcount : List (String × Nat) := []
  let mut vlib : List String := []
  let mut vuser : List String := []
  for l in rep.splitOn "\n" do
    let f := l.splitOn " "
    if f.length < 6 || f[1]! != "site" || f[3]! != "call" then continue
    let callee := f[5]!
    let fastSlow := ["_hpl_fast", "_hpl_slow", "_hpl_fast._hpl", "_hpl_slow._hpl"].any (fun s => callee.endsWith s)
    let shapeOk := f.length == 6 || (f.length == 7 && f[6]!.startsWith "guard=" && (f[6]!.drop 6).toString.all Char.isDigit)
    unless fastSlow && shapeOk do continue
    let id := f[2]!
    if has callee "matmul.spec_3" || id.startsWith "matmul#" then continue
    let b := cutLast (cutLast (uOf callee) "._hpl_u._hpl_") "._hpl_"
    if has vc s!"/* hpl: {b}._hpl_r */" then continue
    let cur := (vcount.lookup callee).getD 0
    vcount := (callee, cur + countOf id) :: vcount.filter (·.1 != callee)
    nv := nv + 1
    let idb := cutLast id "#"
    if idb.endsWith "._hpl_lib" || has idb "._hpl_lib._hpl_" then vlib := callee :: vlib else vuser := callee :: vuser
  unless (rep.splitOn "\n").any fun l =>
    let f := l.splitOn " "
    f.length == 7 && f[1]! == "site" && f[2]!.startsWith "loopN#" && (f[2]!.drop 6).toString.all Char.isDigit && f[2]!.length > 6 &&
      f[3]! == "call" && f[4]! == "-" && f[5]! == "loopN._hpl_slow" && f[6]! == "guard=0" do fail "loopN's slow call has no guard number"
  for (callee, _) in vcount do
    if vlib.contains callee && !vuser.contains callee then continue
    let k : Nat := vcount.foldl (fun s (c, n) => if cpFree c == cpFree callee then s + n else s) 0
    unless k > 0 do fail s!"the test never calls {cpFree callee}"
  unless nv ≥ 16 do fail s!"only {nv} fast/slow call sites seen"
  return s!"the report's {nv} fast/slow call sites join the profile's counts; every callee a user site names is called, counted over its callpat copies; the profile build's output is Lean's"

@[expect script "{dir}", msg "^ok: Version: "]
def main (args : List String) : IO UInt32 := finish "Version" (check args.head!)

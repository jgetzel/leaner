import Lean.Data.Json
import Harness.Base

open Lean System Harness.Base

namespace Harness.BorrowEntry

def lastCall (l : String) : Option String := Id.run do
  let cs := l.toList.toArray
  let mut best := none
  for p in [13:cs.size] do
    if cs[p - 1]! == ' ' then
      let mut e := p
      while e < cs.size && wordCh cs[e]! do e := e + 1
      if e > p && e < cs.size && cs[e]! == '(' then best := some (String.ofList (cs.extract p e).toList)
  return best

def ensureIdx? (l : String) : Option Nat := do
  guard (l.startsWith "x_")
  let r := dropS 2 l
  let ds := r.toList.takeWhile Char.isDigit
  guard (!ds.isEmpty && (dropS ds.length r).startsWith " = hpl_ensure_")
  (String.ofList ds).toNat?

def ensured (c : String) : Array (String × Array Nat) := Id.run do
  let ls := (c.splitOn "\n").toArray
  let mut out := #[]
  let mut i := 0
  while i < ls.size do
    let l := ls[i]!
    let mut next := i + 1
    if (cHead l).1.contains "LEAN_EXPORT" && l.endsWith ") {" then
      if let some n := lastCall l then
        let mut j := i + 1
        let mut xs := #[]
        while j + 1 < ls.size && (ensureIdx? ls[j]!).isSome do
          xs := xs.push (ensureIdx? ls[j]!).get!
          j := j + 1
        if !xs.isEmpty then
          out := out.push (n, xs)
          next := j
    i := next
  return out

def strField (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok s => s
  | .error _ => ((j.getObjVal? k).toOption.map (·.compress)).getD "None"

def check (hplis : Array String) : IO (Array String) := do
  let mut bad := #[]
  for h in hplis do
    let stem := String.ofList (h.toList.take (h.length - 5))
    let p : FilePath := stem
    let base := p.fileName.getD ""
    let dir := p.parent.getD "."
    let sibs ← (do
      let es ← (if dir.toString.isEmpty then (FilePath.mk ".") else dir).readDir
      pure (es.filterMap fun e =>
        if e.fileName.startsWith (base ++ ".") && e.fileName.endsWith ".c" && e.fileName.length ≥ base.length + 3
        then some (stem ++ dropS base.length e.fileName) else none)) <|> pure #[]
    let mut ens : Array (String × Array Nat) := #[]
    for cf in #[stem ++ ".c"] ++ sibs.qsort (· < ·) do
      if let .ok c ← (IO.FS.readFile cf).toBaseIO then ens := ens ++ ensured c
    for l in lns (← IO.FS.readFile h) do
      if l.trimAscii.isEmpty then continue
      let r ← IO.ofExcept (Json.parse l)
      let sym := (r.getObjValAs? String "sym").toOption
      let e := ((ens.filter fun x => some x.1 == sym).back?.map (·.2)).getD #[]
      let ps := ((r.getObjVal? "params").toOption.bind (·.getArr?.toOption)).getD #[]
      for i in [0:ps.size] do
        if (ps[i]!.getObjValAs? Bool "borrow").toOption == some true && e.contains i then
          bad := bad.push s!"{h}: {strField r "fn"} ({strField r "kind"}) parameter {i}"
  return bad

def main (hplis : List String) : IO UInt32 := do
  let bad ← check hplis.toArray
  if bad.isEmpty then return 0
  IO.eprintln ("\n".intercalate (bad.toList.take 50) ++ (if bad.size > 50 then s!"\n... {bad.size} in all" else ""))
  return 1

end Harness.BorrowEntry

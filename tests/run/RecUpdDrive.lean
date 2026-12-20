import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def kvOf (l : String) : List (String × String) :=
  ((l.splitOn " ").drop 1).filterMap fun f => match f.splitOn "=" with
    | k :: v :: rest => some (k, "=".intercalate (v :: rest))
    | _ => none

def check : IO String := do
  let cases := ["scalar", "arrPush", "arrSet", "arrModify", "arrMapScalar", "arrMapStruct", "nest2Scalar", "nest2Set", "nest2Map", "nest3Scalar", "nest3Set", "viaFn", "viaFnNested", "viaClosure", "viaStateM", "viaRefModify", "sharedScalar", "sharedSet"]
  let (c1, ru, e1) ← R.parts <$> exec "tests/run/recupd.sh" cases.toArray
  unless c1 == 0 do fail s!"RecUpd: tests/run/recupd.sh exits {c1}\n{tailOf e1}"
  let ls := (chompNl ru).splitOn "\n"
  let mut bad : List String := []
  for l in ls do
    let v := kvOf l
    let get (k : String) : String := (v.lookup k).getD ""
    let shared := get "case" == "sharedSet"
    unless get "hpl_allocs" == (if shared then "1000" else "0") && get "hpl_bytes" == (if shared then "216000" else "0") do
      bad := s!"a record update allocates or copies: {l}" :: bad
    if get "case" == "arrSet" && get "lean_allocs" != "1000" then
      bad := s!"the counter does not see the allocations of Lean (1 entity per update): {l}" :: bad
  unless bad.isEmpty && ls.length == 18 do fail s!"RecUpd: {"\n".intercalate bad.reverse} ({ls.length} lines)\n{ru}"
  IO.println "ok: RecUpd: 17 record-update shapes allocate nothing per update; a live structure copies only the written array"
  let kc := ["scalar", "nest3Set", "viaUnknown"]
  let (c2, rk, e2) ← R.parts <$> exec "tests/run/recupd.sh" kc.toArray
  unless c2 == 0 do fail s!"RecUpd: with viaUnknown: tests/run/recupd.sh exits {c2}\n{tailOf e2}"
  let flat := (rk.splitOn "\n").filter fun l =>
    ["scalar", "nest3Set"].any (fun c => tkIn [.lit s!"case={c} ", .any, .lit " hpl_allocs=0 hpl_bytes=0 "] l)
  unless flat.length == 2 do fail s!"RecUpd: a World in references took the flat layout away from the cases beside it\n{rk}"
  return "a World in references in Lean's layout leaves the other cases flat"

@[expect script "{dir}", msg "^ok: RecUpd: "]
def main (_ : List String) : IO UInt32 := finish "RecUpd" check

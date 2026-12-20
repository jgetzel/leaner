module

public import Hpl.Sem.Interp
public import Hpl.Spec.Pipeline
public import Hpl.Base.Options
import Hpl.Base.Io

import Lean.Data.Json
import Lean.Data.Json.Basic

public section

open Lean Meta

namespace Hpl.Oracle
open Interp

abbrev Stage := Pipeline.Snap

def requiredRoles : List Pipeline.StageRole := [.placeElab, .argproj, .closure, .cse, .unbox]

def Stage.counted (s : Stage) : Bool := s.phase.counted

structure Opts where
  cases : Nat := 8
  seed : UInt64 := 1
  steps : Nat := 200000
  json : Bool := false
  plant : Option String := none
  typed : Bool := false
  mainArgs : Option (List String) := none
  only : List String := []
  noRoots : Bool := false
  dump : List String := []
  dumpForm : Options.DumpForm := .ir
  dumpInput : Option String := none
  types : Bool := false
  castCheck : Bool := false
  threads : Nat := 1
  code : Option UInt64 := none
  setup : String := ""
  keyOnly : Bool := false
  cfg : Options.Config := {}
  trace : Bool := false
  noBake : Bool := false
  checkLog : Option String := none
  cacheDir : Option String := none
  commit : Option String := none

def esc (s : String) : String := s.replace "\\" "\\\\" |>.replace "\t" "\\t" |>.replace "\n" "\\n"

def record (json : Bool) (kind site fn : String) (kv : List (String × String)) : String :=
  if json then (Json.mkObj ((([("record", "oracle"), ("kind", kind), ("site", site), ("fn", fn)] ++ kv).map
      fun (k, v) => (k, toJson v)))).compress
  else "\t".intercalate (["oracle", kind, site, fn] ++ kv.map fun (k, v) => s!"{k}={esc v}")

def phase (o : Opts) (what : String) : IO Unit := do
  unless o.trace do return
  let rss ← (do
    let l := ((← Hpl.Io.readForPrint "/proc/self/statm").splitOn " ")
    pure ((l[1]!.toNat!) * 4096 / 1048576)) <|> pure 0
  IO.eprintln s!"oracle-phase\t{what}\tms={← IO.monoMsNow}\trss_mb={rss}"

end Hpl.Oracle

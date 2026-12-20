module

public import Hpl.Driver.Mid
import Hpl.Driver.Driver.CScan
import Hpl.Front.Import.RtEntry
import Hpl.Back.Startup
import Hpl.Base.Io
import Hpl.Front.CSym
import Hpl.Back.Ffi
import Gear.CText
import Hpl.Front.IRUtil
public import Hpl.Back.Rt
import Lean.Elab.Frontend

public section

open Lean Compiler.LCNF

namespace Hpl.Driver

private def openReason (r : Closed.Rec) : String :=
  match r.kind with
  | "call" => "hpl's code uses code hpl did not compile: --runtime leaner links none of Lean's compiled code"
  | "closure" => "a closure of hpl's reaches code that is not hpl's"
  | "conv" => "a layout conversion at a boundary with code that is not hpl's"
  | "init" => "the C calls a toolchain module's initialiser"
  | k => s!"an edge out of hpl's code ({k})"

def runtimeCheck (defs : Array Live.Def) (names : Array Name) (modName : Name) (diag : String × Bool) (explain hplRt : Bool)
    (openRs : Array (Closed.Rec × String)) (allow : Bool := false) (ffiRs : Array Rt.Rec := #[]) (wrapRs : Array Rt.Rec := #[])
    (mainProviders : Array String := #[]) (live : Std.HashSet String := {})
    (renames : List (String × String) := []) (alloc : String → Bool := fun _ => false) : CoreM (Bool × Array String) := do
  let (rs, fns) ← rtRecords defs names (openRs.map (·.1)) renames
  let referenced := Std.HashSet.ofArray (rs.map (·.sym))
  let needs := mainProviders.filter fun n => live.contains n || referenced.contains n
  let deferred := Std.HashSet.ofArray needs
  let rs := rs.filter (fun r => !deferred.contains r.sym && !alloc r.sym) ++ ffiRs
  let ls ← rs.mapM (renderRt diag.1 diag.2 modName fns)
  let wls ← wrapRs.mapM (renderRt diag.1 diag.2 modName fns)
  let sumLine := if diag.2 then
      (Json.mkObj ([("record", Json.str "rt-count"), ("pos", Json.str s!"{diag.1}:1"), ("n", Json.num rs.size)] ++
        Rt.areas.map fun a => (a, Json.num (rs.filter (·.area == a)).size))).compress
    else Rt.summaryLine (rs ++ wrapRs)
  if explain then
    (ls ++ wls).forM fun l => Hpl.Io.eline l
    Hpl.Io.eline sumLine
  if hplRt && !(rs.isEmpty && openRs.isEmpty) then
    let mut whyR : Array String := #[]
    let mut whyO : Array String := #[]
    let mut warn : Array String := #[]
    for (r, l) in rs.zip ls do
      if allow && Rt.partialOk r && !renames.any (·.2 == r.sym) then warn := warn.push s!"{l}: warning: {Rt.reason r}; linked from Lean's runtime (-Z allow-rt)"
      else whyR := whyR.push s!"{l}: {Rt.reason r}"
    for (r, l) in openRs do
      if allow then warn := warn.push s!"{l}: warning: {openReason r}; linked from Lean's compiled code (-Z allow-rt)"
      else whyO := whyO.push s!"{l}: {openReason r}"
    for w in warn do Hpl.Io.eline w
    unless whyR.isEmpty && whyO.isEmpty do
      let closedLine := Closed.summaryLine (openRs.map (·.1))
      throwError "{"\n".intercalate (whyR ++ whyO).toList}\nhpl: --runtime leaner: {Rt.summaryLine rs}; {closedLine}: the program cannot close, {whyR.size} symbol(s) of Lean's runtime and {whyO.size} edge(s) out of hpl's code {if allow then "need Lean's runtime start-up even under -Z allow-rt" else "left"}; nothing written. Use --runtime lean, which links Lean's runtime"

  return (rs.isEmpty && openRs.isEmpty, needs)

end Hpl.Driver

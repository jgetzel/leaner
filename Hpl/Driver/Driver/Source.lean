module

public import Lean.CoreM
public import Lean.Elab.InfoTree.Types
public import Lean.DeclarationRange
public import Hpl.Pass.Report
import Hpl.Front.IRKey
import Hpl.Front.LeanWf
import Hpl.Front.Prim
import Lean.Elab.InfoTree.Util

public section

open Lean

namespace Hpl.Driver

private def readRanges (project : DeclarationRange → α) (names : Array Name) (all : Bool) : CoreM (Report.Ranges α) := do
  let env ← getEnv
  let localRange (n : Name) : CoreM (Option DeclarationRange) := do
    if (env.getModuleIdxFor? n).isSome || !env.contains n then return none
    return (← findDeclarationRanges? n).map (·.range)
  let hosts : Std.HashSet String := if all then {} else names.foldl (fun s n => s.insertMany (Prim.atHosts n)) {}
  let mut ranges : Report.Ranges α := {}
  if all || !hosts.isEmpty then
    for (n, _) in env.constants.map₂.toList do
      if all || (n.isStr && hosts.contains n.getString!) then
        if let some r ← localRange n then
          ranges := { order := ranges.order.push n, data := ranges.data.insert n (project r) }
  for n in (names.foldl addNameAndPrefixes {}).toArray do
    unless ranges.data.contains n do
      if let some r ← localRange n then
        ranges := { ranges with data := ranges.data.insert n (project r) }
  return ranges

def readPositions (names : Array Name) (all := false) : CoreM Report.Ranges :=
  readRanges (·.pos.line) names all

def position (file : String) (n : Name) : CoreM String := do
  return (← readPositions #[n]).position file n

private def srcKey (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.ctorInfo v) => Report.ctorKey v.induct v.cidx
  | _ => c

private def patRanges (s : Syntax) (acc : Array (String.Pos.Raw × String.Pos.Raw) := #[]) : Array (String.Pos.Raw × String.Pos.Raw) :=
  let acc := if !s.isOfKind ``Parser.Term.matchAlt then acc else match s[1].getPos?, s[1].getTailPos? with
    | some a, some b => acc.push (a, b)
    | _, _ => acc
  s.getArgs.foldl (fun acc a => patRanges a acc) acc

private def srcCalls (env : Environment) (fm : FileMap) (trees : Array Elab.InfoTree) : Array (Name × Position) := Id.run do
  let mut parens : Std.HashMap UInt64 (Array (String.Pos.Raw × String.Pos.Raw)) := {}
  for t in trees do
    parens := t.foldInfo (init := parens) fun _ i acc =>
      match i with
      | .ofTermInfo ti =>
        if !(ti.stx.isOfKind ``Parser.Term.paren || ti.stx.isOfKind ``Parser.Term.typeAscription) then acc else
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some a, some b => acc.alter ti.expr.hash fun r => some ((r.getD #[]).push (a, b))
        | _, _ => acc
      | _ => acc
  let mut pats : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  for t in trees do
    pats := t.foldInfo (init := pats) fun _ i acc => match i with
      | .ofCommandInfo ci => patRanges ci.stx acc
      | _ => acc
  let mut out : Array (Name × Nat × Nat × UInt64) := #[]
  for t in trees do
    out := t.foldInfo (init := out) fun _ i acc =>
      match i with
      | .ofTermInfo ti =>
        if ti.stx.isOfKind ``Parser.Term.paren || ti.stx.isOfKind ``Parser.Term.typeAscription then acc else
        match ti.stx.getPos?, ti.expr.getAppFn with
        | some p, .const c _ =>
          let full := (env.find? c).all fun ci => ti.expr.getAppNumArgs ≥ ci.type.getForallBinderNames.length
          let e := (ti.stx.getTailPos?).getD p
          let p := ((parens.getD ti.expr.hash #[]).foldl (fun q (a, b) => if a ≤ q && e ≤ b then a else q) p)
          if ti.expr.isApp && full && !pats.any (fun (a, b) => a ≤ p && p < b) then (let ps := fm.toPosition p; acc.push (c, ps.line, ps.column, ti.expr.hash)) else acc
        | _, _ => acc
      | _ => acc
  let lt (a b : Name × Nat × Nat × UInt64) : Bool :=
    a.2.1 < b.2.1 || (a.2.1 == b.2.1 && (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 &&
      (a.1.toString < b.1.toString || (a.1 == b.1 && a.2.2.2 < b.2.2.2)))))
  let sorted := out.qsort lt
  (sorted.foldl (fun (acc : Array (Name × Nat × Nat × UInt64)) x => if acc.back? == some x then acc else acc.push x) #[]).map
    fun (c, l, col, _) => (srcKey env c, ⟨l, col⟩)

structure SrcInfo where
  ranges : Report.Ranges DeclarationRange
  calls : Array (Name × Position)

def readSrcInfo (src : FileMap × Array Elab.InfoTree) (names : Array Name) : CoreM SrcInfo := do
  let (fm, trees) := src
  let calls := srcCalls (← getEnv) fm trees
  let ranges ← if calls.isEmpty then pure {} else readRanges id names false
  return { ranges, calls }

end Hpl.Driver

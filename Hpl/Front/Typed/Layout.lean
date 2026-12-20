module

public import Hpl.Front.Typed.Sites
public import Hpl.Front.Layout.Of

public section

namespace Hpl.Typed

open Lean Compiler.LCNF

structure StorageKeys where
  private mk ::
  input : Input
  entries : Array (Lean.Expr × Site)
  boundaries : Array Site
  copies : Array (Name × Lean.Expr)

private structure StorageIndex where
  seen : Std.HashSet Lean.Expr := {}
  entries : Array (Lean.Expr × Site) := #[]
  boundaries : Array Site := #[]
  copies : Array (Name × Lean.Expr) := #[]

private def StorageIndex.insert (idx : StorageIndex) (site : Site) (t : Lean.Expr) : StorageIndex :=
  if idx.seen.contains t then idx
  else { idx with seen := idx.seen.insert t, entries := idx.entries.push (t, site) }

private def StorageIndex.add (idx : StorageIndex) (site : Site) : StorageIndex := Id.run do
  if site.role != .value then return idx
  let mut idx := idx
  if let some owner := site.fieldOwner? then
    if owner.role == .value then idx := idx.insert site owner.storage
  if let some p := site.origin? then
    if site.kind matches .arm .. | .rhs _ (.proj ..) _ then idx := idx.insert site p.view.storage
  for endpoint in [site.source, site.target] do
    if endpoint.view.role == .value then idx := idx.insert site endpoint.view.storage
    let t := endpoint.formal.consumeMData
    unless t.isVoid || t.isErased || endpoint.formal == endpoint.view.storage do
      idx := idx.insert site endpoint.formal
  if let some v := site.castFrom? then
    if v.role == .value && v.storage != site.source.view.storage then idx := idx.insert site v.storage
  if let .argument _ call pos none := site.kind then
    if let .named n _ := call.target then
      if pos.index == 1 && copyPrim n then
        idx := { idx with copies := idx.copies.push (site.decl, pos.operand.expected.storage) }
  match site.source.convention, site.target.convention with
  | .boundary .., _ | _, .boundary .. => return { idx with boundaries := idx.boundaries.push site }
  | _, _ => return idx

def SiteAnalysis.storageKeys (a : SiteAnalysis) : Except String StorageKeys := do
  let mut idx : StorageIndex := {}
  for n in a.program.bodies.keys.mergeSort Name.quickLt do
    idx := (← a.sitesOf n).foldl StorageIndex.add idx
  return ⟨a.program.input, idx.entries, idx.boundaries, idx.copies⟩

structure LayoutTable where
  facts : Transport.Facts
  memo : Hpl.Layout.Memo := {}

private def missing : Import.Layout.Query → String
  | .ty t => s!"impure type of {t}"
  | .trivial c => s!"trivial structure of {c}"
  | .ind c => s!"inductive {c}"
  | .ctor c => s!"constructor {c}"
  | .fields t c => s!"fields of {c} at {t}"
  | .binders c => s!"binders of {c}"
  | .recHolder c => s!"recursive holder of {c}"
  | .params c => s!"parameters of {c}"

private def LayoutTable.insert (cx : Hpl.Layout.Ctx) (table : LayoutTable) (t : Lean.Expr) :
    Except String LayoutTable := do
  let (result, memo) := Hpl.Layout.layoutOf cx table.memo t
  let layout ← match result with
    | .error (.need q) => throw s!"missing {missing q} while laying out {t}"
    | .error (.fail msg) => throw s!"layout of {t} failed: {msg}"
    | .ok entry => do
      let some ty := Nested.valueLayout? cx t entry | throw s!"no value layout for {t}: {entry.why}"
      pure ty
  return { memo, facts := { table.facts with layouts := table.facts.layouts.insert t layout } }

def StorageKeys.layoutTable (keys : StorageKeys) (cx : Hpl.Layout.Ctx) : Except String LayoutTable := do
  let mut table : LayoutTable := { facts := .ofInput keys.input }
  for (t, site) in keys.entries do
    table ← (table.insert cx t).mapError fun e => s!"`{site.decl}` in `{site.owner}`: {site.kind.describe}: {e}"
  return { table with facts := { table.facts with nested? := some ⟨cx, table.memo⟩ } }

end Hpl.Typed

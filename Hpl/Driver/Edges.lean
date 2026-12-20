module

public import Hpl.Driver.RepReport
public import Hpl.Pass.Lower
public import Lean.Data.Json

public section

namespace Hpl.Edges

open Lean Hpl Std

def modeOf : Rep.Cost → String
  | .bounded => "shallow"
  | .walk => "deep"
  | .build => "build"
  | .unknown => "unknown"

def placementText : Option Boundary.Placement → String
  | none => "canonical"
  | some .lean => "lean"
  | some .slot => "slot"
  | some (.c _) => "cabi"

def opText : Conversion.Op → String
  | o => (toString (repr o)).replace "Hpl.Conversion.Op." ""

def obj (fs : List (String × Json)) : String := (Json.mkObj fs).compress

def bump (m : HashMap String Nat) (k : String) : HashMap String Nat := m.insert k (m.getD k 0 + 1)

def countJson (m : HashMap String Nat) : Json :=
  Json.mkObj ((m.toList.mergeSort fun a b => a.1 ≤ b.1).map fun (k, n) => (k, toJson n))

def edgeOf (ev : Rep.Event) : String × String :=
  match ev.sites.head? with
  | some s => (RepReport.siteText s, placementText (Boundary.requires s))
  | none =>
    if ev.plan.op matches .natSmall | .natBox then ("nat", "canonical")
    else if ev.uses.any (·.edge matches .field ..) then ("ctorField", "slot")
    else if ev.origin.any (·.read matches some (.projection _)) then ("projection", "slot")
    else ("internal", "none")

private def abiCall? (env : Rep.Env) (indexOf : Rep.Index) (port : Rep.Port) (boxed : Bool)
    (reason : Name → Option String) :
    Option (Var × Name × String) := do
  let (fn, index) ← match port.edge with
    | .arg f i => some (f, some i)
    | .result f => some (f, none)
    | _ => none
  let x ← port.binder
  let position := index.map (fun i => s!"argument {i}") |>.getD "result"
  let detail := s!"{position} of call x_{x} uses Lean's array layout"
  let why := (reason fn).map (fun text => s!"no copy: {text}") |>.getD detail
  if let some e := env.exts[fn]? then
    if let .hpl _ params ret := e.kind then
      let ty ← match index with
        | some i => params[i]?
        | none => some ret
      guard (port.site.isNone)
      if boxed then
        guard (ty == .obj)
        return (x, fn, s!"{why}; its worker keeps this type in Lean's layout")
      let (ps, r) ← e.keys
      let key ← match index with
        | some i => ps[i]?
        | none => some r
      guard (ty != .obj && indexOf.lookup key matches .lean)
      return (x, fn, s!"{why}; the caller keeps this type in Lean's layout")
    guard (e.kind matches .lean _ | .standard _ | .inline _)
  else guard (env.decls.contains fn)
  guard (boxed && port.site.bind Boundary.requires matches some .lean)
  return (x, fn, why)

def abiConversions (p : Program) (reason : Name → Option String) : Array String := Id.run do
  let env := Rep.Env.of p
  let indexOf := p.repIndex
  let mut lines := #[]
  for d in p.decls do
    let mut calls : HashSet Var := {}
    for ev in Rep.events env d do
      unless ev.cost == .walk do continue
      let src := ev.plan.src.lay
      let dst := ev.plan.dst.lay
      unless src == .obj || dst == .obj do continue
      let ty := if src == .obj then dst else src
      unless ty.holdsArr env.adts do continue
      for (port, boxed) in (ev.origin.toList.map (·, src == .obj)) ++ ev.uses.map (·, dst == .obj) do
        let some (x, fn, why) := abiCall? env indexOf port boxed reason | continue
        if calls.contains x then continue
        calls := calls.insert x
        lines := lines.push s!"abi.convert\t{d.name}\t{fn}\t{ty.show}\t{why}"
  return lines.qsort (· < ·)

def lines (tgt : Gear.Layout.Data) (pol : Layout.Policy) (elide : Bool) (p : Program) : Array String := Id.run do
  let (q, issues) := match Lower.program tgt pol elide p with
    | .ok q => (q, [])
    | .error is => (p, is)
  let e := Rep.Env.of q
  let loops := Rep.loopReach q
  let mut out : Array String := #[]
  let mut bySite : HashMap String Nat := {}
  let mut byMode : HashMap String Nat := {}
  let mut deepInLoop := 0
  let mut convs := 0
  for d in q.decls do
    let g := Rep.edges e d
    let lets := d.body.collect fun
      | .let x tl _ a _ => [(x, tl, a)]
      | _ => catchall% []
    for (x, tl, a) in lets do
      let some ev := Rep.event? e g x tl a | continue
      let (site, place) := edgeOf ev
      let inLoop := loops.contains (d.name, x)
      let mode := modeOf ev.cost
      convs := convs + 1
      bySite := bump bySite site
      byMode := bump byMode mode
      if inLoop && mode == "deep" then deepInLoop := deepInLoop + 1
      let use := (ev.uses.head?.map RepReport.portText).getD "unused"
      out := out.push (obj [("edge", "conv"), ("decl", toString d.name), ("var", s!"x_{x}"), ("site", site), ("placement", place),
        ("key", ev.plan.dst.key.render), ("src", ev.plan.src.lay.show), ("dst", ev.plan.dst.lay.show), ("op", opText ev.plan.op),
        ("mode", mode), ("inLoop", toJson inLoop), ("use", use)])
  let ds := Lower.decisions tgt pol elide p
  for (d, x) in ds.trips do
    out := out.push (obj [("edge", "roundTrip"), ("decl", toString d), ("var", s!"x_{x}")])
  for (d, x) in ds.moved do
    out := out.push (obj [("edge", "moved"), ("decl", toString d), ("var", s!"x_{x}")])
  for (d, x, k, port) in ds.refused do
    out := out.push (obj [("edge", "refused"), ("decl", toString d), ("var", Lower.varText x), ("key", k.render), ("boxedBy", if port then "port" else "engine")])
  let byValue := q.decls.foldl (fun n d => d.foldBinders (fun n _ tl => if Lower.byValue tl.lay then n + 1 else n) n) 0
  for i in issues do
    out := out.push (obj [("edge", "issue"), ("text", i.text)])
  out.push (obj [("edge", "summary"), ("convs", toJson convs), ("bySite", countJson bySite), ("byMode", countJson byMode),
    ("deepInLoop", toJson deepInLoop), ("roundTrips", toJson ds.trips.length), ("moved", toJson ds.moved.length), ("refused", toJson ds.refused.length), ("refusedByEngine", toJson (ds.refused.filter (!·.2.2.2)).length), ("byValue", toJson byValue), ("issues", toJson issues.length)])

end Hpl.Edges

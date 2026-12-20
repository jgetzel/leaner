module

import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
public import Hpl.Pass.UniqueDeep
public import Hpl.Pass.RC
public import Hpl.Pass.Unique.Facts
import Std.Data.HashMap.AdditionalOperations
import Gear.Codec.Derive
import Hpl.Front.AbiLayout
import Hpl.Front.Codec
import Hpl.Front.IRKey
import Hpl.Front.Par
import Hpl.Pass.Unique.Modes
open Gear

public section

namespace Hpl.Pipeline
open Lean Hpl Hpl.Driver

def papsOf (q : Program) : NameSet :=
  q.decls.foldl (fun s d => if d.flatOf?.isSome then s.insert d.name else s) q.closureTargets

structure Linked where
  papT : NameSet := {}
  fixed : NameSet := {}
  exp : NameSet := {}
  jobs : NameSet := {}
  deriving Inhabited

def Linked.of (o : Outside) (abiDefs : NameSet) (q : Program) : Linked :=
  let papT := papsOf q
  let fixed := Prim.checkedDefs.foldl (·.insert ·) papT
  let fixed := q.decls.foldl (fun s d => if abiDefs.contains d.name then s.insert d.name else s) fixed
  let exp := q.decls.foldl (init := ({} : NameSet)) fun s d =>
    let exported := match d.madeAs .hpl with
      | some f => o.hpli.contains f
      | none => o.copies && (Abi.copyOf? d).isSome
    if exported then s.insert d.name else s
  let jobs := q.decls.foldl (init := ({} : NameSet)) fun s d => if (Par.job? d).isSome then s.insert d.name else s
  { papT, fixed, exp, jobs }

def recordsOf (o : Outside) (q : Program) : NameSet :=
  let workers := Abi.workerOrigins q.decls
  q.decls.foldl (fun s d => if (Abi.record? workers o.hpli.contains o.copies d).isSome then s.insert d.name else s) {}

structure FactScope where
  linked : Linked
  index : PassCache.Facts.Index
  outside : Outside
  made : Fresh.MadeMap
  infer : Bool

def Linked.scope (linked : Linked) (index : PassCache.Facts.Index) (outside : Outside) (made : Fresh.MadeMap) (infer : Bool) : FactScope :=
  { linked, index, outside, made, infer }

def FactScope.fixed (s : FactScope) (n : Name) : Bool :=
  s.index.locals.contains n || s.linked.fixed.contains n

def FactScope.rcFixed (s : FactScope) (n : Name) : Bool :=
  s.fixed n || s.linked.jobs.contains n

def FactScope.refinedExport (s : FactScope) (n : Name) : Bool :=
  (Fresh.asOf s.made n .refined).any s.outside.hpli.contains

def FactScope.called (s : FactScope) (n : Name) : Bool :=
  s.outside.lean.contains n || s.refinedExport n

def FactScope.isInst (s : FactScope) (d : Decl) : Bool :=
  !s.index.localOrigins.get.contains d.origin

def FactScope.instances (s : FactScope) (p : Program) : NameSet :=
  p.decls.foldl (fun ns d => if s.isInst d then ns.insert d.name else ns) {}

def FactScope.visible (s : FactScope) (inst : NameSet) (n : Name) : Bool :=
  s.linked.exp.contains n || inst.contains n

def FactScope.inferable (s : FactScope) (inst paps : NameSet) (n : Name) : Bool :=
  s.infer && !s.rcFixed n && !s.visible inst n && !paps.contains n

def FactScope.entryInferable (s : FactScope) (inst paps : NameSet) (n : Name) : Bool :=
  s.infer && (s.fixed n && (s.index.find? n).any (!·.present) || s.visible inst n) && !paps.contains n

def FactScope.factsMemo (s : FactScope) (R : Unique.Rules) (q : Program) (save := true) : StateM (Option Unique.FactsMemo) Unique.FactsResult := do
  let inst := s.instances q
  let paps := papsOf q
  let exported (n : Name) := s.refinedExport n || s.linked.exp.contains n
  let root (n : Name) := !s.infer || s.called n || s.outside.fromC.contains n || s.linked.fixed.contains n ||
    s.linked.jobs.contains n || s.visible inst n || paps.contains n
  let r ← Unique.factsMemo R q (s.inferable inst paps) (s.entryInferable inst paps) exported root save
  return if s.infer then r else { r with offers := #[] }

def FactScope.facts (s : FactScope) (R : Unique.Rules) (q : Program) : Unique.FactsResult :=
  (s.factsMemo R q false).run' none

abbrev Offer := Name × Var × Name × Nat

def siteKey (d : Decl) : Name × List Nat := (d.keyed?).getD (d.name, [])

def FactScope.uniqSites (s : FactScope) (q : Program) (offers : Array Offer) : RC.UniqSites := Id.run do
  let ds := q.declMap
  let mut per : Std.HashMap (Name × Var) (List Nat) := {}
  for (f, x, g, i) in offers do
    let some gd := ds[g]? | continue
    if !s.isInst gd then continue
    let some p := gd.formals[i]? | continue
    if !p.tl.lay.isObj || Unique.wholeRefused p.binder then continue
    let ps := per.getD (f, x) []
    if !ps.contains i then per := per.insert (f, x) (i :: ps)
  let groups : Std.HashMap (Name × List Nat) (List Name) := q.decls.foldl (init := {}) fun m d =>
    m.insert (siteKey d) (d.name :: m.getD (siteKey d) [])
  let mut out : Std.HashMap (Name × List Nat × Var) (List Nat) := {}
  for ((f, x), _) in per.toList do
    let some fd := ds[f]? | continue
    let (b, us) := siteKey fd
    if out.contains (b, us, x) then continue
    let common := (groups.getD (b, us) [f]).foldl (fun acc m => acc.filter (per.getD (m, x) []).contains) (per.getD (f, x) [])
    unless common.isEmpty do out := out.insert (b, us, x) (common.toArray.qsort (· < ·)).toList
  return out

def offeredArgs (q : Program) (offers : Array Offer) : Std.HashMap Name (List (Var × Bool)) :=
  let by_ : Std.HashMap Name (List (Var × Nat)) := offers.foldl (init := {}) fun m (f, x, _, i) => m.insert f ((x, i) :: m.getD f [])
  q.declMap.map fun _ d =>
    let more := match by_[d.name]? with
    | none => []
    | some sites =>
      let args : Std.HashMap Var (List Var) := Std.HashMap.ofList (d.body.collect fun
        | .let x _ _ (.call _ ys) _ => [(x, ys.map (·.var))]
        | _ => [])
      sites.filterMap fun (x, i) => (args[x]?).bind (·[i]?)
    let comps := d.acomps
    (d.uniq ++ more ++ d.resets ++ d.assumed).map fun x => (x, (comps.lookup x).any (·.any id))

def FactScope.inferredModes (s : FactScope) (off : Knob → Bool) (R : Unique.Rules) (p : Program) :
    Std.HashMap Name (List (Var × Bool)) :=
  let transfers := if off .borrow || off .projBorrow then {} else Unique.transfersOf p s.rcFixed
  let inst := s.instances p
  let q := RC.counts (modes := !off .unique) (reuse := !off .reuse) (borrow := !off .borrow) (fixed := s.rcFixed) (paramReset := !off .paramReset)
    (projOwn := off .projBorrow) (jpb := !off .jpBorrow) (outside := s.visible inst) (transfers := transfers) (inst := inst.contains) p
  let r := s.facts R q
  offeredArgs r.prog r.offers

structure Entered where
  outward : NameSet := {}
  deriving Inhabited

def abiDefsOf (pre : Pre) : NameSet :=
  let bignum := if pre.bignum == "lean" then Prim.bignum.map (·.2.2.2) else []
  (Rt.abiRoots ++ bignum).foldl (·.insert ·) {}

def opnOf (lk : Linked) (o : Outside) (en : Entered) (abiDefs : NameSet) (g : Name) : Bool :=
  lk.papT.contains g || Prim.checkedDefs.contains g || abiDefs.contains g || o.lean.contains g || lk.exp.contains g || en.outward.contains g

end Hpl.Pipeline

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline

structure BextsP where
  bexts : List ExtFn
  outside : Outside
  abiDefs : NameSet

def bexts : Pass Unit Linked phU phU where
  name := "bexts"
  Params := BextsP
  params c _ := { bexts := c.pre.bexts, outside := c.outside, abiDefs := abiDefsOf c.pre }
  run prm _ unboxed :=
    let linked := Linked.of prm.outside prm.abiDefs unboxed
    return (.out (unboxed.addExtDefaults prm.bexts), linked)

end Hpl.Pipeline.Passes

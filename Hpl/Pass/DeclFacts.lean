module

import Hpl.Front.IRUtil
import Hpl.Front.Par
import Hpl.Pass.VersionBase
import Hpl.Pass.Report
import Hpl.Pass.SlotPlan
import Hpl.Front.Import.RtEntry
import Gear.Graph
import Hpl.Front.PrimSym
public import Hpl.Front.IR.Decl
open Gear

public section

open Lean

namespace Hpl.DeclFacts

def simpleLoop (self : Option Name) (c : Code) : Bool := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let _ t _ e k => (match e with
      | .call f _ => self == some f && (c matches .let _ _ _ _ (.ret _))
      | .ap .. | .pap .. | .ctor .. | .vmk .. => false
      | .conv c _ =>
        match c.kind t.key with
        | .box | .rebox => false
        | .unbox | .natSmall | .natBox | .retag | .reshape => true
      | .lit _ | .var _ | .prim .. | .proj .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => true) && k ()
  | .inc _ _ k | .dec _ k => k ()
  | .jp _ _ _ b k => b () && k ()
  | .cases _ alts dflt => alts.length + (if dflt.isSome then 1 else 0) ≤ 2 && alts.all (·.2 ()) && dflt.all (· ())
  | .jmp .. | .ret _ | .unreachable => true) () c

def loopJps (c : Code) : List JoinId := c.collect fun
  | .jp j _ _ b _ => if b.jumpsTo j && simpleLoop none b then [j] else []
  | _ => []

def unrollable (d : Decl) : Bool :=
  !(Version.selfTail d.name d.body).isEmpty && simpleLoop (some d.name) d.body

def assignedParams (d : Decl) : List Var :=
  let ps := d.formals.map (·.x)
  let lbf := (d.params.find? (·.2.facts.lbFrame)).map (·.1)
  lbf.toList ++ (Version.selfTail d.name d.body).flatMap fun xs => (ps.zip xs).filterMap fun (p, a) => if a.var != p then some p else none

def body (d : Decl) : Decl.BodyFacts :=
  { loop := unrollable d, loopJps := loopJps d.body, assigned := assignedParams d }

def staticEmptyArr (exts : List ExtFn) (d : Decl) : Bool :=
  let isEmpty (f : Name) := exts.any fun e => e.name == f && Prim.opBySym? (Report.cEntry e) == some (.arr .arr .mkEmpty)
  let go (c : Code) : Bool := Code.walk (ρ := List Var × List Var) (fun (arrs, lits) c fc => match c, fc with
    | .let x _ _ (.lit (.nat _)) _, .let _ _ _ _ k | .let x _ _ (.lit .erased) _, .let _ _ _ _ k | .let x _ _ (.ctor _ 0 0 0 []) _, .let _ _ _ _ k => k (arrs, x :: lits)
    | .let x _ _ (.prim f as) _, .let _ _ _ _ k => !as.isEmpty && as.all (lits.contains ·.var) && isEmpty f && k (x :: arrs, lits)
    | .ret y, _ => arrs.contains y.var
    | _, _ => catchall% false) ([], []) c
  d.once && d.formals.isEmpty && d.ret.lay == .obj && go d.body

def joinBody (j0 j1 : Name) (c : Code) : Except String Code := do
  let n0 := (c.calls.map (·.1)).filter (· == j0) |>.length
  let n1 := (c.calls.map (·.1)).filter (· == j1) |>.length
  unless n0 == 1 && n1 == 1 do throw s!"it calls job 0 {n0} and job 1 {n1} times (once each expected)"
  go c
where
  window (r0 : Var) (c : Code) (ds : List Var) : Except String Code := Code.walk (ρ := List Var) (fun ds c fc => match c, fc with
    | .let _ _ _ _ k0, .let y t cst e k => do
      if (Expr.vars e).contains r0 then throw "job 0's result is used before job 1 runs"
      if let .call g _ := e then
        if g == j1 then return .let y t cst e (ds.foldr (fun x c => .dec x c) k0)
      return .let y t cst e (← k ds)
    | _, .dec x k => k (ds ++ [x])
    | _, .inc x n k => if x == r0 then throw "job 0's result is used before job 1 runs" else return .inc x n (← k ds)
    | _, .let .. | _, .jp .. | _, .jmp .. | _, .cases .. | _, .ret _ | _, .unreachable => throw "job 1's call does not follow job 0's in one block") ds c
  go (c : Code) : Except String Code := Code.walk (ρ := Unit) (fun _ c fc => match c, fc with
    | .let _ _ _ _ k0, .let y t cst e k => do
      if let .call g _ := e then
        if g == j0 then return .let y t cst e (← window y k0 [])
      return .let y t cst e (← k ())
    | _, .inc x n k => return .inc x n (← k ())
    | _, .dec x k => return .dec x (← k ())
    | _, .jp j ps jc b k => return .jp j ps jc (← b ()) (← k ())
    | _, .cases x alts d => return .cases x (← alts.mapM fun pa => return (pa.1, ← pa.2 ())) (← d.mapM (· ()))
    | _, .let .. | _, .jmp .. | _, .ret _ | _, .unreachable => return c) () c

def join? (p : Program) (d : Decl) : Option Decl.JoinDriver := do
  guard (Par.joinOf? p d)
  let ((r0, j0, _), (_, j1, _)) ← Par.jobCalls p d.body
  return match joinBody j0 j1 d.body with
    | .ok b => .drv j0 r0 j1 b (body { d with body := b })
    | .error e => .refused e

def par? (d : Decl) : Option Decl.ParDriver := do
  let k ← Par.kind? d
  guard (k != .join)
  let n := d.formals.length
  let some (xa, ta) := d.params[k.target n]? | return .refused "it has too few parameters"
  let (xl, tl) := d.params[n - 2]!
  let (xh, th) := d.params[n - 1]!
  if ta.lay.isObj && d.ret.lay.isObj && [Ty.obj, .usize].contains tl.lay && [Ty.obj, .usize].contains th.lay then return .drv xa xl xh
  return .refused "the array, the result, `lo` or `hi` is not in Lean's layout (internal)"

def ioParam (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (exported : Decl → Bool) (d : Decl) : Option Var :=
  if d.computedOnce || !(d.hasAssumptions || d.internal && !exported d) then none else
  (d.params.find? fun (_, t) => t.lay == d.ret.lay && t.lay matches .struct .. && (t.lay.layoutOn? lay adts).any (·.1 > 16)).map (·.1)

def parCallees (fs : List (Name × Decl.Facts)) (joins : Bool) : List Name :=
  let drivers := fs.foldl (init := ({} : NameSet)) fun s (n, f) =>
    if f.par.isSome || joins && f.join.isSome then s.insert n else s
  (fs.flatMap (·.2.parCalls)).filter drivers.contains

def slot? (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (io : Name → Option (Decl × Var)) (par : List Name) (d : Decl) (f : Decl.Facts) : Option Decl.SlotPlan :=
  if !d.params.all (plainStruct ·.2.lay) || f.body.loop then none else
  f.io.bind fun x => Slot.plan lay adts d x (Place.lays (Code.binders d.body)) fun g => do
    guard !(par.contains g)
    let (dg, xg) ← io g
    let tg ← (Place.lays dg.params).lookup xg
    guard (plainStruct tg)
    some ((dg.params.map (·.1)).idxOf xg, tg)

def of (lay : Gear.Layout.Data) (adts : Std.HashMap Ty.Key AdtInfo) (p : Program) (exported : Decl → Bool) (region : List Name) (d : Decl) : Decl.Facts :=
  let inRegion := region.contains d.name
  { body := body d, emptyArr := staticEmptyArr p.exts d, inRegion,
    parCalls := if inRegion then [] else Par.calls p d,
    par := par? d, join := join? p d, io := ioParam lay adts exported d }

def objEntries (p : Program) : Std.HashSet Name :=
  if !p.declMap.contains Rt.Group.obj.key then {} else
  Graph.reach p.callGraph Rt.objRoots

def program (lay : Gear.Layout.Data) (p : Program) (exported : Decl → Bool := fun _ => false) (parallel : Bool := true) : Program :=
  let r := Par.inRegion p
  let adts := p.adtMap
  let fs := p.decls.map fun d => (d, of lay adts p exported r d)
  let slots := (NameIndex.build (fun x : Decl × Decl.Facts => x.1.name) fs).unique
  let io (g : Name) : Option (Decl × Var) := do
    let (dg, facts) ← slots[g]?
    return (dg, ← facts.io)
  let par := if parallel then parCallees (fs.map fun (d, f) => (d.name, f)) true else []
  let objs := objEntries p
  (p.withDecls (fs.map fun (d, f) => { d with facts := some { f with slot := slot? lay adts io (if f.inRegion then [] else par) d f, objEntry := objs.contains d.name } }))

end Hpl.DeclFacts

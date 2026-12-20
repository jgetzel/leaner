module

import Std.Data.HashMap.AdditionalOperations

public import Hpl.Driver.Miss
import Hpl.Front.PrimSym
import Gear.Dedup
import Lean.Data.PersistentHashMap
open Gear

public section

namespace Hpl.MissShape
open Std (HashMap HashSet)

private structure Index where
  borrowed : HashMap Lean.Name (Array Bool)
  owned : HashMap Lean.Name (Array Bool)

private def ownedParams (ps : List ExtParam) : Array Bool :=
  (ps.map fun q => !q.erased && !q.borrow).toArray

private def index (p : Program) : Index where
  borrowed := p.declMap.map fun _ d =>
    (d.formals.map (·.borrowed)).toArray
  owned := p.exts.foldl (fun m e => m.insertIfNew e.name (ownedParams e.params)) {}

private def ownedAt (idx : Index) : Expr → Nat → Bool
  | .call f _ =>
    let bs := idx.borrowed.getD f #[]
    fun i => !(bs[i]?.getD true)
  | .prim f _ =>
    let os := idx.owned.getD f #[]
    fun i => os[i]?.getD false
  | .ctor .. | .mk .. | .vmk .. | .pap .. | .ap .. => fun _ => true
  | .lit .. | .var .. | .proj .. | .conv .. | .arith .. | .natCmp .. | .field .. | .vfield .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => fun _ => false
  | .op o _ =>
    let os := (o.sig?.map fun s => ownedParams s.params).getD #[]
    fun i => os[i]?.getD false

private structure Get where
  order : Nat
  fn : Lean.Name
  args : HashSet Var
  reads : HashSet Var

private structure Info where
  gets : List Get := []
  latest : Option (Var × Bool) := none
  origins : HashMap Var Bool := {}

private structure Scope where
  vars : Lean.PersistentHashMap Var Info := {}
  next : Nat := 0

private def Scope.info (s : Scope) (x : Var) : Info := (s.vars.find? x).getD {}

private def Scope.bind (s : Scope) (idx : Index) (x : Var) (e : Expr) (ys : List Var) : Scope := Id.run do
  let owned := ownedAt idx e
  let mut info := s.info x
  for y in ys, i in [0:ys.length] do
    let some (origin, consumed) := (s.info y).latest | continue
    if info.origins.contains origin then continue
    let consumed := consumed || owned i
    info := { info with latest := some (origin, consumed), origins := info.origins.insert origin consumed }
  let mut next := s.next
  if let .call f (_ :: _ :: _) := e then
    let bs := idx.borrowed.getD f #[]
    let reads := ys.zipIdx.foldl (init := ({} : HashSet Var)) fun r (y, i) =>
      if bs[i]?.getD false then r.insert y else r
    if !reads.isEmpty then
      let gt := { order := next, fn := f, args := HashSet.ofList ys, reads : Get }
      info := { info with gets := gt :: info.gets }
      next := next + 1
    info := { info with latest := some (x, false), origins := info.origins.insertIfNew x false }
  if info.latest.isNone then return s
  return { vars := s.vars.insert x info, next }

private abbrev Hit := Lean.Name × Lean.Name

private def Scope.candidates (s : Scope) (g : Lean.Name) (ys : List Var) : List (Nat × Hit × List Var) := Id.run do
  let mut hits := #[]
  let mut seen : HashSet Nat := {}
  for y in ys do
    for (origin, consumed) in (s.info y).origins do
      unless consumed do continue
      for gt in (s.info origin).gets do
        if seen.contains gt.order || gt.args.contains y then continue
        seen := seen.insert gt.order
        let common := ys.filter gt.reads.contains
        if common.length ≥ 2 then hits := hits.push (gt.order, (gt.fn, g), common)
  return hits.toList.mergeSort (·.1 ≤ ·.1)

private def walk (idx : Index) (c : Code) : List Hit :=
  (Code.walk (ρ := Scope × List Hit) (γ := HashSet Var × List Hit) (fun (s, out) _ fc => match fc with
  | .let x _ _ e k =>
    let ys := e.vars
    let hits := match e with
      | .call g _ | .prim g _ => s.candidates g ys
      | .op (.clo o@(.call _)) _ => s.candidates o.ext.name ys
      | .lit .. | .var .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => catchall% []
    let (used, out) := k (s.bind idx x e ys, out)
    let out := hits.foldl (init := out) fun out (_, hit, common) =>
      if common.any (!used.contains ·) then hit :: out else out
    (used.insertMany ys, out)
  | .jp _ _ _ b k =>
    let (uk, out) := k (s, out)
    let (ub, out) := b (s, out)
    (ub.union uk, out)
  | .cases x alts d =>
    (d.toList ++ alts.map Prod.snd).foldr (fun f (used, out) =>
      let (u, out) := f (s, out)
      (u.union used, out)) ({x.var}, out)
  | .inc x _ k | .dec x k =>
    let (used, out) := k (s, out)
    (used.insert x, out)
  | .jmp _ xs => (HashSet.ofList (xs.map (·.var)), out)
  | .ret x => ({x.var}, out)
  | .unreachable => ({}, out)) ({}, []) c).2

def program (p : Program) : Array Miss.Miss := Id.run do
  let idx := index p
  let mut ms := #[]
  for d in p.decls do
    if d.made.head?.any (fun (_, m) => m != .hpl && m.isHpl) then continue
    let hits := dedup (walk idx d.body)
    for (g, h) in hits do
      let detail := s!"the value `{g}` read for a container and key is changed and stored by `{h}` under the same key: its storage is copied on every update; use the library's update-in-place function for this container (`modify`, `alter`)"
      ms := ms.push { pass := .shape, fn := d.name, subject := s!"{g},{h}", reason := .inplaceFindThenInsert, detail }
  return ms

end Hpl.MissShape

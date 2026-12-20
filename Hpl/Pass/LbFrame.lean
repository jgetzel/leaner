module

public import Hpl.Front.IR.Decl
import Hpl.Front.IRUtil
import Hpl.Front.CodeKit
import Gear.Graph
import Lean.Data.PersistentHashSet

public section

namespace Hpl.LbFrame

open Std (HashSet HashMap)
open Gear

private def isLb (t : Place.TL) : Bool := t.lay matches .struct .lb ..

private structure Flow where
  edges : Graph Var := {}
  blocked : HashSet Var := {}
  calls : HashSet Var := {}
  localHeads : HashSet Var := {}
  uses : HashSet Var := {}
  joins : HashMap JoinId (List Var) := {}

private def Flow.connect (f : Flow) (x y : Var) : Flow :=
  let edge (g : Graph Var) (a b : Var) := g.insert a (b :: g.getD a [])
  { f with edges := edge (edge f.edges x y) y x }

private def flow (lbs : HashSet Var) (d : Decl) : Flow :=
  let params := d.params.map (·.1)
  let block (f : Flow) (x : Var) := if lbs.contains x then { f with blocked := f.blocked.insert x } else f
  let bind (f : Flow) (x : Var) (a : Operand) :=
    if !lbs.contains x && !lbs.contains a.var then f
    else if lbs.contains x && lbs.contains a.var && a.cast.isNone then f.connect x a.var
    else block (block f x) a.var
  let jump (f : Flow) (ps : List Var) (xs : List Operand) :=
    if ps.length != xs.length then { f with blocked := lbs }
    else (ps.zip xs).foldl (fun f (x, a) => bind f x a) f
  d.body.fold (fun f node => match node with
    | .let x _ false (.op (.lb .new) []) _ => { f with localHeads := f.localHeads.insert x }
    | .let x _ false (.op (.lb .link) [b, c, i]) _ =>
      let f := block (block (bind f x b) c.var) i.var
      { f with uses := f.uses.insert b.var }
    | .let x _ false (.op (.lb .fin) [b, v]) _ =>
      let f := block (block f x) v.var
      if b.cast.isSome then block f b.var else { f with uses := f.uses.insert b.var }
    | .let x _ _ (.call g xs) _ =>
      let f := if d.name == g then jump f params xs else f
      { block f x with calls := xs.foldl (fun s a => if lbs.contains a.var then s.insert a.var else s) f.calls }
    | .let x _ _ _ _ => catchall% node.useStep block (block f x)
    | .jp j ps _ _ _ => { f with joins := f.joins.insert j (ps.map (·.1)) }
    | .jmp j xs => jump f (f.joins.getD j []) xs
    | .ret _ | .cases .. | .inc .. | .dec .. | .unreachable => node.useStep block f) {}

private def reentered (body : Code) (groups : HashMap Var Nat) : HashSet Nat :=
  let scope : Code.Scope (Lean.PersistentHashSet Nat) := {
    jpBody := fun active _ ps _ => ps.foldl (fun s p => match groups[p.1]? with
      | some g => s.insert g
      | none => s) active }
  body.foldScoped .altsFirst scope (fun active blocked node => match node with
    | .let x _ _ (.op (.lb .new) []) _ => match groups[x]? with
      | some g => if active.contains g then blocked.insert g else blocked
      | none => blocked
    | _ => catchall% blocked) {} {}

private def frames (d : Decl) : HashSet Var := Id.run do
  let lbs := d.foldBinders (fun (s : HashSet Var) x t => if isLb t then s.insert x else s) {}
  let f := flow lbs d
  let params := HashSet.ofList (d.params.filterMap fun (x, t) => if isLb t then some x else none)
  let nodes := lbs.toList
  let groups := Graph.assign (Graph.closed f.edges nodes) nodes #[]
  let mut out := ({} : HashSet Var)
  let mut locals := ({} : HashMap Var Nat)
  for (group, i) in groups.zipIdx do
    unless group.any f.uses.contains && !group.any f.blocked.contains do continue
    let localHead := group.any f.localHeads.contains
    if group.any params.contains then
      unless params.size == 1 && !localHead do continue
    else
      if !localHead || group.any f.calls.contains then continue
      locals := group.foldl (fun m x => m.insert x i) locals
    out := out.insertMany group
  if locals.isEmpty then return out
  let blocked := reentered d.body locals
  return out.filter fun x => (locals[x]?).all (!blocked.contains ·)

def mark (d : Decl) : Decl :=
  if d.body.any fun
    | .let _ _ _ (.op (.lb .link) _) _ | .let _ _ _ (.op (.lb .fin) _) _ => true
    | _ => catchall% false
  then
    let framed := frames d
    d.mapFacts fun x f => { f with lbFrame := framed.contains x }
  else d

end Hpl.LbFrame

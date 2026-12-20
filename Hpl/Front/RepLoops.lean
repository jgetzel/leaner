module

public import Gear.Graph
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.Rep

open Std (HashMap HashSet)

abbrev Block := Lean.Name × Option JoinId

structure Blocks where
  edges : Graph Block := {}
  lets : HashMap Block (List Var) := {}

def Blocks.enter (s : Blocks) (b : Block) : Blocks :=
  { s with edges := s.edges.insertIfNew b [] }

def Blocks.edge (s : Blocks) (b y : Block) : Blocks :=
  { s with edges := s.edges.insert b (y :: s.edges.getD b []) }

def Blocks.add (s : Blocks) (d : Decl) : Blocks :=
  let root : Block := (d.name, none)
  Code.walk (ρ := Block) (γ := Blocks → Blocks) (fun b _ fc s => match fc with
    | .let x _ _ e k =>
      let s := { s with lets := s.lets.insert b (x :: s.lets.getD b []) }
      match e with
      | .call g _ => k b (s.edge b (g, none))
      | _ => catchall% k b s
    | .jp j _ _ body k =>
      let y : Block := (d.name, some j)
      k b (body y (s.enter y))
    | .jmp j _ => s.edge b (d.name, some j)
    | .cases _ alts df =>
      let s := alts.foldl (fun s alt => alt.2 b s) s
      match df with
      | some k => k b s
      | none => s
    | .inc _ _ k | .dec _ k => k b s
    | .ret _ | .unreachable => s) root d.body (s.enter root)

def Block.lt (a b : Block) : Bool :=
  if a.1 == b.1 then compare a.2 b.2 == .lt else Lean.Name.quickLt a.1 b.1

def loopReach (p : Program) : HashMap (Lean.Name × Var) (List Block) := Id.run do
  let bs := p.decls.foldl Blocks.add {}
  let roots : List Block := p.decls.map (·.name, none)
  let live := Graph.reach bs.edges roots
  let mut froms : Array (HashSet Block) := #[]
  let mut result : HashMap (Lean.Name × Var) (List Block) := {}
  for (comp, preds) in Graph.condense bs.edges roots do
    let mut f : HashSet Block := {}
    if comp.any live.contains then
      f := preds.foldl (fun s j => s.union (froms[j]?.getD {})) {}
      if Graph.cyclic bs.edges comp then f := f.insertMany comp
      unless f.isEmpty do
        let loops := (f.toArray.qsort Block.lt).toList
        for b in comp do
          for x in bs.lets.getD b [] do
            result := result.insert (b.1, x) loops
    froms := froms.push f
  return result

structure LoopSets where
  setOf : HashMap (Lean.Name × Var) Nat := {}
  sets : Array (List Block × List Nat) := #[]

def loopSets (p : Program) : LoopSets := Id.run do
  let bs := p.decls.foldl Blocks.add {}
  let roots : List Block := p.decls.map (·.name, none)
  let live := Graph.reach bs.edges roots
  let mut ids : Array (Option Nat) := #[]
  let mut r : LoopSets := {}
  for (comp, preds) in Graph.condense bs.edges roots do
    let parents : HashSet Nat := preds.foldl (fun s j => match ids[j]? with | some (some i) => s.insert i | _ => s) {}
    let cyclic := Graph.cyclic bs.edges comp
    let id := if !comp.any live.contains then none
      else if cyclic || parents.size > 1 then some r.sets.size else parents.toList.head?
    if let some id := id then
      if id == r.sets.size then
        r := { r with sets := r.sets.push (if cyclic then (comp.toArray.qsort Block.lt).toList else [], (parents.toArray.qsort (· < ·)).toList) }
      for b in comp do
        for x in bs.lets.getD b [] do
          r := { r with setOf := r.setOf.insert (b.1, x) id }
    ids := ids.push id
  return r

def LoopSets.parents (s : LoopSets) : Graph Nat := s.sets.zipIdx.foldl (fun g ((_, ps), i) => g.insert i ps) {}

def LoopSets.members (s : LoopSets) (i : Nat) : List Block :=
  (((Graph.reach s.parents [i]).toList.flatMap fun j => (s.sets[j]?.map (·.1)).getD []).toArray.qsort Block.lt).toList

end Hpl.Rep

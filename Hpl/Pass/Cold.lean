module

public import Gear.Graph
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.Cold

open Std (HashMap HashSet)

def roots (p : Program) : HashSet Lean.Name :=
  p.decls.foldl (fun s d => d.body.paps.foldl (fun s e => s.insert e.1) (if !d.internal || d.entry || d.once || d.cinline then s.insert d.name else s)) {}

def ofGraph (p : Program) (cs : Graph Lean.Name) : HashSet Lean.Name :=
  let rs := roots p
  let seeds : HashSet Lean.Name := p.decls.foldl (fun s d => if d.cold || d.ccold then s.insert d.name else s) {}
  let called : HashSet Lean.Name := cs.fold (fun s _ gs => gs.foldl (·.insert ·) s) {}
  let hot := Graph.reach cs rs.toList seeds.contains
  p.decls.foldl (fun s d => if seeds.contains d.name || called.contains d.name && !hot.contains d.name then s.insert d.name else s) {}

def of (p : Program) : HashSet Lean.Name := ofGraph p p.callGraph

def mark (p : Program) : Program :=
  let cold := of p
  p.mapDecls fun d => { d with ccold := d.ccold || cold.contains d.name }

end Hpl.Cold

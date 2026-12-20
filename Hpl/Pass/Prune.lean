module

public import Hpl.Front.IR.Decl

public section

namespace Hpl.Check
open Std

def bound (d : Decl) : HashSet Var := d.foldBinders (fun s x _ => s.insert x) {}

private def emptyTables (d : Decl) : Bool :=
  d.writes.isEmpty && d.releases.isEmpty && d.resets.isEmpty && d.shapes.isEmpty

def prune (d : Decl) : Decl :=
  if emptyTables d then d else
  let b := bound d
  let k (xs : List Var) := xs.filter b.contains
  let kp {α} (xs : List (Var × α)) := xs.filter (b.contains ·.1)
  { d with
    writes := (d.writes.current d.body).keep fun _ w => b.contains w.target
    releases := d.releases.keep b.contains
    resets := k d.resets
    shapes := kp d.shapes }

def pruneProgram (p : Program) : Program :=
  if p.decls.all emptyTables then p else p.mapDecls prune

end Hpl.Check

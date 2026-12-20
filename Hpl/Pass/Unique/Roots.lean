module

public import Gear.Graph
import Std.Data.HashMap.AdditionalOperations
import Hpl.Front.Fresh
import Hpl.Front.Par
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.Unique

open Std

def callGraph (p : Program) (stop : Lean.Name → Bool) : Graph Lean.Name :=
  p.declMap.map fun _ d => d.body.callees.filter (!stop ·)

def nbRoots (p : Program) (root : Decl → Bool := (·.nonblocking)) (skip : HashMap Lean.Name Lean.Name := {}) (stop : Lean.Name → Bool := fun _ => false) : HashMap Lean.Name Lean.Name :=
  (Graph.visit (callGraph p stop) (p.decls.filterMap fun d => if root d then some (d.name, d.name) else none) skip.contains).1

def codeOf (bb : HashMap (Lean.Name × Made) Lean.Name) (r : Lean.Name) : Lean.Name :=
  (bb[(r, Made.hpl)]?).getD r

def nbReach (p : Program) : HashSet Lean.Name :=
  let bb := Fresh.byBase p.decls
  Graph.reach (callGraph p fun _ => false) (p.decls.filterMap fun d => if d.nonblocking then some (codeOf bb d.name) else none)

def coldOf (cold : List Lean.Name) (g : Lean.Name) : Bool :=
  cold.any fun c => c == g || (c.isPrefixOf g && (g.components.drop c.components.length).all (·.toString.startsWith "_"))

def checkedFns (p : Program) (callees : Code → List Lean.Name := Code.callees) : HashSet Lean.Name :=
  let (nb, na, par) := p.decls.foldr (init := ([], [], [])) fun d (nb, na, par) =>
    (if d.nonblocking then d.name :: nb else nb, if d.noAlloc then d.name :: na else na,
      if (Par.kind? d).isSome then d.name :: par else par)
  if nb.isEmpty && na.isEmpty && par.isEmpty then {} else
    let graph := p.declMap.map fun _ d => callees d.body
    let nonblocking := Graph.reach graph nb
    let parallel := Graph.reach graph par (!p.declMap.contains ·)
    let alloc := if na.isEmpty then {} else
      let cold := coldOf (p.decls.filterMap fun d => if d.cold then some d.name else none)
      let graph := graph.map fun _ gs => gs.filter (!cold ·)
      Graph.reach graph na nonblocking.contains
    parallel.fold (·.insert ·) (alloc.fold (·.insert ·) nonblocking)

end Hpl.Unique

module

import Hpl.Front.Fresh
import Gear.Dedup
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.Par

open Lean

inductive Kind where
  | map | rows
  | join
  deriving BEq, Repr, Inhabited

def spec? (f : Name) : Option Kind := do
  let .str _ tag := Prim.base f | none
  guard (Prim.isSpecTag tag)
  match Prim.specOf? f with
  | some `LeanerPar.mapRange | some `LeanerPar.mapRangeA => some .map
  | some `LeanerPar.rowsRange => some .rows
  | some `LeanerPar.join => some .join
  | _ => none

def kind? (d : Decl) : Option Kind :=
  if d.made.any (·.2 matches .closed _) then none else spec? d.origin

def callee? (p : Program) (f : Name) : Option Kind :=
  match p.decl? f with
  | some d => kind? d
  | none => spec? f

def calls (p : Program) (d : Decl) : List Name :=
  dedup (d.body.callees.filter (callee? p · |>.isSome))

def jobTags : List Made := [.job 0, .job 1]

def job? (d : Decl) : Option Nat :=
  if d.madeWith (.job 0) then some 0 else if d.madeWith (.job 1) then some 1 else none

def jobCalls (p : Program) (c : Code) : Option ((Var × Name × List Operand) × (Var × Name × List Operand)) :=
  let cs : List (Nat × Var × Name × List Operand) := c.collect fun
    | .let x _ _ (.call g xs) _ => (((p.decl? g).bind job?).map fun i => (i, x, g, xs)).toList
    | _ => []
  match cs.find? (·.1 == 0), cs.find? (·.1 == 1) with
  | some (_, j0), some (_, j1) => some (j0, j1)
  | _, _ => none

def joinOf? (p : Program) (d : Decl) : Bool :=
  kind? d == some .join && (job? d).isNone && (jobCalls p d.body).isSome

def Kind.target (k : Kind) (nparams : Nat) : Nat :=
  match k with | .map => nparams - 3 | .rows => nparams - 4 | .join => nparams

def region (p : Program) (f : Name) : List Name :=
  go [f] []
where
  go : List Name → List Name → List Name
    | [], seen => seen.reverse
    | g :: todo, seen =>
      if seen.contains g then go todo seen else
      match _h : p.declMap[g]? with
      | some d => go (todo ++ (d.body.calls.map (·.1))) (g :: seen)
      | none => go todo (g :: seen)
  termination_by todo seen => (unseen p.declMap.keys seen, todo.length)

def inRegion (p : Program) : List Name :=
  (p.decls.filter (kind? · |>.isSome)).foldl (fun acc d => acc ++ (region p d.name).filter (!acc.contains ·)) []

def sites (p : Program) : List (Name × Name) :=
  let r := inRegion p
  p.decls.foldl (fun acc d => if r.contains d.name then acc else
    acc ++ (calls p d).map (d.name, ·)) []

end Hpl.Par

namespace Hpl

def Decl.keepsBody (d : Decl) : Bool :=
  d.noAlloc || d.nonblocking || d.computedOnce || d.cinline || (Par.kind? d).isSome

def Decl.moded (d : Decl) : Bool :=
  d.hasModes || !d.rmode.isDefault

def Decl.keepsCode (modes : Bool) (d : Decl) : Bool :=
  modes && d.moded || d.keepsBody

end Hpl

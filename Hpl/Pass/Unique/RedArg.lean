module

public import Hpl.Pass.PassM
public import Hpl.Front.Fresh

public section

namespace Hpl.Unique

open Std

def redArgOf (mo : Fresh.MadeMap) (bb : Std.HashMap (Lean.Name × Made) Lean.Name) (f : Lean.Name) : Lean.Name :=
  match Fresh.asOf mo f .refined with
  | some q => (bb[(Prim.redArg q, Made.refined)]?).getD (Made.refined.name (Prim.redArg q))
  | none => Prim.redArg f

def deriveRedArg (p : Program) : Program × List Lean.Name := Id.run do
  let mut derived := []
  let mut ds := p.decls
  for g in p.decls do
    let some f := Prim.redArgOf? g.name | continue
    let some fd := p.decl? f | continue
    let rec callOf : Code → Option (List Var)
      | .let r _ _ (.call h xs) (.ret r') => if h == g.name && r == r'.var then some (xs.map (·.var)) else none
      | .let _ _ _ (.lit _) k => callOf k
      | .let _ _ _ (.var ..) _ | .let _ _ _ (.call ..) _ | .let _ _ _ (.prim ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.conv ..) _ | .let _ _ _ (.pap ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.op ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ | .jp .. | .jmp .. | .cases .. | .ret .. | .unreachable | .inc .. | .dec .. => none
    let some xs := callOf fd.body | continue
    unless xs.length == g.formals.length do continue
    let formals := (xs.zip g.formals).map fun (a, p) => { p with mode := fd.mode? a }
    derived := g.name :: derived
    ds := ds.map fun d => if d.name == g.name then { d with formals, rmode := fd.rmode, noAlloc := fd.noAlloc, nonblocking := fd.nonblocking } else d
  return (p.withDecls ds, derived)

end Hpl.Unique

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def redarg : Pass Unit Unit {} {} where
  name := "redarg"
  run _ _ p := return (.out (Unique.deriveRedArg p).1, ())

end Hpl.Pipeline.Passes

module

import Hpl.Front.IRUtil
import Gear.Graph
public import Hpl.Front.IR.Decl
import Hpl.Pass.Unique.Walk
open Gear

public section

namespace Hpl.Assume
open Hpl

private def isMarker (f : Lean.Name) : Bool := Prim.base f == `Leaner.assume_no_alloc

private def rewrite (keys : Std.HashMap Var Ty.Lean) (srcs : Std.HashMap Var Src) (defs : Std.HashMap Var (Expr × Var)) (cnt : Std.HashMap Var Nat) (c : Code) :
    StateM (Std.HashMap Var Src) Code :=
  let g : Graph Var := defs.fold (fun g v (ex, _) => g.insert v (Expr.vars ex)) {}
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ y t ct e _ k => do
    let mk : Option (Lean.Name × List Operand) := match e with | .call f xs | .prim f xs => some (f, xs) | _ => catchall% none
    if let some (f, xs) := mk then
      if isMarker f then if let some a := xs.getLast? then
        let pos := (srcs[y]?.map fun s => (s.line, s.col)).getD (0, 0)
        let fn := (srcs[y]?.map (·.fn)).getD .anonymous
        for v in (Graph.visit g [(a.var, ())] (stop := fun v => v != a.var && cnt.getD v 0 != 1)).2 do
          let some (ex, _) := (defs.get? v) | continue
          unless (match ex with | .conv c _ => c.kind (keys.getD v .anyTy) == Conv.Kind.box | _ => catchall% false) do
            modify fun m => m.insert v { (m.getD v (srcs[v]?.getD { fn, line := pos.1, col := pos.2 })) with assume := some pos }
        return .let y t false (.var a) (← k)
    return .let y t ct e (← k) }) () c

def resolve (p : Program) : Program :=
  (p.mapDecls fun d =>
    if !(Unique.nodes 1 d.body).any (fun (_, c) => match c with | .let _ _ _ (.call f _) _ | .let _ _ _ (.prim f _) _ => isMarker f | _ => catchall% false) then d
    else
      let defs : Std.HashMap Var (Expr × Var) := (Unique.nodes 1 d.body).foldl (fun m (_, c) => match c with | .let x _ _ e _ => m.insert x (e, x) | _ => m) {}
      let srcs : Std.HashMap Var Src := d.srcs.foldl (fun m (x, s) => m.insert x s) {}
      let (b, srcs') := (rewrite d.keyMap srcs defs (Fuse.countUses {} d.body) d.body).run srcs
      Decl.setSrcs srcs' { d with body := b })

end Hpl.Assume

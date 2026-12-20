module

import Hpl.Spec.Fuse
public import Hpl.Pass.Fuse.Event
public import Hpl.Front.IR.Decl

public section

namespace Hpl.Fuse
open Std (HashMap HashSet)

def Why.noProducer : Why → Bool
  | .noList | .noArray | .returnsOther | .zReturnsOther => true
  | .reversedPush r p => r.noProducer && p.noProducer
  | .threeWays r p g => r.noProducer && p.noProducer && g.noProducer
  | _ => false
def headKey? (k : Ty.Lean) (xs : Var) (c : Code) : Option Ty.Lean := do
  if let some (h, [e]) := k.spine? then
    if h == ``List && e != .anyTy then return e
  let reads := c.collect fun
    | .let _ t _ (.proj (.obj 0) a) _ => if a.var == xs then [t.key] else []
    | _ => catchall% []
  match reads with
  | e :: es => guard (es.all (· == e)); return e
  | [] =>
    let (h, [e]) ← k.spine? | none
    guard (h == ``List)
    return e

def isPush : Expr → Option (Nat × Var × Var)
  | .prim f xs => (fams.zipIdx.find? (·.1.push.1 == f)).bind fun (m, k) => do return (k, ← xs[m.push.2.1]?.map (·.var), ← xs[m.push.2.2]?.map (·.var))
  | _ => none
def isUget : Expr → Option (Nat × Var × Var)
  | .prim `Array.getInternal (_ :: a :: j :: _) => some (0, a.var, j.var)
  | .prim f xs => (fams.zipIdx.find? (·.1.uget.1 == f)).bind fun (m, k) => do return (k, ← xs[m.uget.2.1]?.map (·.var), ← xs[m.uget.2.2]?.map (·.var))
  | _ => none
def isSize : Expr → Option (Nat × Var × Bool)
  | .prim f xs => (fams.zipIdx.findSome? fun (m, k) =>
      if m.size.1 == f then (xs[m.size.2]?).map (k, ·.var, false)
      else if m.usize.1 == f then (xs[m.usize.2]?).map (k, ·.var, true) else none)
  | _ => none
def isEmpty : Expr → Option Nat
  | .prim f _ => (fams.zipIdx.find? (·.1.empty.contains f)).map (·.2)
  | _ => none
def incOf (defs : HashMap Var Expr) (v i : Var) : Bool :=
  match defs[v]? with
  | some (.prim `USize.add [a, o]) => a.var == i && (match defs[o.var]? with | some (.lit (.int .usize 1)) => true | _ => false)
  | some (.prim `Nat.add [a, o]) => a.var == i && (match defs[o.var]? with | some (.lit (.nat 1)) => true | _ => false)
  | _ => false
structure Cons where
  d : Decl
  asP : Nat
  iP : Nat
  stopP : Nat
  jps : List (JoinId × List (Var × Place.TL) × JpContract × Code)
  step : Code
  fin : Code
  reads : List Nat
  list : Bool := false
  test : Option (Var × Place.TL × Nat × Nat) := none
def Cons.state (c : Cons) : List Nat := (List.range c.d.formals.length).filter fun p => p != c.asP && p != c.stopP
def Cons.stateTys (c : Cons) : List Place.TL := c.state.filterMap fun p => (c.d.formals[p]?).map (·.tl)
def Cons.ren (c : Cons) (st : List Var) : HashMap Var Var :=
  (c.state.filterMap fun p => (c.d.formals[p]?).map (·.x)).zip st |>.foldl (fun m (a, b) => m.insert a b) {}
def finOf (how : Nat) (acc : Var) : Code → Bool
  | .ret x => how == 0 && x.var == acc
  | .let r _ _ (.prim f xs) (.ret r') => r == r' && xs.getLast?.map (·.var) == some acc &&
      ((how == 1 && f == `List.reverse._redArg && xs.length == 1) || (how == 2 && f == `Array.toList && xs.length == 2))
  | .let x _ _ (.lit .erased) k => x != acc && finOf how acc k
  | _ => catchall% false
def replicates : List Lean.Name := [`List.replicateTR._redArg, `List.replicate._redArg]
def isRet : Code → Bool
  | .ret _ => true
  | _ => false
def isZip (f : Lean.Name) : Bool := f == `List.zipWith._at_.List.zip.spec_0._redArg
end Hpl.Fuse

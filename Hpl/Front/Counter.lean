module

import Hpl.Front.CodeKit
public import Hpl.Front.IR
import Hpl.Front.WalkP

public section

namespace Hpl.Counter

private def lineOf (c : Code) : List (Var × Place.TL × Expr) × Code := Code.walk (ρ := Unit) (fun _ c fc => match fc with
  | .let x t _ e k => let (ls, c) := k (); ((x, t, e) :: ls, c)
  | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => ([], c)) () c

structure Shape where
  nP : Nat
  accP : Nat
  pre : List (Var × Place.TL × Expr)
  test : Var
  lets : List (Var × Place.TL × Expr)
  ys : List Operand
  r : Var
  rTy : Place.TL
  cell : Var
  el : Var

def shape? (self : Lean.Name → Bool) (d : Decl) : Option Shape := do
  let (pre, .cases b alts none) := lineOf d.body | none
  let some (_, _, .prim g [u, v]) := pre.find? (·.1 == b.var) | none
  guard (Prim.numOp? .nat g == some .decEq)
  let lit0 (z : Var) := pre.any fun (x, _, e) => x == z && e matches .lit (.nat 0)
  let n ← if lit0 v then some u.var else if lit0 u then some v.var else none
  let some nP := d.params.findIdx? (·.1 == n) | none
  let some (.ret acc) := alts.lookup 1 | none
  let some step := alts.lookup 0 | none
  let some accP := d.params.findIdx? (·.1 == acc.var) | none
  guard (accP != nP && alts.length == 2)
  let (ls, .ret r) := lineOf step | none
  let some (r', rTy, call) := ls.getLast? | none
  let ys ← match call with | .call g ys | .prim g ys => if self g then some ys else none | _ => none
  guard (r' == r.var && ys.length == d.params.length)
  let ls := ls.dropLast
  let some cell := ys[accP]? | none
  let some (_, _, .ctor 1 2 0 0 [(.obj 0, el), (.obj 1, acc')]) := ls.find? (·.1 == cell.var) | none
  guard (acc'.var == acc.var)
  return { nP, accP, pre, test := b.var, lets := ls, ys, r := r.var, rTy, cell := cell.var, el := el.var }

structure DownC where
  cP : Nat
  nP : Nat
  pre : List (Var × Place.TL × Expr)
  test : Var
  done : Code
  step : Code
  dec : Var
  one : Var

private def selfUses (self : Lean.Name → Bool) (c : Code) : List (List Var) × Bool := Code.para (fun _ fc => match fc with
  | .let _ _ _ e (cs, p) =>
    match e with
    | .call g ys | .prim g ys => (if self g then ys.map (·.var) :: cs else cs, p)
    | .pap g _ _ _ => (cs, p || self g)
    | .lit _ | .var _ | .ctor .. | .proj .. | .conv .. | .ap .. | .arith .. | .natCmp .. | .mk _ | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => (cs, p)
  | .jp _ _ _ (c1, p1) (c2, p2) => (c1 ++ c2, p1 || p2)
  | .cases _ alts d =>
    (alts.map (·.2) ++ d.toList).foldl (fun (cs, p) (c, q) => (cs ++ c, p || q)) ([], false)
  | .inc _ _ k | .dec _ k => k
  | .jmp .. | .ret _ | .unreachable => ([], false)) c

private def downCounter? (self : Lean.Name → Bool) (d : Decl) (nP : Nat) : Option DownC := do
  let (pre, rest) := lineOf d.body
  let .cases b alts none := rest | none
  let some (_, _, .prim g [c, z]) := pre.find? (·.1 == b.var) | none
  guard (Prim.numOp? .nat g == some .decEq)
  let some (_, _, .lit (.nat 0)) := pre.find? (·.1 == z.var) | none
  let some cP := d.params.findIdx? (·.1 == c.var) | none
  let some (n, _) := d.params[nP]? | none
  guard (nP != cP && alts.length == 2)
  let some done := alts.lookup 1 | none
  let some step := alts.lookup 0 | none
  let sl := (lineOf step).1
  let isOne (o : Var) := (pre ++ sl).any fun (y, _, f) => y == o && f matches .lit (.nat 1)
  let isDec (e : Expr) : Bool := match e with
    | .prim g [c', o] => Prim.numOp? .nat g == some .sub && c'.var == c.var && isOne o.var
    | _ => false
  let some (dec, _, .prim _ [_, one]) := sl.find? (isDec ·.2.2) | none
  let one := one.var
  let (cs0, p0) := selfUses self (Code.wrapPlain pre .unreachable)
  let (cs1, p1) := selfUses self done
  let (cs2, p2) := selfUses self step
  guard (cs0.isEmpty && cs1.isEmpty && !p0 && !p1 && !p2)
  guard (cs2.all fun ys => ys.length == d.params.length && ys[cP]? == some dec && ys[nP]? == some n)
  return { cP, nP, pre, test := b.var, done, step, dec, one }

def upEntry? (self : Lean.Name → Bool) (pd : Decl) (args : List Var) : Option DownC :=
  if args.length != pd.params.length then none else
  (List.range args.length).findSome? fun nP => do
    let dc ← downCounter? self pd nP
    guard (args[nP]?.isSome && args[nP]? == args[dc.cP]?)
    return dc

end Hpl.Counter

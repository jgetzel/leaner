module

import Std.Data.HashMap.AdditionalOperations
public import Hpl.Front.IRUtil
import Hpl.Front.CodeKit
public import Hpl.Pass.Fuse.Pred
import Hpl.Spec.Fuse
public import Hpl.Pass.RCDefs
import Hpl.Front.IR.ClosureAbi
open Gear

public section

namespace Hpl.Fuse

open Std (HashMap HashSet)
def isUset : Expr → Option (Nat × Var × Var × Var)
  | .prim f xs => (fams.zipIdx.find? (·.1.uset.1 == f)).bind fun (m, k) => do
      return (k, ← xs[m.uset.2.1]?.map (·.var), ← xs[m.uset.2.2.1]?.map (·.var), ← xs[m.uset.2.2.2]?.map (·.var))
  | _ => none

def letMarks (m : HashMap Var Bool) (c : Code) : HashMap Var Bool := Code.walk (ρ := HashMap Var Bool) (γ := HashMap Var Bool) (fun m _ fc => match fc with
  | .let x _ ct _ k => k (m.insert x ct)
  | .jp _ _ _ b k => k (b m)
  | .cases _ alts d => alts.foldl (fun m p => p.2 m) (match d with | some c => c m | none => m)
  | .inc _ _ k | .dec _ k => k m
  | .jmp .. | .ret _ | .unreachable => m) m c

def hasUnreach (c : Code) : Bool := c.any (· matches .unreachable)

def allLets (p : Expr → Bool) (c : Code) : Bool := !c.any fun
  | .let _ _ _ e _ => !p e
  | _ => false

section
set_option linter.unusedSimpArgs false

attribute [irreducible] allLets

end

def totalCalls? (tp : HashSet Lean.Name) (div : Decl → Bool) (d : Decl) : Option (List Lean.Name) :=
  if div d || hasUnreach d.body || !allLets (fun e => totalExpr tp e || e matches .call ..) d.body then none
  else some d.body.callees

def totals (tp : HashSet Lean.Name) (decls : HashMap Lean.Name Decl) (div : Decl → Bool) : HashSet Lean.Name :=
  Graph.greatestClosed <| decls.filterMap fun _ d => totalCalls? tp div d

def stepEff (tp tot : HashSet Lean.Name) (pTot : Bool) (e : Expr) : Option Why :=
  if pTot || totalExpr tp e then none else match e with
    | .call g _ => if tot.contains g then none else some (.calls g)
    | .prim f _ => some (.effect (some f) false)
    | .op (.clo o@(.call _)) _ => some (.effect (some o.ext.name) false)
    | .ap .. => some (.effect none true)
    | _ => catchall% some (.effect none false)

def isLit0 (defs : HashMap Var Expr) (v : Var) : Bool :=
  match defs[v]? with | some (.lit (.int .usize 0)) | some (.lit (.nat 0)) => true | _ => catchall% false

def peelJps (c : Code) : List (JoinId × List (Var × Place.TL) × JpContract × Code) × Code :=
  Code.walkP (ρ := Unit) (γ := List (JoinId × List (Var × Place.TL) × JpContract × Code) × Code) (fun _ c fc => match fc with
    | .jp j ps ct (b, _) (_, k) => let r := k (); ((j, ps, ct, b) :: r.1, r.2)
    | _ => ([], c)) () c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] peelJps

end

def stepOk (tp tot : HashSet Lean.Name) (pTot : Bool) (d : Decl) (defs : HashMap Var Expr) (asP iP stopP : Nat) (as i stop : Var) (c : Code) : Except Why (List Nat) :=
  Code.walkP (ρ := Unit) (γ := Except Why (List Nat)) (fun _ _ fc => match fc with
    | .let x _ _ e (k0, k) => do
      if let .call g xs := e then
        if g == d.name then
          let .ret r := k0 | throw <| .text "non-tail self call in the consumer"
          unless r.var == x && (xs[asP]?).map (·.var) == some as && (stopP == asP || (xs[stopP]?).map (·.var) == some stop) && (xs[iP]?).any (incOf defs ·.var i) do
            throw <| .text "the consumer's self call does not pass (array, i+1, bound)"
          unless xs.zipIdx.all (fun (y, p) => p == asP || p == stopP || (y.var != as && y.var != stop)) do
            throw <| .text "the consumer's self call passes the array or its bound in another argument"
          return []
      if let some (f, a, j) := isUget e then
        if a == as then
          unless j == i do throw <| .text "the consumer reads another index than its counter"
          return f :: (← k ())
      if (Expr.vars e).contains as || (Expr.vars e).contains stop then throw .consumerUsesArray
      if let some why := stepEff tp tot pTot e then throw why
      k ()
    | .jp _ _ _ (_, b) (_, k) => return (← b ()) ++ (← k ())
    | .jmp _ xs => do
      if xs.any (·.var == as) || xs.any (·.var == stop) then throw <| .text "the consumer passes the array to a join point"
      return []
    | .cases x alts dflt => do
      if x.var == as || x.var == stop then throw <| .text "the consumer branches on the array"
      let rs ← alts.mapM fun p => p.2.2 ()
      let rd ← match dflt with
        | some (_, a) => a ()
        | none => pure []
      return rs.flatten ++ rd
    | .ret r => if !pTot then throw .earlyExit
        else if r.var == as || r.var == stop then throw <| .text "the consumer returns the array" else return []
    | .unreachable => return []
    | .inc .. | .dec .. => throw <| .text "reference counts") () c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] stepOk

end

def peelClosed (tp : HashSet Lean.Name) (c : Code) : List (Var × Place.TL × Bool × Expr) × Code :=
  Code.walkP (ρ := HashSet Var) (γ := List (Var × Place.TL × Bool × Expr) × Code) (fun bound c fc => match fc with
    | .let x t ct e (_, k) =>
      if totalExpr tp e && e.vars.all bound.contains then
        let (ls, rest) := k (bound.insert x)
        ((x, t, ct, e) :: ls, rest)
      else ([], c)
    | _ => ([], c)) {} c

def need (b : Bool) (msg : Why) : Except Why Unit := if b then pure () else throw msg

def need? {α : Type} (o : Option α) (msg : Why) : Except Why α := match o with | some a => pure a | none => throw msg

def testOf (ps : List Var) (asP : Nat) : Code → Except Why (Var × Place.TL × Var × Var × Option Nat × Nat × Nat × List (Nat × Code))
  | .let e ety _ (.prim op [i, stop]) (.cases e' alts none) => do
    need (e == e'.var) .blank
    let (stepTag, finTag) ← if op == `USize.decEq then pure (0, 1) else if op == `USize.decLt then pure (1, 0) else throw .blank
    pure (e, ety, i.var, stop.var, ps.idxOf? stop.var, stepTag, finTag, alts)
  | .let s _ _ (.prim `Array.size [_, a]) (.let e ety _ (.prim `Nat.decLt [i, s']) (.cases e' alts none)) => do
    need (e == e'.var && s == s'.var && ps[asP]? == some a.var) .blank
    pure (e, ety, i.var, s, some asP, 1, 0, alts)
  | _ => catchall% throw .blank

def consumer? (tp tot : HashSet Lean.Name) (pTot : Bool) (d : Decl) (asP : Nat) : Except Why Cons := do
  let (jps, rest) := peelJps d.body
  let ps := d.formals.map (·.x)
  let (pre, test) := peelClosed tp rest
  let (e, ety, i, stop, stopP?, stepTag, finTag, alts) ← testOf ps asP test
  need (!pre.any (·.1 == e)) (.text "the consumer's entry test rebinds a variable")
  let step ← need? (alts.lookup stepTag) .blank
  let fin ← need? (alts.lookup finTag) .blank
  let iP ← need? (ps.idxOf? i) .blank
  let stopP ← need? stopP? .blank
  let as ← need? ps[asP]? (.text "no such parameter")
  need (iP != asP && iP != stopP && (stopP != asP || stop != as)) (.text "the array is the counter or the bound")
  need (!(Version.mentions as fin || Version.mentions stop fin)) .resultUsesArray
  need (!fin.jumps.any fun (j, _) => jps.any (·.1 == j)) (.text "the consumer's result jumps to a join point before its test")
  let defs := Version.lets {} d.body
  let rj ← jps.mapM fun (_, _, _, b) => stepOk tp tot pTot d defs asP iP stopP as i stop b
  let rs ← stepOk tp tot pTot d defs asP iP stopP as i stop step
  return { d, asP, iP, stopP, jps, step := Code.wrapLets pre step, fin := Code.wrapLets pre fin, reads := rj.flatten ++ rs,
           test := some (e, ety, stepTag, finTag) }

structure St where
  next : Var
  nextJ : JoinId

abbrev M := StateT St (Except Why)

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }
instance : Supply .join St := { get := St.nextJ, set := fun s n => { s with nextJ := n } }

def copyOp (c : Cons) (step : Option (Var × JoinId × Operand)) (ren : HashMap Var Operand)
    (jren : HashMap JoinId JoinId) (code : Code) : M Code :=
  Code.walkP (ρ := HashMap Var Operand × HashMap JoinId JoinId) (γ := M Code) (fun r _ fc => let (ren, jren) := r; match fc with
    | .let x t ct e (k0, k) => do
      if let some (as, kj, el) := step then
        if let .proj (.obj 1) a := e then
          if c.list && a == as then return ← k r
        let element : Bool := match e with
          | .proj (.obj 0) a => c.list && a == as
          | _ => catchall% (isUget e).any (·.2.1 == as)
        if element then
          let x' ← fresh
          return .let x' t ct (.var el) (← k (ren.insert x (.of x'), jren))
        if let (.call g xs, .ret r) := (e, k0) then
          if g == c.d.name && r.var == x then
            return .jmp kj (c.state.filterMap fun p => (xs[p]?).map (Version.substOp ren))
      let x' ← fresh
      return .let x' t ct (Version.substExpr ren e) (← k (ren.insert x (.of x'), jren))
    | .jp j ps jc (_, b) (_, k) => do
      let j' ← freshJ
      let ps' ← ps.mapM fun (p, t) => do let p' ← fresh; return (p, p', t)
      let renB := ps'.foldl (fun m (p, p', _) => m.insert p (.of p')) ren
      return .jp j' (ps'.map fun (_, p', t) => (p', t)) (jc.mapVars fun y => (renB.getD y (.of y)).var) (← b (renB, jren.insert j j')) (← k (ren, jren.insert j j'))
    | .jmp j xs => return .jmp (jren.getD j j) (xs.map (Version.substOp ren))
    | .cases x alts d => do
      let alts' ← alts.mapM fun p => return (p.1, ← p.2.2 r)
      return .cases (Version.substOp ren x) alts' (← match d with | some (_, a) => some <$> a r | none => pure none)
    | .ret x => return .ret (Version.substOp ren x)
    | .unreachable => return .unreachable
    | .inc x n (_, k) => return .inc (Version.substOp ren (.of x)).var n (← k r)
    | .dec x (_, k) => return .dec (Version.substOp ren (.of x)).var (← k r)) (ren, jren) code

section
set_option linter.unusedSimpArgs false

attribute [irreducible] copyOp

end

def copy (c : Cons) (step : Option (Var × JoinId × Var)) (ren : HashMap Var Var)
    (jren : HashMap JoinId JoinId) (code : Code) : M Code :=
  copyOp c (step.map fun (a, j, v) => (a, j, Operand.of v)) (Version.ofVars ren) jren code

def withTest (c : Cons) (step : Bool) (ren : HashMap Var Var) (k : HashMap Var Var → M Code) : M Code := do
  let some (e, t, sTag, fTag) := c.test | k ren
  unless Version.mentions e (if step then c.step else c.fin) do return ← k ren
  let e' ← fresh
  return .let e' t ((letMarks {} c.d.body).getD e false) (let n := if step then sTag else fTag; .lit (if t.lay == .bool then .bool (n == 1) else .int t.lay n)) (← k (ren.insert e e'))

def fin (c : Cons) (st : List Var) : M Code :=
  withTest c false (c.ren st) fun ren => copy c none ren {} c.fin

def emitOp (c : Cons) (st : List Var) (el : Operand) (rest : List Var → M Code) : M Code := do
  let k ← freshJ
  let st' ← c.state.mapM fun _ => fresh
  let restC ← rest st'
  let some as := (c.d.formals[c.asP]?).map (·.x) | throw <| .text "no array parameter"
  let mut jren : HashMap JoinId JoinId := {}
  for (j, _, _, _) in c.jps do jren := jren.insert j (← freshJ)
  let body ← withTest c true (c.ren st) fun ren => copyOp c (some (as, k, el)) (Version.ofVars ren) jren c.step
  let mut out := body
  for (j, ps, jc, b) in c.jps.reverse do
    let ps' ← ps.mapM fun (p, t) => do let p' ← fresh; return (p, p', t)
    let renB := ps'.foldl (fun m (p, p', _) => m.insert p p') (c.ren st)
    out := .jp (jren.getD j j) (ps'.map fun (_, p', t) => (p', t)) (jc.mapVars fun y => renB.getD y y) (← copyOp c (some (as, k, el)) (Version.ofVars renB) jren b) out
  return .jp k (st'.zip c.stateTys) {} restC out

private def emit (c : Cons) (st : List Var) (el : Var) (rest : List Var → M Code) : M Code := emitOp c st (.of el) rest

def emitOf (rev : Bool) : Expr → Option (Option Nat × Var × Var)
  | .ctor 1 2 0 0 [(.obj 0, v), (.obj 1, a)] => if rev then some (none, a, v) else none
  | e => if rev then none else (isPush e).map fun (k, a, v) => (some k, a, v)

def emitVal (rev : Bool) : Expr → Option Operand
  | .ctor 1 2 0 0 [(.obj 0, v), (.obj 1, _)] => if rev then some v else none
  | .prim f xs => if rev then none else (fams.find? (·.push.1 == f)).bind fun m => xs[m.push.2.2]?
  | _ => catchall% none

end Hpl.Fuse

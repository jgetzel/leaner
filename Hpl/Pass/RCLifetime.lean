module

public import Hpl.Pass.RCDefs
import Hpl.Pass.RCTab
import Hpl.Front.PrimSym

public section

namespace Hpl.RC

inductive Provenance where
  | owned
  | borrowed
  | alias (parent : Var)
  | projection (parent : Var)
  | field (parent : Var)
  | capture (parent : Var)
  | borrowable (array : Var) (rewrite : Expr) (fallback : Option Var)
  | ownedRead (array : Option Var)
  | borrowedRead (array : Option Var)

def provenance (defOk : Var → Bool) : Expr → Provenance
  | .proj (.obj _) p => .projection p
  | .proj _ p | .var p => .alias p
  | .field _ p | .vfield _ _ p => .field p
  | .op (.clo (.get _)) [p] => .capture p
  | .op (.clo (.get _)) _ | .lit (.boxed ..) | .lit (.static ..) => .borrowed
  | .prim f xs =>
    match borrowedGets.find? (fun (a, b, _) => a == f || b == f) with
    | none => .owned
    | some (_, b, i) =>
      let needsDefault := Prim.op? b == some (.arr .arr .getBor!)
      let fallback := if needsDefault then xs[1]?.map (·.var) else none
      let p := if needsDefault && !fallback.any defOk then none else xs[i]?.map (·.var)
      if f == b then .borrowedRead p else
      match p with
      | some a => .borrowable a (.prim b xs) fallback
      | none => .owned
  | .op (.arr op e) xs =>
    let (p, fallback) := match op.owned, xs with
      | .uget, a :: _ | .get, a :: _ => (some a.var, none)
      | .get!, [d, a, _] => (if defOk d then some a.var else none, some d.var)
      | _, _ => (none, none)
    if op != op.owned then .borrowedRead p else
    if op == op.borrow then .owned else
    match p with
    | some a => if e.elemPlace.supports op.borrow then .borrowable a (.op (.arr op.borrow e) xs) fallback else .ownedRead p
    | none => .ownedRead none
  | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.nat _) | .lit .erased | .lit (.str _)
  | .op (.clo _) _ | .op (.late _) _ | .op (.fuse _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.excl _) _
  | .call .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .vmk .. | .reset .. | .reuse .. | .wide .. => .owned

def Provenance.parent? : Provenance → Option Var
  | .projection p | .field p | .capture p | .borrowable p _ _ => some p
  | .owned | .borrowed | .alias _ | .ownedRead _ | .borrowedRead _ => none

def Provenance.unownedParent? : Provenance → Option Var
  | .field _ => none
  | src => src.parent?

def Provenance.frozen (s : VarSet) : Provenance → Bool
  | .capture _ => false
  | .alias p => s.contains p
  | .ownedRead p | .borrowedRead p => p.any s.contains
  | src => src.parent?.any s.contains

def defOk (unowned stable : VarSet) (d : Var) : Bool := unowned.contains d || stable.contains d

def insertAll (s : VarSet) (xs : List Var) : VarSet := xs.foldl (·.insert ·) s

private def persistentLiteral (frozenWord : Option Nat) : Lit → Bool
  | .nat n => n < 2 ^ 31 || frozenWord == some 64
  | .str _ => frozenWord.isSome
  | .erased | .static _ | .boxed .. | .bool _ | .int .. | .f64 _ | .f32 _ => true

private def stableValues (frozenWord : Option Nat) (c : Code) (s : VarSet) : VarSet :=
  let imm := c.fold (fun (known : VarSet) c => match c with
    | .let x _ _ e _ =>
      let stable : Bool := match e with
        | .lit l => persistentLiteral frozenWord l
        | .ctor _ 0 0 0 [] => true
        | .var y | .field _ y | .vfield _ _ y => known.contains y.var
        | .mk ys | .vmk _ ys => ys.all fun y => known.contains y.var
        | _ => catchall% false
      if stable then known.insert x else known
    | _ => known) {}
  s.union imm

def immortals (c : Code) (s : VarSet) : VarSet := stableValues none c s

def frozenVars (d : Decl) (seed : List Var) (stable : VarSet) (persistent : Expr → Bool := fun _ => false) : VarSet :=
  d.body.fold (fun s c => match c with
    | .let x t _ e _ =>
      let derived := t.lay.isObj && (persistent e || (match e with | .prim g _ => g == Par.frozenVal | _ => false) ||
        (provenance (defOk s stable) e).frozen s)
      if derived then s.insert x else s
    | _ => s) (insertAll {} seed)

def constBound (consts : Std.HashSet Lean.Name) (s : VarSet) (c : Code) : VarSet := c.fold (fun s c => match c with
  | .let x _ _ (.prim f _) _ => if consts.contains f then s.insert x else s
  | _ => s) s

def persistentExpr (onces : Std.HashSet Lean.Name) (word : Nat) : Expr → Bool
  | .lit l => persistentLiteral (some word) l
  | .call f [] => onces.contains f
  | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => false

def oncesOf (p : Program) : Std.HashSet Lean.Name :=
  p.decls.foldl (fun s d => if d.once && d.formals.isEmpty then s.insert d.name else s) {}

def frozenIn (consts onces : Std.HashSet Lean.Name) (word : Nat) (d : Decl) : VarSet :=
  let stable := stableValues (some word) d.body (constBound consts {} d.body)
  frozenVars d [] stable (persistentExpr onces word)

end Hpl.RC

module

public import Hpl.Front.IR

public section

namespace Hpl

inductive Expr.NameRole where
  | call
  | prim
  | pap (args : Nat)
  | clo (fixed : Nat)
  | target
  deriving Repr, Inhabited, BEq, DecidableEq

@[specialize] def CloTarget.traverseNames {f : Type → Type} [Applicative f] (g : Lean.Name → f Lean.Name) : CloTarget → f CloTarget
  | .decl n s a => (.decl · s a) <$> g n
  | .entry e b s a => (.entry · · s a) <$> g e <*> g b
  | .flat n b e => (.flat · · e) <$> g n <*> g b
  | .sig s => pure (.sig s)

@[specialize] def SVal.traverseNames {f : Type → Type} [Applicative f] (g : Expr.NameRole → Lean.Name → f Lean.Name) : SVal → f SVal
  | .scalar n => pure (.scalar n)
  | .str s => pure (.str s)
  | .ctor c fs => .ctor c <$> listA (fun ⟨v, _⟩ => v.traverseNames g) fs.attach
  | .clo fn s n fs => (.clo · s n ·) <$> g (.clo fs.length) fn <*> listA (fun ⟨v, _⟩ => v.traverseNames g) fs.attach

@[specialize] def Expr.traverseNames {f : Type → Type} [Applicative f] (g : Expr.NameRole → Lean.Name → f Lean.Name) : Expr → f Expr
  | .call fn ys => (.call · ys) <$> g .call fn
  | .prim fn ys => (.prim · ys) <$> g .prim fn
  | .pap fn s n ys => (.pap · s n ys) <$> g (.pap ys.length) fn
  | .op (.clo (.test t k)) ys => (fun t => .op (.clo (.test t k)) ys) <$> t.traverseNames (g .target)
  | .lit (.static v) => (.lit <| .static ·) <$> v.traverseNames g
  | e@(.lit (.bool _)) | e@(.lit (.int ..)) | e@(.lit (.f64 _)) | e@(.lit (.f32 _)) | e@(.lit (.nat _)) | e@(.lit .erased) | e@(.lit (.str _)) | e@(.lit (.boxed ..))
  | e@(.var _) | e@(.ctor ..) | e@(.proj ..) | e@(.conv ..) | e@(.ap ..)
  | e@(.arith ..) | e@(.natCmp ..) | e@(.mk _) | e@(.field ..) | e@(.vmk ..) | e@(.vfield ..) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..)
  | e@(.op (.arr ..) _) | e@(.op (.late _) _) | e@(.op (.fuse _) _) | e@(.op (.lb _) _) | e@(.op (.drop _) _) | e@(.op (.cat _) _) | e@(.op (.excl _) _)
  | e@(.op (.clo (.get _)) _) | e@(.op (.clo .keep) _) | e@(.op (.clo (.call _)) _) => pure e

def Expr.refs (e : Expr) : List (Expr.NameRole × Lean.Name) := e.traverseNames (f := Expr.Ops (Expr.NameRole × Lean.Name)) fun k n => [(k, n)]

def Expr.mapNames (r : Expr.NameRole → Lean.Name → Lean.Name) (e : Expr) : Expr := Id.run (e.traverseNames fun k n => pure (r k n))

@[inline] def Conversion.Edge.traverseNames {f : Type → Type} [Applicative f] (g : Lean.Name → f Lean.Name) : Conversion.Edge → f Conversion.Edge
  | .arg n i => (.arg · i) <$> g n
  | .result n => .result <$> g n
  | .capture n i => (.capture · i) <$> g n
  | e => catchall% pure e

def Conversion.Edge.refs (e : Conversion.Edge) : List Lean.Name := e.traverseNames (f := Expr.Ops Lean.Name) fun n => [n]

def Conversion.Edge.mapNames (r : Lean.Name → Lean.Name) (e : Conversion.Edge) : Conversion.Edge := Id.run (e.traverseNames fun n => pure (r n))

def Conv.refs (c : Conv) : List Lean.Name := (c.edge.map (·.refs)).getD []

def Conv.mapNames (r : Lean.Name → Lean.Name) (c : Conv) : Conv := { c with edge := c.edge.map (·.mapNames r) }

@[inline] def Conversion.traverseNames {f : Type → Type} [Applicative f] (g : Lean.Name → f Lean.Name) (c : Conversion) : f Conversion :=
  let edge : f Conversion.Edge := c.edge.traverseNames g
  (fun edge => { c with edge }) <$> edge

def Conversion.refs (c : Conversion) : List Lean.Name := c.traverseNames (f := Expr.Ops Lean.Name) fun n => [n]

def Conversion.mapNames (r : Lean.Name → Lean.Name) (c : Conversion) : Conversion := Id.run (c.traverseNames fun n => pure (r n))

end Hpl

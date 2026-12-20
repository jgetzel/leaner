module

public import Hpl.Front.IR.Decl
import Hpl.Front.PrimSym
import Hpl.Front.DeclEq
import Lean.Compiler.NameMangling

public section

namespace Hpl.Prim

structure View where
  private mk ::
  private row : Row
  private args : List (Role × Operand)

def View.op (v : View) : PrimOp := v.row.op

def View.arg? (v : View) (r : Role) : Option Var :=
  match v.args.filter (·.1 == r) with
  | [(_, x)] => some x.var
  | _ => none

structure Providers where
  lean : List Lean.Name := []
  source : List Decl := []

structure Operations where
  private mk ::
  private prims : Std.HashMap Lean.Name Row
  private calls : Std.HashMap Lean.Name Row

private def Row.matchesParams (row : Row) (name : Lean.Name) (params : List α) (erased : α → Bool) : Bool :=
  let roles := row.layout name
  roles.length == params.length && (roles.zip params).all fun (k, p) => erased p == (k == .ty || k == .prf)

private def Row.matchesKeys (r : Row) (roles : List Role) (keys : List Ty.Lean × Ty.Lean) : Bool := Id.run do
  let .arr .arr op := r.op | return false
  unless roles.length == keys.1.length do return false
  let args := roles.zip keys.1
  let some a := args.lookup .arr | return false
  let some (head, [elem]) := a.spine? | return false
  unless head == ``Array do return false
  for (k, t) in args do
    let ok : Bool := match k with
      | .ty | .prf => t == .erasedTy
      | .arr | .arr2 => t == a
      | .val | .dflt => t == elem
      | .idx | .idx2 | .cap => t.isNat
      | _ => false
    unless ok do return false
  return match op with
    | .size => keys.2.isNat
    | .get! | .get => keys.2 == elem
    | _ => keys.2 == a

private def external? (sources : Providers) (e : ExtFn) : Option Row := do
  guard (!e.foreign && e.voids.isEmpty && e.ret == .obj && e.params.all (·.ty == .obj))
  let r ← row? e.name
  match e.kind with
  | .standard sym => guard (r.op.sym? == some sym)
  | .lean sym => guard (sources.lean.contains e.name && defOp e.name == some r.op &&
      sym == e.name.mangle (Lean.mkPackageSymbolPrefix none))
  | _ => none
  guard (r.matchesParams e.name e.params (·.erased) && r.matchesKeys (r.layout e.name) (← e.keys))
  return r

private def casts (d : Decl) : List Var := d.body.collect fun
  | .let x _ true _ _ => [x]
  | _ => []

private def definition? (p : Program) (d : Decl) : Option Row := do
  guard (d.internal && d.made.isEmpty && !d.computedOnce && d.voids.isEmpty)
  let current ← p.decl? d.name
  guard (d.ret.lay == .obj && d.formals.all (·.tl.lay == .obj) && current == d && casts current == casts d)
  let r ← definitionRows.find? (·.fires d.name)
  guard (r.matchesParams d.name d.formals (·.tl.key == .erasedTy) && r.matchesKeys (r.layout d.name) d.keySig)
  return r

def Operations.ofProgram (p : Program) (sources : Providers := {}) : Operations :=
  let prims : Std.HashMap Lean.Name Row := p.extMap.fold (init := {}) fun m n e =>
    match external? sources e with
    | some r => m.insert n r
    | none => m
  let calls : Std.HashMap Lean.Name Row := sources.source.foldl (init := {}) fun m d =>
    match definition? p d with
    | some r => m.insert d.name r
    | none => m
  ⟨prims, calls⟩

private def Operations.view? (ops : Operations) (e : Expr) : Option View := do
  let (n, xs, row) ← match e with
    | .prim n xs => do pure (n, xs, ← ops.prims[n]?)
    | .call n xs => do pure (n, xs, ← ops.calls[n]?)
    | _ => none
  let roles := row.layout n
  guard (roles.length == xs.length && xs.all (·.cast.isNone))
  return ⟨row, roles.zip xs⟩

private def View.fits (v : View) (types : Std.HashMap Var Place.TL) (result : Place.TL) : Bool :=
  let args := v.args.mapM fun (_, x) => types[x.var]?
  result.lay == .obj && args.any fun ts =>
    ts.all (·.lay == .obj) && v.row.matchesKeys (v.args.map Prod.fst) (ts.map (·.key), result.key)

def Operations.checked? (ops : Operations) (types : Thunk (Std.HashMap Var Place.TL))
    (t : Place.TL) (ct : Bool) (e : Expr) : Option View :=
  (ops.view? e).filter fun v => !ct && v.fits types.get t

end Hpl.Prim

module

public import Hpl.Pass.PassM
import Hpl.Pass.Unbox.Conv
import Hpl.Front.Boundary
import Hpl.Front.Fresh

public section

namespace Hpl.Unbox

open Std

def flatElem : Ty → Bool
  | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .bool => true
  | .int | .obj | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => false

private structure ConstRef where
  name : Lean.Name
  prim : Bool
  deriving BEq, Hashable

private def ConstRef.read (r : ConstRef) : Expr :=
  if r.prim then .prim r.name [] else .call r.name []

private def constRef? (consts : HashSet ConstRef) (e : Expr) : Option ConstRef := do
  let r ← match e with
    | .prim f [] => some (ConstRef.mk f true)
    | .call f [] => some (ConstRef.mk f false)
    | _ => catchall% none
  guard (consts.contains r)
  return r

private structure ConstSite where
  source : ConstRef
  src : Ty
  dst : Ty
  srcKey : Ty.Lean
  dstKey : Ty.Lean
  helper : Option Lean.Name
  deriving BEq, Hashable

private abbrev Reads := HashMap Var (ConstRef × Ty × Ty.Lean)

private def constSite? (images : Option (HashSet Lean.Name)) (reads : Reads) (t : Place.TL) (e : Expr) : Option (Var × ConstSite) := do
  let (y, helper) ← match images, e with
    | none, .conv c y => do
      guard (c.layKind == Conv.Kind.unbox && !c.slot)
      let .arr el := c.held | none
      guard (flatElem el)
      pure (y, none)
    | some fs, .call f [y] => do
      guard (fs.contains f && t.lay == .obj && y.cast.isNone)
      pure (y, some f)
    | _, _ => catchall% none
  let (source, src, key) ← reads[y.var]?
  return (y.var, ⟨source, src, t.lay, key, t.key, helper⟩)

private def constReads (consts : HashSet ConstRef) (reads : Reads) (x : Var) (t : Place.TL) (e : Expr) : Reads :=
  match constRef? consts e with
  | some g => reads.insert x (g, t.lay, t.key)
  | none => reads

private def constOnce (site : ConstSite) (name : Lean.Name) : Decl :=
  let t0 := Place.TL.stated site.srcKey (Boundary.Site.constRead.lay site.src)
  let ret := Place.TL.stated site.dstKey site.dst
  let e := match site.helper with
    | some f => Expr.call f [0]
    | none =>
      let plan := Hpl.Conversion.coerce site.srcKey t0.lay site.dst (.result site.source.name) (some .constRead)
      (Expr.unbox site.dst 0).withPlan (some { plan with dst := ⟨site.dstKey, site.dst⟩ })
  { name, made := [(site.source.name, .conv)], formals := [], ret, internal := true, once := true,
    body := .let 0 t0 false site.source.read (.let 1 ret false e (.ret 1)) }

private structure Pool where
  taken : HashSet Lean.Name
  names : HashMap ConstSite Lean.Name := {}
  added : Array Decl := #[]

private def accessor (site : ConstSite) : StateM Pool Lean.Name := do
  if let some name := (← get).names[site]? then return name
  let (name, taken) := Gear.Fresh.take (← get).taken (Made.conv.name site.source.name)
  modify fun s => { taken, names := s.names.insert site name, added := s.added.push (constOnce site name) }
  return name

private def constGo (consts : HashSet ConstRef) (images : Option (HashSet Lean.Name)) (d : Decl) : StateM Pool Decl := do
  unless d.body.any (fun | .let _ _ _ e _ => (constRef? consts e).isSome | _ => catchall% false) do return d
  let hooks : Code.Hooks (StateT (HashSet Var) (StateM Pool)) Reads := {
    «let» := fun reads x t ct e _ k => do
      let some (y, site) := constSite? images reads t e | return .let x t ct e (← k)
      modify fun s => s.insert y
      let name ← liftM (accessor site)
      return .let x t ct (.call name []) (← k) }
  let (body, replaced) ← (d.body.rewriteM (hooks.toRewrite (sc := { letK := constReads consts })) {}).run {}
  if replaced.isEmpty then return d
  return { d with body := (Code.dce (fun x _ => replaced.contains x) body).1 }

def constConversions (p : Program) (images : Option (HashSet Lean.Name) := none) : Program := Id.run do
  let consts := p.exts.foldl (init := ({} : HashSet ConstRef)) fun s e => if e.kind matches .const .. then s.insert ⟨e.name, true⟩ else s
  let consts := p.decls.foldl (init := consts) fun s d => if d.baked.isSome then s.insert ⟨d.name, false⟩ else s
  if consts.isEmpty then return p
  let (q, pool) := (p.mapDeclsM (constGo consts images)).run { taken := Fresh.used p }
  if pool.added.isEmpty then return p
  return q.withDecls (q.decls ++ pool.added.toList)

end Hpl.Unbox

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def constconv : Pass Unit Unit phU phU where
  name := "constconv"
  run _ _ p := do return (.out (Unbox.constConversions p), ())

end Hpl.Pipeline.Passes

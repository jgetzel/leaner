module

public import Hpl.Pass.Unbox.Analysis
import Hpl.Pass.Facts
import Hpl.Front.CodeKit
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Front.Prim

namespace Hpl.Unbox

open Std

private abbrev Key := Ty.Lean × Bool
private abbrev Cells := Key → Option (List (List (Slot × Key)))
private abbrev Binding := Var × Place.TL × Expr

private def atEntry (d : Decl) (fn : Operand) (site : Var) (loop : Code) : Option Code := do
  let hit : Code → Bool := fun
    | .let x _ _ (.ap ..) _ => x == site
    | _ => catchall% false
  let reached := allPaths (fun c => hit c || match c with
    | .let x _ _ (.op (.clo (.test (.sig _) _)) [f]) (.cases y [(0, slow), (1, _)] none) =>
      f == fn && y == .of x && allPaths hit {} slow
    | _ => catchall% false) {}
  if reached d.body then return loop
  let (pre, .cases z arms other) ← Code.walk (ρ := Unit) (γ := Option (List Binding × Code)) (fun _ c fc => match fc with
    | .let x t false e k => do
      match e with
      | .lit _ | .arith .. | .natCmp .. => pure ()
      | .conv cv _ => guard (cv.held.isScalar && cv.mode == .copy)
      | .prim f _ => guard (Prim.op? f matches some (.num _ _))
      | _ => catchall% none
      let (ps, c) ← k ()
      return ((x, t, e) :: ps, c)
    | .jp _ _ _ _ k => k ()
    | .cases .. => some ([], c)
    | _ => catchall% none) () d.body | none
  let branches := arms.map (·.2) ++ other.toList
  let [taken] := branches.filter (·.any hit) | none
  guard (reached taken)
  for b in branches do
    unless b.any hit do
      guard (!b.callsTo d.name && !b.any (fun | .jmp .. => true | _ => catchall% false))
  let replace (b : Code) := if b.any hit then loop else b
  return Code.wrapPlain pre (.cases z (arms.map fun (i, b) => (i, replace b)) (other.map replace))

private structure Stable where
  vars : HashSet Var
  bindings : Array Binding := #[]

private def stableInputs (d : Decl) : Option Stable := do
  let calls := d.body.calls.filterMap fun (g, xs) => if g == d.name then some xs else none
  guard (!calls.isEmpty)
  let vars := d.formals.zipIdx.filterMap fun (p, i) =>
    if calls.all (fun xs => xs[i]? == some (.of p.x)) then some p.x else none
  return d.body.fold (b := ({ vars := HashSet.ofList vars } : Stable)) fun s c => match c with
    | .let x t false e _ =>
      if (e matches .mk _ | .field .. | .var _) && e.ops.all (fun v => v.cast.isNone && s.vars.contains v.var) then
        { vars := s.vars.insert x, bindings := s.bindings.push (x, t, e) } else s
    | _ => catchall% s

private structure Lifted where
  param : Var × Place.TL
  slot : Binding
  image : Binding

private def plan (cells : Cells) (leave : HashMap Key Lean.Name) (d : Decl) (inv : Stable)
    (tls : HashMap Var Place.TL) (arg : Operand) (key : Ty.Lean) (base : Nat) : Option (Place.TL × Expr × List Lifted) := do
  let defs := Version.lets {} d.body
  let some (.conv cv src) := defs[arg.var]? | none
  guard (cv.slot && cv.mode == .copy && cv.dst == .obj && src.cast.isNone)
  let .struct _ r := cv.src | none
  let .ctor tag := r.lean | none
  let some (.mk ys) := defs[src.var]? | none
  let some ks := (← cells (key, true))[tag]? | none
  let t ← tls[src.var]?
  let boxed ← tls[arg.var]?
  guard (boxed.lay == cv.dst && Ty.Lean.converted cv t.key boxed.key == key)
  guard (t.key == key && Ty.sameStorage t.lay cv.src && r.fields.length == ys.length && ks.length == ys.length)
  let mut fields := #[]
  let mut lifted := #[]
  for ((slot, ty), a) in r.fields.zip ys do
    let k ← ks.lookup slot
    let u ← tls[a.var]?
    guard (a.cast.isNone && Ty.sameStorage u.lay ty)
    if let some f := leave[k]? then
      guard (slot matches .obj _)
      guard (inv.vars.contains a.var && k.1 == u.key && (k.2 || ty == .obj))
      let x := base + 3 * lifted.size
      let tl := Place.TL.stated k.1 .obj
      let e := if ty == .obj then Expr.var a else Expr.conv { src := ty, dst := .obj, slot := true } a
      lifted := lifted.push ({ param := (x, tl), slot := (x + 1, tl, e), image := (x + 2, tl, .call f [.of (x + 1)]) } : Lifted)
      fields := fields.push (slot, Operand.of x)
    else
      guard (ty.sameRep (Slot.ty slot))
      fields := fields.push (slot, a)
  guard (!lifted.isEmpty)
  let h := r.leanHdr
  return (boxed.withKey key, .ctor tag h.objs h.usize h.ssize fields.toList, lifted.toList)

private def specialize (entries : HashMap Ty.Lean Lean.Name) (cells : Cells) (enter leave : HashMap Key Lean.Name)
    (d : Decl) (name : Lean.Name) : Option (Decl × Decl) := do
  guard (d.internal && !d.computedOnce && !d.entry && d.flatOf?.isNone && !d.noAlloc)
  let [(site, out, fn, arg)] := d.body.collect (fun
    | .let x t false (.ap fn [a]) _ => [(x, t, fn, a)]
    | _ => catchall% []) | none
  let inv ← stableInputs d
  guard (fn.cast.isNone && arg.cast.isNone && inv.vars.contains fn.var)
  let tls := d.tlMap
  let ft ← tls[fn.var]?
  let .arrow a b := ft.key | none
  let entry ← entries[ft.key]?
  guard (out.key == b && !enter.contains (b, true) && leave.contains (a, true))
  guard (ft.lay == .obj)
  let first := d.firstVar
  let (atp, ctor, fields) ← plan cells leave d inv tls arg a (first + 4)
  let params := (first, Place.TL.stated ft.key .obj) :: fields.map (·.param)
  let extra := params.map (Operand.of ·.1)
  let body := d.body.map { bind := fun x t ct e k =>
    if x == site then Code.let (first + 1) atp false ctor (.let x t ct (.ap (.of first) [.of (first + 1)]) k)
    else match e with
      | .call g ys => if g == d.name then Code.let x t ct (.call name (ys ++ extra)) k else Code.let x t ct e k
      | _ => catchall% .let x t ct e k }
  let worker := { d with
    name, formals := d.formals ++ params.map Decl.Param.plain, made := (d.name, .loop) :: d.made
    body := (Code.dce (pure? {} d.keyMap) body).1 }
  let j := d.firstJoin
  let args := d.formals.map (Operand.of ·.x)
  let run := Code.let (first + 1) (d.ret.produced d.ret.lay) false (.call name (args ++ extra)) (.ret (.of (first + 1)))
  let normal := Code.jmp j (fn :: fields.map (Operand.of ·.slot.1))
  let lean := Code.let (first + 2) (.stated ft.key .obj) false (.op (.clo (.get 0)) [fn])
    (Code.wrapPlain (fields.map (·.image)) (.jmp j (.of (first + 2) :: fields.map (Operand.of ·.image.1))))
  let choose := Code.let (first + 3) .bool false (.op (.clo (.test (.decl entry "" 2) 1)) [fn])
    (.cases (.of (first + 3)) [(0, normal), (1, lean)] none)
  let wrapper := Code.wrapPlainArr inv.bindings (Code.wrapPlain (fields.map (·.slot)) (.jp j params {} run choose))
  let body ← atEntry d fn site (Code.dce (pure? {} d.keyMap) wrapper).1
  return (Check.prune { d with body }, Check.prune worker)

public def loopApply (entries : HashMap Ty.Lean Lean.Name)
    (cells : Ty.Lean × Bool → Option (List (List (Slot × Ty.Lean × Bool))))
    (enter leave : HashMap (Ty.Lean × Bool) Lean.Name) (p : Program) : Program := Id.run do
  if entries.isEmpty then return p
  let mut used := Fresh.used p
  let mut decls := #[]
  for d in p.decls do
    let name := Gear.Fresh.pick used (Made.loop.name d.name)
    match specialize entries cells enter leave d name with
    | some (wrapper, worker) =>
      used := used.insert name
      decls := (decls.push wrapper).push worker
    | none => decls := decls.push d
  return p.withDecls decls.toList

end Hpl.Unbox

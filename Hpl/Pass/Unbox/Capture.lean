module

public import Hpl.Front.IR.Decl
public import Hpl.Spec.PassCache
import Hpl.Front.CodeKit
import Hpl.Front.Fresh
import Hpl.Front.IRUtil
import Hpl.Pass.Fuse.Emit
import Hpl.Spec.Fuse

namespace Hpl.Unbox.Capture

open Std

private structure Build where
  used : HashSet Lean.Name
  extra : Array Decl := #[]

private abbrev M := StateT Build Option

private def add (d : Decl) : M Lean.Name := do
  let st ← get
  let (name, used) := Gear.Fresh.take st.used d.name
  set { st with used, extra := st.extra.push { d with name } }
  return name

private structure Context where
  decls : HashMap Lean.Name Decl
  prims : HashSet Lean.Name
  maps : HashSet Lean.Name

private def borrowedOnly (ctx : Context) (x : Var) (body : Code) : Bool :=
  let uses (c : Code) := c.useStep (fun seen v => seen || v == x) false
  !body.any fun c => match c with
    | .let _ _ _ (.call g args) _ =>
      args.zipIdx.any fun (a, i) =>
        a.var == x && !(ctx.decls[g]?.bind (·.formals[i]?)).any (·.borrowed)
    | .let _ _ _ (.prim g _) _ =>
      uses c && !(Prim.op? g matches some (.arr _ .size) | some (.arr _ .usize) | some (.arr _ .get) | some (.arr _ .uget))
    | _ => catchall% uses c

private structure Scope where
  known : HashSet Var
  residual : Code → Code := id
  moved : List Var := []

private def build (ctx : Context) (d : Decl) (k : Nat) (result : Place.TL) : M Lean.Name := do
  let captures := d.formals.take k
  let args := d.formals.drop k
  let made := (d.name, Made.pap) :: d.made
  let base := Made.pap.name d.name
  let first := d.firstVar
  let worker (formals : List Decl.Param) (ret : Place.TL) (body : Code) (retHead : Lean.Name) :=
    let bound := body.foldBinders (fun (vs : HashSet Var) y _ => vs.insert y) (.ofList (formals.map (·.x)))
    let shapes := d.shapes.filter (bound.contains ·.1)
    add { name := base, made, internal := true, formals, shapes, tvars := d.tvars, ret, retHead, body }
  let init ← Code.walkP (ρ := Scope) (γ := M Code) (fun s _ fc => do
    match fc with
    | .cases a alts df =>
      guard (s.known.contains a.var && a.cast.isNone && (!alts.isEmpty || df.isSome))
      return .cases a (← alts.mapM fun (i, _, b) => do return (i, ← b s)) (← df.mapM fun (_, b) => b s)
    | .jp j ps ct (b, _) (_, tail) =>
      tail { s with residual := fun c => s.residual (.jp j ps ct b c) }
    | .let x t ct e (rest, tail) =>
      guard (e.vars.all s.known.contains)
      if let .call g ys := e then
        guard (!ct && ctx.maps.contains g && ys.any fun y => captures.any fun p => p.x == y.var && p.tl.key.elem?.isSome)
        let body := s.residual rest
        let uses := body.fold Code.countStep {}
        guard (uses.contains x && !captures.any (uses.contains ·.x) && !s.moved.any uses.contains)
        guard (borrowedOnly ctx x body)
        let formals := Decl.Param.plain (x, t) :: args
        let y := first + (← get).extra.size
        let fn ← worker formals d.ret body d.retHead
        return .let x t false e (.let y result false (.pap fn "" formals.length [.of x]) (.ret (.of y)))
      guard (Fuse.totalExpr ctx.prims e)
      let next := { s with known := s.known.insert x }
      let next := if e matches .lit _ then { next with residual := fun c => s.residual (.let x t ct e c) }
                  else { next with moved := x :: s.moved }
      return .let x t ct e (← tail next)
    | _ => catchall% failure) { known := .ofList (captures.map (·.x)) } d.body
  worker captures result init .anonymous

public def prepare (ix : PassCache.Facts.Index) (p : Program) : Program := Id.run do
  let candidates := p.decls.filter fun d => (d.ret.key.elem? matches some (.arrow ..)) && d.body.any (fun
    | .let _ _ _ (.pap ..) _ => true
    | _ => catchall% false)
  if candidates.isEmpty then return p
  let decls := p.declMap
  let ix := ix.forDecls p.decls
  let prims := Fuse.totalPrims p.exts ix.total
  let total := Fuse.totals prims decls fun d => d.hasAssumptions || ix.declMayDiverge d
  let maps := HashSet.ofList (candidates.filterMap fun d => if total.contains d.name then some d.name else none)
  if maps.isEmpty then return p
  let ctx : Context := { decls, prims, maps }
  let mut st : Build := { used := Fresh.used p }
  let mut entries : HashMap (Lean.Name × Nat) (Option Lean.Name) := {}
  let mut out := #[]
  for d in p.decls do
    let mut calls : HashMap Var Expr := {}
    for node in d.body.nodes do
      let .let x t false (.pap f _ n ys) _ := node | continue
      let some target := decls[f]? | continue
      if ys.isEmpty || ys.length ≥ n || target.formals.length != n || !target.voids.isEmpty ||
          target.hasModes || target.hasAssumptions || ix.noinline f || ys.any (·.cast.isSome) then continue
      unless t.key == Ty.Lean.arrows ((target.formals.drop ys.length).map (·.tl.key)) target.ret.key do continue
      let key := (f, ys.length)
      unless entries.contains key do
        let ty := Place.LTy.fn ((target.formals.drop ys.length).map (·.tl.ty)) target.ret.ty
        match (build ctx target ys.length { key := t.key, ty, lay := .obj }).run st with
        | none => entries := entries.insert key none
        | some (entry, next) =>
          st := next
          entries := entries.insert key (some entry)
      if let some entry := entries[key]?.join then calls := calls.insert x (.call entry ys)
    out := out.push (if calls.isEmpty then d else { d with body := d.body.rewriteLets fun x _ => calls[x]? })
  return p.withDecls (out ++ st.extra).toList

end Hpl.Unbox.Capture

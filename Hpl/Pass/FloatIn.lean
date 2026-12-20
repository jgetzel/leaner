module

public import Hpl.Pass.PassM
public import Hpl.Pass.Sink
import Hpl.Front.IRUtil
import Hpl.Pass.Late
import Hpl.Pass.LayoutEnv
import Hpl.Spec.Fuse

public section

namespace Hpl.FloatIn

open Std (HashMap HashSet)
open Sink (M)

structure Cx where
  consts : List Lean.Name
  scalars : HashSet Var := {}
  tp : HashSet Lean.Name
  exts : HashMap Lean.Name ExtFn
  silent : HashSet Lean.Name
  reads : HashSet Var := {}

def floatable (cx : Cx) (ty : Place.TL) (e : Expr) : Option (List Var) :=
  if Sink.sinkable cx.consts ty e then some [] else
  if !(Expr.vars e).all cx.scalars.contains then none else match e with
    | .call g xs => if cx.silent.contains g then some (xs.map (·.var)) else none
    | _ => if Late.silentExpr cx.tp cx.exts e then some (Expr.vars e) else none

def scalarsIn (s : HashSet Var) (c : Code) : HashSet Var := c.fold (fun s c => match c with
  | .let x t .. => if Ty.isScalar t then s.insert x else s
  | .jp _ ps .. => ps.foldl (fun s (p, t) => if Ty.isScalar t then s.insert p else s) s
  | .cases .. | .inc .. | .dec .. | .jmp .. | .ret _ | .unreachable => s) s

def code (cx : Cx) : Code → M Code :=
  let step := Sink.float .past (Sink.reaches .past false) (fun _ _ => true) (floatable cx) cx.reads.contains
  Sink.walk fun x ty ct e k =>
    match e with
    | .conv c y =>
      if !cx.scalars.contains y.var && (c.kind ty.key matches .box | .unbox) && Ty.leg {} c.slot c.held == .scalar then
        Sink.floatOne .past [y.var] x ty ct e k
      else step x ty ct e k
    | _ => step x ty ct e k

def program (p : Program) (div : Decl → Bool) (total : Lean.Name → Bool) : Program :=
  let decls : HashMap Lean.Name Decl := p.declMap
  let exts : HashMap Lean.Name ExtFn := p.extMap
  let tp := Fuse.totalPrims p.exts total
  let cx : Cx := { consts := (p.exts.filter (·.kind matches .const ..)).map (·.name), tp, exts, silent := Late.silents tp exts decls div }
  (p.mapDecls fun d =>
      let scalars := scalarsIn (d.params.foldl (fun s (x, t) => if Ty.isScalar t then s.insert x else s) {}) d.body
      { d with body := (code { cx with scalars, reads := HashSet.ofList (Layout.readsC d.body) } d.body).run' (Decl.firstVar d) })

end Hpl.FloatIn

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def floatin : Pass Unit Unit phU phU where
  name := "floatin"
  Params := PassCache.Facts.Index
  params c _ := c.facts.index
  enabled c := !c.flags.off .sink && !c.flags.off .floatin
  finish := .snapS
  run ix _ p := do return (.out (FloatIn.program p ix.declMayDiverge ix.total), ())

end Hpl.Pipeline.Passes

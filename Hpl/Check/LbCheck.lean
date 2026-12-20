module

public import Hpl.Front.IR
import Hpl.Front.IRUtil
import Hpl.Front.PrimSym
import Gear.Graph
open Gear

public section

namespace Hpl.LbCheck

private def isLbTy : Ty → Bool
  | .struct n .. => n == .lb
  | _ => false

private def producer : LbOp → Bool
  | .new | .snoc | .link => true
  | .done | .fin | .hole => false

private def takesBuilder : LbOp → Bool
  | .snoc | .done | .link | .fin => true
  | .new | .hole => false

private inductive Bind where
  | param (i : Nat)
  | jparam (j : JoinId) (i : Nat)
  | expr (e : Expr)
  deriving Inhabited

private def binds (d : Decl) : List (Var × Bind) :=
  d.params.zipIdx.map (fun ((x, _), i) => (x, Bind.param i)) ++ (Code.nodes d.body).flatMap fun
    | .let x _ _ e _ => [(x, .expr e)]
    | .jp j ps _ _ _ => ps.zipIdx.map fun ((x, _), i) => (x, Bind.jparam j i)
    | .jmp .. | .cases .. | .ret .. | .unreachable .. | .inc .. | .dec .. => []

private abbrev Binds := Std.HashMap Var (Var × Bind)

private def bindOf (bs : Binds) (x : Var) : Option Bind := bs[x]?.map Prod.snd

private inductive Use where
  | call (g : Lean.Name) (args : List Var)
  | jmp (j : JoinId) (args : List Var)
  | ret (x : Var)
  | pap (g : Lean.Name)
  | lb (o : LbOp) (args : List Var)

private def uses (c : Code) : List Use :=
  (Code.nodes c).flatMap fun
    | .let _ _ _ (.call g ys) _ => [Use.call g (ys.map (·.var))]
    | .let _ _ _ (.prim g ys) _ => [Use.call g (ys.map (·.var))]
    | .let _ _ _ (.op (.lb o) ys) _ => [Use.lb o (ys.map (·.var))]
    | .let _ _ _ (.pap g _ _ _) _ => [Use.pap g]
    | .jmp j ys => [Use.jmp j (ys.map (·.var))]
    | .ret x => [Use.ret x]
    | .jp .. | .cases .. | .unreachable .. | .inc .. | .dec .. | .let _ _ _ (.lit ..) _ | .let _ _ _ (.var ..) _ | .let _ _ _ (.ctor ..) _ | .let _ _ _ (.proj ..) _ | .let _ _ _ (.conv ..) _ | .let _ _ _ (.ap ..) _ | .let _ _ _ (.arith ..) _ | .let _ _ _ (.natCmp ..) _ | .let _ _ _ (.mk ..) _ | .let _ _ _ (.field ..) _ | .let _ _ _ (.vmk ..) _ | .let _ _ _ (.vfield ..) _ | .let _ _ _ (.op ..) _ | .let _ _ _ (.reset ..) _ | .let _ _ _ (.reuse ..) _ | .let _ _ _ (.wide ..) _ => []

private structure Info where
  decl : Decl
  bs : Binds
  us : List Use

private inductive Site where
  | param (f : Lean.Name) (i : Nat)
  | join (f : Lean.Name) (j : JoinId) (i : Nat)
  | result (f : Lean.Name)
  | builder
  | other
  deriving BEq, Hashable, ReflBEq, LawfulBEq

private abbrev Tr := Std.HashSet Site

private def top (p : Program) : Tr := Id.run do
  let mut cand : Tr := {.builder}
  for d in p.decls do
    if isLbTy d.ret then cand := cand.insert (.result d.name)
    for p in d.formals, i in [:d.formals.length] do
      if isLbTy p.tl then cand := cand.insert (.param d.name i)
    for (j, ps) in d.body.joins do
      for (_, t) in ps, i in [:ps.length] do
        if isLbTy t then cand := cand.insert (.join d.name j i)
  return cand

private def source (f : Lean.Name) (bs : Binds) (x : Var) : Site :=
  match bindOf bs x with
  | some (.param i) => .param f i
  | some (.jparam j i) => .join f j i
  | some (.expr (.prim g _)) | some (.expr (.call g _)) => .result g
  | some (.expr (.op (.lb o) _)) => if producer o then .builder else .other
  | none | some (.expr (.lit ..)) | some (.expr (.var ..)) | some (.expr (.ctor ..)) | some (.expr (.proj ..)) | some (.expr (.conv ..)) | some (.expr (.pap ..)) | some (.expr (.ap ..)) | some (.expr (.arith ..)) | some (.expr (.natCmp ..)) | some (.expr (.mk ..)) | some (.expr (.field ..)) | some (.expr (.vmk ..)) | some (.expr (.vfield ..)) | some (.expr (.op ..)) | some (.expr (.reset ..)) | some (.expr (.reuse ..)) | some (.expr (.wide ..)) => .other

private def isBuilder (tr : Tr) (f : Lean.Name) (bs : Binds) (x : Var) : Bool :=
  tr.contains (source f bs x)

private def solve (info : List Info) (cand : Tr) : Tr := Id.run do
  if cand.size == 1 then return cand
  let mut deps : Graph Site := cand.fold (fun m k => m.insert k []) {}
  let mut paps : Std.HashSet Lean.Name := {}
  for ⟨d, bs, us⟩ in info do
    let add (m : Graph Site) (to : Site) (x : Var) :=
      m.alter to fun xs => xs.map (source d.name bs x :: ·)
    for u in us do
      match u with
      | .call g ys =>
        for y in ys, i in [:ys.length] do deps := add deps (.param g i) y
      | .jmp j ys =>
        for y in ys, i in [:ys.length] do deps := add deps (.join d.name j i) y
      | .ret x => deps := add deps (.result d.name) x
      | .pap g => paps := paps.insert g
      | .lb .. => pure ()
  return Graph.greatestClosed <| deps.filter fun k _ => match k with
    | .param f _ => !paps.contains f
    | _ => true

private def isCell (bs : Binds) (c : Var) : Bool :=
  let hole (y : Var) : Bool := match bindOf bs y with
    | some (.expr (.op (.lb .hole) [])) => true
    | _ => false
  match bindOf bs c with
  | some (.expr (.ctor _ _ _ _ fs)) | some (.expr (.reuse _ _ _ _ _ _ fs)) => fs.any (hole ·.2)
  | none | some (.param ..) | some (.jparam ..) | some (.expr (.lit ..)) | some (.expr (.var ..)) | some (.expr (.call ..)) | some (.expr (.prim ..)) | some (.expr (.proj ..)) | some (.expr (.conv ..)) | some (.expr (.pap ..)) | some (.expr (.ap ..)) | some (.expr (.arith ..)) | some (.expr (.natCmp ..)) | some (.expr (.mk ..)) | some (.expr (.field ..)) | some (.expr (.vmk ..)) | some (.expr (.vfield ..)) | some (.expr (.op ..)) | some (.expr (.reset ..)) | some (.expr (.wide ..)) => false

private def bindWhy (bs : Binds) (x : Var) : String :=
  match bindOf bs x with
  | some (.param i) => s!"parameter {i}, which some call passes a non-builder (or a pap makes a closure of the function)"
  | some (.jparam j i) => s!"parameter {i} of join point {j}, which some jump passes a non-builder"
  | some (.expr (.call g _)) | some (.expr (.prim g _)) => s!"the result of {g}, not a builder on every return"
  | some (.expr (.op (.lb o) _)) => s!"the result of {o.sig.name}, not a builder on every return"
  | some (.expr (.op (.clo o@(.call _)) _)) => s!"the result of {o.ext.name}, not a builder on every return"
  | some (.expr (.ctor ..)) | some (.expr (.reuse ..)) => "a constructor"
  | some (.expr (.lit _)) => "a literal"
  | some (.expr (.var ..)) | some (.expr (.proj ..)) | some (.expr (.conv ..)) | some (.expr (.pap ..)) | some (.expr (.ap ..)) | some (.expr (.arith ..)) | some (.expr (.natCmp ..)) | some (.expr (.mk ..)) | some (.expr (.field ..)) | some (.expr (.vmk ..)) | some (.expr (.vfield ..)) | some (.expr (.op ..)) | some (.expr (.reset ..)) | some (.expr (.wide ..)) => catchall% "another expression"
  | none => "bound more than once in the function (or not at all)"

private def cellWhy (bs : Binds) (c : Var) : String :=
  match bindOf bs c with
  | some (.expr (.ctor ..)) | some (.expr (.reuse ..)) => s!"a constructor with no field bound by {LbOp.hole.sig.name} in this function"
  | none | some (.param ..) | some (.jparam ..) | some (.expr (.lit ..)) | some (.expr (.var ..)) | some (.expr (.call ..)) | some (.expr (.prim ..)) | some (.expr (.proj ..)) | some (.expr (.conv ..)) | some (.expr (.pap ..)) | some (.expr (.ap ..)) | some (.expr (.arith ..)) | some (.expr (.natCmp ..)) | some (.expr (.mk ..)) | some (.expr (.field ..)) | some (.expr (.vmk ..)) | some (.expr (.vfield ..)) | some (.expr (.op ..)) | some (.expr (.reset ..)) | some (.expr (.wide ..)) => s!"{bindWhy bs c}, not a constructor"

private def declWhy (tr : Tr) (d : Decl) (bs : Binds) (us : List Use) : List String :=
  us.flatMap fun
    | .lb o ys =>
      let f := o.sig.name
      if !takesBuilder o then [] else
      let b := match ys[0]? with
        | some x => if isBuilder tr d.name bs x then [] else [s!"{f}: builder x_{x} is {bindWhy bs x}"]
        | none => [s!"{f}: no builder argument"]
      let c := if o != .link then [] else match ys[1]? with
        | some x => if isCell bs x then [] else [s!"{f}: cell x_{x} is {cellWhy bs x}"]
        | none => [s!"{f}: no cell argument"]
      b ++ c
    | _ => []

private def isHole (bs : Binds) (x : Var) : Bool :=
  match bindOf bs x with
  | some (.expr (.op (.lb .hole) [])) => true
  | _ => false

private def exprReads (cand : Tr) : Expr → List (Var × Char)
  | .prim f ys => ys.zipIdx.map fun (y, i) => (y.var, if cand.contains (.param f i) then 'b' else 'n')
  | .op (.lb o) ys =>
    if takesBuilder o then ys.zipIdx.map fun (y, i) => (y.var, if i == 0 then 'b' else if i == 1 && o == .link then 'c' else 'n')
    else ys.map (·.var, 'n')
  | .call g ys => ys.zipIdx.map fun (y, i) => (y.var, if cand.contains (.param g i) then 'b' else 'n')
  | .ctor _ _ _ _ fs => fs.map fun (_, y) => (y.var, 'h')
  | .reuse w _ _ _ _ _ fs => (w.var, 'n') :: fs.map fun (_, y) => (y.var, 'h')
  | .lit _ => []
  | .var x | .proj _ x | .field _ x | .vfield _ _ x => [(x.var, 'n')]
  | .conv c x => (x :: c.reuse?.toList).map (·.var, 'n')
  | .pap _ _ _ xs | .mk xs | .vmk _ xs | .op _ xs | .wide _ xs => xs.map (·.var, 'n')
  | .ap f xs => (f :: xs).map (·.var, 'n')
  | .arith _ x y | .natCmp _ x y _ => [(x.var, 'n'), (y.var, 'n')]
  | .reset _ x mv => (x.var, 'n') :: mv.map ((·.2.var, 'n'))

private def confineWhy (tr cand : Tr) (d : Decl) (bs : Binds) : List String :=
  let lv : Std.HashSet Var := d.foldBinders (fun s x t => if isLbTy t then s.insert x else s) {}
  if lv.isEmpty && !bs.any (fun x _ => isBuilder tr d.name bs x || isHole bs x) then [] else
  let kind (x : Var) : Option String :=
    if isBuilder tr d.name bs x || lv.contains x then some "builder" else if isHole bs x then some "hole"
    else if isCell bs x then some "cell" else none
  let bad (x : Var) (pos : Char) (what : String) : List String :=
    match kind x with
    | some "builder" => if pos == 'b' then [] else [s!"builder x_{x} is read by {what}"]
    | some "hole" => if pos == 'h' then [] else [s!"hole x_{x} is read by {what}"]
    | some k => if pos == 'c' then [] else [s!"{k} x_{x} (a constructor with a hole) is read by {what}"]
    | none => []
  (Code.nodes d.body).flatMap fun
    | .let _ _ _ e _ =>
      let what := match e with
        | .prim f _ | .call f _ => s!"{f}"
        | .op (.lb o) _ => s!"{o.sig.name}"
        | .op (.clo o@(.call _)) _ => s!"{o.ext.name}"
        | .proj .. => "a proj" | .ctor .. | .reuse .. => "a constructor field" | .pap .. => "a closure" | .ap .. => "a closure application"
        | .var _ => "an alias" | .lit .. | .conv .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .wide .. => catchall% "an expression"
      (exprReads cand e).flatMap fun (x, pos) => bad x pos what
    | .jmp j ys => ys.zipIdx.flatMap fun (y, i) =>
      bad y (if cand.contains (.join d.name j i) then 'b' else 'n') s!"jump {j}"
    | .ret x => bad x (if cand.contains (.result d.name) then 'b' else 'n') "ret"
    | .cases x _ _ => bad x 'n' "cases"
    | .jp .. | .unreachable .. | .inc .. | .dec .. => []

def program (p : Program) : Array (Lean.Name × String) :=
  let info : List Info := p.decls.map fun d => ⟨d, (NameIndex.build Prod.fst (binds d)).unique, uses d.body⟩
  let cand := top p
  let tr := solve info cand
  info.foldl (init := #[]) fun acc ⟨d, bs, us⟩ =>
    (declWhy tr d bs us ++ confineWhy tr cand d bs).foldl (fun acc m => acc.push (d.name, m)) acc

def ok (p : Program) : Bool := (program p).isEmpty

def users (p : Program) : Nat :=
  p.decls.countP fun d => d.body.any fun | .let _ _ _ (.op (.lb _) _) _ => true | _ => false

end Hpl.LbCheck

module

public import Hpl.Sem.Interp
public import Hpl.Spec.Pipeline
import Hpl.Front.IRUtil
import Hpl.Front.ExprView

import Hpl.Front.Par
import Hpl.Front.WalkP
import Hpl.Pass.Facts

public section

open Lean Meta

namespace Hpl.Oracle
open Interp

def plantCode (c : Code) : Option Code := c.rewriteFirst? fun
  | .inc _ _ k => some k
  | .let x t _ (.lit (.int ty n)) k => some (.let x t false (.lit (.int ty ((n + 1) % 2 ^ (8 * ty.bytes)))) k)
  | .let x t _ (.lit (.nat n)) k => some (.let x t false (.lit (.nat (n + 1))) k)
  | .let x t _ (.lit (.bool b)) k => some (.let x t false (.lit (.bool !b)) k)
  | _ => catchall% none

def plantDecCode (c : Code) : Option Code := c.rewriteFirst? fun
  | .dec x k => some (.dec x (.dec x k))
  | _ => none

def dropDecBefore (p y : Var) (seen : Bool) (c : Code) : Option Code :=
  Code.walkP (fun seen _ fc => match fc with
    | .dec z (k, fk) => if z == p then (if seen then some k else none) else (fk seen).map (.dec z ·)
    | .inc z n (_, fk) => if z == y then none else (fk seen).map (.inc z n ·)
    | .let z t ct e (_, fk) =>
      let xs := Expr.vars e
      if xs.contains p && (seen || xs.contains y) then none else (fk (seen || xs.contains y)).map (.let z t ct e ·)
    | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable => none) seen c

def decBeforeRead (p y : Var) (c : Code) : Option Code :=
  Code.walkP (ρ := Unit) (fun _ c fc => match fc with
    | .let z t ct e (k, fk) =>
      let xs := Expr.vars e
      if xs.contains y then (if xs.contains p then none else some (.dec p (.let z t ct e k))) else (fk ()).map (.let z t ct e ·)
    | .inc z n (_, fk) => if z == y then none else (fk ()).map (.inc z n ·)
    | .dec z (_, fk) => if z == y then none else (fk ()).map (.dec z ·)
    | .jmp _ xs => if xs.any (·.var == y) && !xs.any (·.var == p) then some (.dec p c) else none
    | .cases x _ _ => if x.var == y then some (.dec p c) else none
    | .jp .. | .ret _ | .unreachable => none) () c

def hasDec (p : Var) (c : Code) : Bool := c.any fun
  | .dec z _ => z == p
  | _ => false

def plantBorrowCode (body : Code) (c : Code) : Option Code := c.rewriteFirst? fun
  | .let y t ct e k =>
    let parent := match e with
      | .proj (.obj _) p | .field _ p | .vfield _ _ p => if hasDec p.var body then some p.var else none
      | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .vmk .. | .op .. | .reset .. | .reuse .. | .wide .. | .proj .. => none
    (parent.bind fun p => decBeforeRead p y ((dropDecBefore p y false k).getD k)).map (.let y t ct e ·)
  | _ => none

def plantFact (d : Decl) : Decl :=
  match d.formals.find? fun p => p.tl.lay == .obj && p.bound.isNone with
  | some { x, .. } =>
    let v := Decl.firstVar d
    { d with body := .let v (.natWord .usize) false (.natSmall .usize (.of x)) d.body }
  | none => d

def factVars (c : Code) (writes : Decl.Writes) : List Var × List Var × Decl.Writes × List Var :=
  let (a, b, s, d) := c.fold (fun (a, b, s, d) n => match n with
    | .let x _ _ (.reset ..) _ => (a, b.push x, s, d)
    | .let x _ _ (.conv cv _) _ => if cv.reuse?.isSome then (a, b.push x, s, d) else (a, b, s, d)
    | .let x _ _ e@(.op (.arr .push _) (y :: _)) _ => (a, b, s.add x e y.var (.guarded true), d)
    | .cases x .. => (a, b, s, d.push x.var)
    | .dec x _ => (a.push x, b, s, d)
    | _ => catchall% (a, b, s, d)) ((#[] : Array Var), (#[] : Array Var), writes, (#[] : Array Var))
  (a.toList, b.toList, s, d.toList)

def plantFacts (tbl : Option String) (d : Decl) : Decl :=
  let on (t : String) := tbl.all (· == t)
  let (decs, rs, writes, cs) := factVars d.body d.writes
  let d := if !on "shapes" then d else
    let targets := Std.HashSet.ofList (cs ++ decs)
    d.mapTL fun x t =>
      if targets.contains x then t.withObject (some (.slots 7 (t.facts.object.bind (·.dropKey)))) else t
  { d with
    releases := if on "frees" then decs.foldl (fun r x => if r.isExclusive x then r else r.addExclusive x none) d.releases else d.releases
    resets := if on "resets" then d.resets ++ rs else d.resets
    formals := if on "assumed" then d.formals.map fun p => { p with assumed := p.assumed || p.tl.lay == .obj } else d.formals
    writes := if on "nocap" then writes else d.writes
    once := if on "once" then true else d.once }

def plantLoop (d : Decl) : Decl :=
  let r := d.firstVar
  Check.prune { d with body := .let r d.ret false (.call d.name (d.formals.map (.of ·.x))) (.ret (.of r)) }

def strideDrop : Expr → Expr
  | e@(.op (.arr op el@(.struct n r)) xs) => if el.strided && !r.fields.isEmpty then .op (.arr op (.struct n { r with fields := r.fields.dropLast })) xs else e
  | e => e

def plantStrideCode (c : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => Code.let x t ct (strideDrop e) k }) () c

def plantStride (d : Decl) : Decl := { d with body := plantStrideCode d.body }

def plantHint (d : Decl) : Decl :=
  let mark (t : Place.TL) := match t.hint with
    | some h => t.annotate (.inferred h)
    | none => t
  { d.mapTL (fun _ => mark) with ret := mark d.ret }

def plantBody (f : Code → Option Code) (d : Decl) : Decl :=
  match f d.body with
  | some b => { d with body := b }
  | none => d

def isMain (p : Program) (d : Decl) : Bool := p.entry? == some d.name

def live (p : Program) : Std.HashSet Lean.Name := Id.run do
  let calls : Std.HashMap Lean.Name (List Lean.Name) := p.decls.foldl (init := {}) fun m d =>
    m.insert d.name (d.body.collect fun | .let _ _ _ e _ => e.refs.map (·.2) | _ => catchall% [])
  let mut seen : Std.HashSet Lean.Name := {}
  let mut todo := (p.decls.filter fun d => !d.internal || p.entry? == some d.name).map (·.name)
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    todo := (calls.getD n []) ++ todo
  return seen

def plantDecls (keep : Decl → Bool) (f : Decl → Decl) (p : Program) : Program :=
  let l := live p
  p.mapDecls fun d => if keep d && l.contains d.name then f d else d

def planters : List (String × (Program → Program)) :=
  [("loop", fun p => plantDecls (!isMain p ·) plantLoop p), ("stride", plantDecls (fun _ => true) plantStride),
   ("dec", fun p => plantDecls (!isMain p ·) (plantBody plantDecCode) p),
   ("borrow", fun p => plantDecls (!isMain p ·) (fun d => plantBody (plantBorrowCode d.body) d) p),
   ("fact", fun p => plantDecls (!isMain p ·) plantFact p),
   ("job", plantDecls (fun d => (Par.job? d).isSome) (plantBody plantCode)),
   ("hint", plantDecls (fun _ => true) plantHint)]

def plantAt (spec : Option String) (s : Pipeline.Snap) : Program :=
  let p := s.prog
  match spec.map (·.splitOn ":") with
  | some [n] =>
    if n != s.name then p
    else if s.phase.facts then plantDecls (!isMain p ·) (plantFacts none) p
    else plantDecls (!isMain p ·) (plantBody plantCode) p
  | some [n, k] =>
    if n != s.name then p
    else if s.phase.facts then plantDecls (!isMain p ·) (plantFacts (some k)) p
    else ((planters.lookup k).getD id) p
  | _ => p

end Hpl.Oracle

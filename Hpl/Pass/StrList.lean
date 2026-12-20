module

import Hpl.Front.CodeKit
public import Hpl.Pass.PassM
import Hpl.Pass.Fuse.Emit
import Hpl.Pass.Fuse.List
import Hpl.Spec.Fuse
public import Hpl.Front.Codec
open Gear

public section

namespace Hpl.StrList
open Std (HashMap HashSet)

private def sizeP : Lean.Name := `String.utf8ByteSize
private def getP : Lean.Name := `String.Pos.Raw.get'
private def nextP : Lean.Name := `String.Pos.Raw.next'
private def ltP : Lean.Name := `Nat.decLt
private def toListP : Lean.Name := `String.toList

private def introduced : List Lean.Name := [sizeP, getP, nextP, ltP]

private def rewrite (self self' : Lean.Name) (pP : Nat) (xs c i' : Var) (code : Code) : Code :=
  Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e with
    | .proj (.obj 0) y => if y.var == xs then .let x t false (Expr.box .u32 (Operand.of c)) k else .let x t ct e k
    | .proj (.obj 1) y => if y.var == xs then k else .let x t ct e k
    | .call g ys => if g == self then .let x t false (.call self' (ys.take pP ++ [Operand.of xs, Operand.of i'] ++ ys.drop (pP + 1))) k
        else .let x t ct e k
    | .proj _ _ | .lit .. | .var .. | .prim .. | .ctor .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => .let x t ct e k }) () code

private def loop (d : Decl) (cons : Fuse.Cons) (pP : Nat) (name : Lean.Name) : Option Decl := do
  let (xs, _) ← d.params[pP]?
  let top := d.firstVar
  let (i, sz, lt, er, c, i') := (top, top + 1, top + 2, top + 3, top + 4, top + 5)
  let body := Code.let sz Place.TL.nat false (.prim sizeP [Operand.of xs]) <| .let lt (.cmp) false (.prim ltP [Operand.of i, Operand.of sz]) <| .cases (Operand.of lt)
    [(0, cons.fin), (1, .let er (.erased) false (.lit .erased) <| .let c (.u32) false (.prim getP [Operand.of xs, Operand.of i, Operand.of er]) <| .let i' Place.TL.nat false (.prim nextP [Operand.of xs, Operand.of i, Operand.of er])
      (rewrite d.name name pP xs c i' cons.step))] none
  let formals := d.formals.take pP ++ [{ x := xs, tl := .string, borrowed := true }, { x := i, tl := .nat }] ++ d.formals.drop (pP + 1)
  guard (!formals.any fun p => p.tl.facts.inPlace.any (·.2 == xs))
  let bound := body.foldBinders (fun s x _ => s.insert x) (HashSet.ofList (formals.map (·.x)))
  let keep (x : Var) := x != xs && bound.contains x
  return { d with
    name, made := (d.name, .strList) :: d.made, formals, body, voids := [],
    shapes := d.shapes.filter (keep ·.1), writes := {},
    releases := d.releases.keep keep, resets := d.resets.filter keep }

private structure St where
  decls : HashMap Lean.Name Decl
  used : HashSet Lean.Name
  made : HashMap (Lean.Name × Nat) (Option Lean.Name) := {}
  added : Array Decl := #[]
  log : Array String := #[]
  next : Var := 0
  drop : HashSet Var := {}

private abbrev M := StateM St

private def loopOf (tp tot : HashSet Lean.Name) (g : Lean.Name) (pP : Nat) : M (Option Lean.Name) := do
  let s ← get
  if let some r := s.made[(g, pP)]? then return r
  let some d := s.decls[g]? | return none
  let r : Option Decl := match Fuse.listCons? tp tot true d pP with
    | .ok c => loop d c pP (Fresh.pick s.used (Made.strList.name g))
    | .error _ => none
  match r with
  | some nd => modify fun s => { s with made := s.made.insert (g, pP) (some nd.name), used := s.used.insert nd.name, added := s.added.push nd }
  | none => modify fun s => { s with made := s.made.insert (g, pP) none }
  return r.map (·.name)

private def calls (tl : Lean.Name → Bool) (tp tot : HashSet Lean.Name) (caller : Lean.Name) (defs : HashMap Var Expr) (uses : HashMap Var Nat) (c : Code) : M Code :=
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => do
    let hit : Option (Var × Operand × Lean.Name × Nat) ← match e with
      | .call g ys => ys.zipIdx.foldlM (init := none) fun h (l, pP) => do
          if h.isSome then return h
          if uses.getD l.var 0 != 1 then return none
          let decls := (← get).decls
          let source := match defs[l.var]? with
            | some (.prim f [s]) => some (f, s)
            | some (.call f [s]) => some ((decls[f]?.bind (·.madeAs .lib)).getD f, s)
            | _ => catchall% none
          let some (f, s) := source | return none
          if tl f then return (← loopOf tp tot g pP).map fun g' => (l.var, s, g', pP) else return none
      | _ => pure none
    let k' ← k
    match hit, e with
    | some (l, s, g', pP), .call g ys =>
      let z := (← get).next
      let msg := s!"strlist\t{caller}\tx_{l}\t{toListP}\t{g}\tfused\t{g'}"
      modify fun (st : St) => { st with next := z + 1, drop := st.drop.insert l, log := st.log.push msg }
      return .let z Place.TL.nat false (.lit (.nat 0)) (.let x t false (.call g' (ys.take pP ++ [s, Operand.of z] ++ ys.drop (pP + 1))) k')
    | _, _ => return .let x t ct e k' }) () c

def program (ix : PassCache.Facts.Index) (p : Program) (exts : List ExtFn) (csimps : List (Lean.Name × Lean.Name) := []) : Program × Array String :=
  let div := ix.declMayDiverge
  let total := ix.total
  let tl (f : Lean.Name) : Bool := f == toListP || csimps.contains (toListP, f)
  let tp := Fuse.totalPrims (p.addExtDefaults exts).exts total
  let decls := p.declMap
  let tot := Fuse.totals tp decls div
  let (ds, st) := (p.decls.mapM fun d => do
      modify fun s => { s with next := d.firstVar, drop := {} }
      let (defs, uses) := d.body.defUses .defaultFirst
      let b ← calls tl tp tot d.name defs uses d.body
      let drop := (← get).drop
      return if drop.isEmpty then d else { d with body := Code.dropLets (fun x _ => drop.contains x) b } : M (List Decl)).run { decls, used := Fresh.used p }
  if st.added.isEmpty then (p, #[])
  else ((p.withDecls (ds ++ st.added.toList)).addExtDefaults (exts.filter fun e => introduced.contains e.name), st.log)

end Hpl.StrList

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def strlist : Pass Unit Unit {} {} where
  name := "strlist"
  Params := List ExtFn × List (Name × Name) × PassCache.Facts.Index
  params c _ := (c.pre.fexts, c.pre.csimps, c.facts.index)
  enabled c := !c.flags.off .strlist && !c.flags.off .fuse
  finish := .snapS
  run := fun (fexts, csimps, ix) _ p => do return (.out (← logged (StrList.program ix p fexts csimps)), ())

end Hpl.Pipeline.Passes

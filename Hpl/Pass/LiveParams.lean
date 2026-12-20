module

public import Hpl.Front.IR.Decl
import Hpl.Pass.Facts
import Std.Data.DHashMap.Basic

public section

namespace Hpl.LiveParams

open Std (HashMap HashSet)
open Gear (Graph)

private abbrev Params := List (Var × Place.TL)
private abbrev Joins := HashMap JoinId Params

private def scope : Code.Scope Joins where
  jpBody js j ps _ := js.insert j ps
  jpK js j ps _ := js.insert j ps

private structure Demand where
  deps : Graph Var := {}
  roots : List Var := []

private def Demand.args (s : Demand) (ps : Params) (xs : List Operand) : Option Demand := do
  guard (ps.length == xs.length)
  return { s with deps := (ps.zip xs).foldl (fun g ((p, _), x) => g.insert p (x.var :: g.getD p [])) s.deps }

private def Demand.facts (s : Demand) (t : Place.TL) : Demand :=
  { s with roots := t.facts.inPlace.map Prod.snd ++ s.roots }

private def Demand.contract (s : Demand) (ps : Params) (jc : JpContract) : Option Demand := do
  let roots := jc.smalls ++ jc.free.map (·.1) ++ s.roots
  if jc.params.isEmpty then return { s with roots }
  guard (ps.length == jc.params.length)
  let roots := (ps.zip jc.params).foldl (init := roots) fun roots ((x, _), n, src) =>
    let roots := if n > 0 then x :: roots else roots
    match src with
    | .lent xs => xs ++ roots
    | .own | .call | .imm => roots
  return { s with roots }

def single (alts : List (Nat × Code)) (d : Option Code) : Option Code :=
  match alts, d with
  | [(_, k)], none | [], some k => some k
  | _, _ => none

private def demand (dead : Var → Expr → Bool) (closed : HashSet Var) (self : Option (Lean.Name × Params))
    (d : Decl) : Option (HashSet Var × Graph Var) := do
  let visit (js : Joins) (c : Code) : StateT Demand Option Bool := fun s => do
    let s ← match c with
      | .let x t _ e _ =>
        let s := s.facts t
        match self, e with
        | some (f, ps), .call g xs => if f == g then s.args ps xs else some { s with roots := e.vars ++ s.roots }
        | _, _ => some (if dead x e then { s with deps := s.deps.insert x e.vars } else { s with roots := e.vars ++ s.roots })
      | .jp _ ps jc _ _ => (ps.foldl (fun s p => s.facts p.2) s).contract ps jc
      | .jmp j xs => s.args (← js[j]?) xs
      | .cases x alts d =>
        some (if closed.contains x.var && (single alts d).isSome then s else { s with roots := x.var :: s.roots })
      | .ret x => some { s with roots := x.var :: s.roots }
      | .inc x _ _ | .dec x _ => some { s with roots := x :: s.roots }
      | .unreachable => some s
    return (true, s)
  let (_, s) ← (Code.visitM { scope, pre := visit } {} d.body).run {}
  let s := d.formals.foldl (fun s p => s.facts p.tl) (s.facts d.ret)
  return (Graph.reach s.deps s.roots, s.deps)

def live? (d : Decl) : Option (HashSet Var) :=
  (demand (fun _ _ => false) {} (some (d.name, d.params)) d).map Prod.fst

private structure Selection (target : Option JoinId) (n : Nat) where
  mask : List Bool
  size : mask.length = n

private def select {α : Type} (target : Option JoinId) (xs : List α) (keep : α → Bool) : Selection target xs.length :=
  ⟨xs.map keep, List.length_map keep⟩

private def Selection.pick {α : Type} {target : Option JoinId} (xs : List α) (s : Selection target xs.length) : List α :=
  (s.mask.zip xs).filterMap fun (b, a) => if b then some a else none

private def Selection.pick? {α : Type} {target : Option JoinId} {n : Nat} (s : Selection target n) (xs : List α) : Option (List α) :=
  if h : n = xs.length then some (pick xs (h ▸ s)) else none

private abbrev Plan (target : Option JoinId) := Σ n, Selection target n

private def jump (j : JoinId) (s : Plan (some j)) (xs : List Operand) : Option Code :=
  Code.jmp j <$> s.2.pick? xs

private def rewrite (live : HashSet Var) (deps : Graph Var) (self : Option (Lean.Name × Plan none))
    (c : Code) : Option Code :=
  Code.walkM (ρ := Std.DHashMap JoinId (fun j => Plan (some j))) (fun js _ fc => do
    match fc with
    | .let x t ct e k =>
      if !live.contains x && deps.contains x then k js else
      let e ← match self, e with
        | some (f, plan), .call g xs => if f == g then Expr.call g <$> plan.2.pick? xs else pure e
        | _, _ => pure e
      return .let x t ct e (← k js)
    | .jp j ps jc b k =>
      let plan := select (some j) ps (live.contains ·.1)
      let params ← if jc.params.isEmpty then some [] else plan.pick? jc.params
      let js := js.insert j ⟨ps.length, plan⟩
      return .jp j (plan.pick ps) { jc with params } (← b js) (← k js)
    | .jmp j xs => jump j (← js.get? j) xs
    | .cases x alts d =>
      let alts ← listA (fun a => return (a.1, ← a.2 js)) alts
      let d ← d.mapM (· js)
      if !live.contains x.var then single alts d else return .cases x alts d
    | .inc x n k => return .inc x n (← k js)
    | .dec x k => return .dec x (← k js)
    | .ret x => return .ret x
    | .unreachable => return .unreachable) {} c

private def run (dead : Var → Expr → Bool) (d : Decl) (closed : HashSet Var)
    (args : Option (List Operand)) : Option (Decl × List Operand) := do
  let (live, deps) ← demand dead closed (args.map fun _ => (d.name, d.params)) d
  let (formals, xs, self) ← match args with
    | none => pure (d.formals, [], none)
    | some xs => do
      let plan := select none d.formals (live.contains ·.x)
      pure (plan.pick d.formals, ← plan.pick? xs, some (d.name, (⟨d.formals.length, plan⟩ : Plan none)))
  let body ← rewrite live deps self d.body
  let d := { d with formals, body }
  return (if (Check.tabs d).isEmpty then d else Check.prune d, xs)

def prune? (dead : Var → Expr → Bool) (d : Decl) (closed : HashSet Var := {}) : Option Decl :=
  (run dead d closed none).map Prod.fst

def fused (dead : Var → Expr → Bool) (d : Decl) (xs : List Operand) : Option (Decl × List Operand) :=
  run dead d {} (some xs)

end Hpl.LiveParams

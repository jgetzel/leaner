module

import Hpl.Front.IRUtil
import Hpl.Front.Analysis
import Gear.Fix
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.HeapFacts

private abbrev Flow := Std.HashMap Var (List Var)

private def flowTo (q y : Var) : StateM Flow Unit := modify fun m => m.insert q (y :: m.getD q [])

private def flows (must : Bool) (sp : Std.HashSet Var) (c : Code) : Flow :=
  let known (sp : Std.HashSet Var) (y : Var) : Bool := !must || sp.contains y
  let A : Analysis (Analysis.T (StateM Flow) (List Var)) (Std.HashSet Var) (List Var) Unit := {
    node := fun sp _ fc => match fc with
      | .let x _ _ e (_, k) => do
        if let some y := e.alias? then if known sp y then (modify (·.insert x [y]) : StateM Flow Unit)
        k (sp.insert x)
      | .cases _ alts dflt => do
        for a in alts do a.2.2 {}
        if let some (_, d) := dflt then d {}
      | .inc _ _ (_, k) | .dec _ (_, k) => k sp
      | .jp .. | .jmp .. | .ret _ | .unreachable => pure ()
    jump := fun sp _ xs qs => do
      for (q, a) in (qs.getD []).zip xs do if known sp a.var then flowTo q a.var
      return (qs, ())
    jp := fun sp p k b => do
      let ps := p.ps.map (·.1)
      discard <| b (Std.HashSet.ofList ps) (some ps)
      discard <| k sp (some ps) }
  ((A.eval sp c).run {}).2

private def arrayUses (exts : Std.HashMap Lean.Name ExtFn) : Expr → List Var × Bool
  | .op (.arr op _) args =>
    let args := args.map (·.var)
    let ops := match op with
      | .replicate | .mkEmpty => []
      | .append => args.take 2
      | .get! | .getBor! => args.drop 1 |>.take 1
      | _ => args.take 1
    let res := op.writes || op matches .replicate | .mkEmpty | .extract
    (ops, res)
  | .prim f xs =>
    match exts[f]? with
    | some e@{ kind := .standard _, params, .. } =>
      let cargs := (xs.zip params).filter (!·.2.erased) |>.map (·.1.var)
      let (i, res) := match e.aop? with
        | some op => if op.writes || op matches .size | .usize | .get! | .get | .uget then (op.arrayArg, op.writes) else (none, false)
        | none => (none, false)
      ((i.bind (cargs[·]?)).toList, res)
    | _ => ([], false)
  | _ => catchall% ([], false)

private def arrayVars (exts : Std.HashMap Lean.Name ExtFn) (sp : Std.HashSet Var) (acc : List Var) (c : Code) : List Var :=
  Code.walk (ρ := Std.HashSet Var) (γ := List Var → List Var) (fun sp _ fc acc => match fc with
    | .let x _ _ e k =>
      let (ops, res) := arrayUses exts e
      k (sp.insert x) ((if res then [x] else []) ++ ops.filter sp.contains ++ acc)
    | .jp _ ps _ body k => k sp (body (Std.HashSet.ofList (ps.map (·.1))) acc)
    | .cases _ alts dflt => (alts.foldl (fun a p => p.2 {} a) acc) |> fun a => (dflt.map (· {} a)).getD a
    | .inc _ _ k | .dec _ k => k sp acc
    | .jmp .. | .ret _ | .unreachable => acc) sp c acc

def heapVars (exts : Std.HashMap Lean.Name ExtFn) (d : Decl) (tls : Std.HashMap Var Place.TL) : Std.HashSet Var := Id.run do
  let ps : Std.HashSet Var := Std.HashSet.ofList (d.formals.map (·.x))
  let seeds := arrayVars exts ps [] d.body ++ (tls.toList.filterMap fun (x, t) => if t.lay matches .arr _ then some x else none)
  if seeds.isEmpty then return {}
  let fl := flows false {} d.body
  let must := flows true ps d.body
  let mut seedSet : Std.HashSet Var := Std.HashSet.ofList seeds
  let mut work := seeds
  while !work.isEmpty do
    let x := work.head!
    work := work.tail!
    for y in must.getD x [] do
      if !seedSet.contains y then seedSet := seedSet.insert y; work := y :: work
  let mut s : Std.HashSet Var := Std.HashSet.ofList (fl.toList.map (·.1) |>.filter fun x => (tls[x]?.map (·.lay)) == some .obj)
  for x in seedSet.toList do s := s.insert x
  let prune (s : Std.HashSet Var) : Std.HashSet Var :=
    s.toList.foldl (fun s x => if !seedSet.contains x && (fl.getD x []).any (!s.contains ·) then s.erase x else s) s
  return Fix.shrink (·.size) prune s

def mark (exts : Std.HashMap Lean.Name ExtFn) (d : Decl) : Decl :=
  let s := heapVars exts d (d.foldBinders (fun m x t => m.insertIfNew x t) {})
  d.mapFacts fun x f => { f with heap := s.contains x }

end Hpl.HeapFacts

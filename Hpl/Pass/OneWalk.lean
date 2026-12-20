module

public import Lean.Environment
import Hpl.Front.Analysis
import Gear.Graph
import Hpl.Front.WalkP
public import Hpl.Front.IR.Decl
open Gear

public section

namespace Hpl.OneWalk

open Std (HashMap HashSet)
open Lean (Name)

private def walks (p : Program) : HashSet Name :=
  let g := p.callGraph
  let names := p.decls.map (·.name)
  Graph.reachBack g (Graph.cycles g names).toList

private def walked (p : Program) : HashMap Name (List Bool) :=
  let demand := Analysis.demand p fun d =>
    let direct := d.body.collect fun | .cases x .. => [x.var] | _ => []
    let flows := d.body.collect fun
      | .let x t _ e _ => match e with
        | .var y | .proj _ y | .field _ y | .vfield _ _ y => [(x, y.var)]
        | .conv c y => match c.kind t.key with
          | .unbox | .retag => [(x, y.var)]
          | .box | .rebox | .natBox | .natSmall | .reshape => []
        | .prim _ (y :: _) | .op (.arr _ _) (y :: _) | .op (.clo (.call _)) (y :: _) => [(x, y.var)]
        | _ => catchall% []
      | _ => []
    { direct, flows }
  p.decls.foldl (fun m d => m.insert d.name (d.params.map fun (x, _) => demand.contains (.value d.name x))) {}

private def baseConst (has : Name → Bool) : Name → Option Name
  | .anonymous => none
  | n@(.str p _) | n@(.num p _) => if has n then some n else baseConst has p

def isWrite (env : Lean.Environment) (c : Name) : Bool := Id.run do
  let some ci := env.find? c | return false
  let mut t := ci.type
  let mut heads : List Name := []
  while t.isForall do
    if t.bindingInfo!.isExplicit then
      if let some h := t.bindingDomain!.getAppFn.constName? then heads := h :: heads
    t := t.bindingBody!
  match t.getAppFn.constName? with
  | some h => return heads.contains h
  | none => return false

private structure Call where
  x : Var
  f : Name
  args : List Var

private structure Cx where
  d : Decl
  source : Name → Name
  has : Name → Bool
  writes : Name → Bool
  walks : HashSet Name
  natPos : HashMap Name (List Bool)
  walkedPos : HashMap Name (List Bool)

private structure Env where
  prev : List Call := []
  deps : HashMap Var (HashSet Var) := {}
  canon : HashMap Var Var := {}
  projs : HashMap String Var := {}
  lits : HashSet Var := {}

private def Env.c (e : Env) (x : Var) : Var := e.canon.getD x x

private def record (cx : Cx) (env : Env) (a b : Call) : Option String := Id.run do
  let at_ (t : HashMap Name (List Bool)) (c : Call) (y : Var) : Bool :=
    let ps := t.getD c.f []
    (c.args.zip (List.range c.args.length)).any fun (z, i) => env.c z == y && ps.getD i false
  let natAt := at_ cx.natPos
  let walkAt := at_ cx.walkedPos
  let as := a.args.map env.c |>.filter (!env.lits.contains ·) |> dedup
  let bs := b.args.map env.c |>.filter (!env.lits.contains ·) |> dedup
  let shared := as.filter bs.contains
  if !shared.any (fun y => !natAt a y && !natAt b y && walkAt a y && walkAt b y) then return none
  let ba := baseConst cx.has (cx.source a.f)
  let bb := baseConst cx.has (cx.source b.f)
  let nm (o : Option Name) (f : Name) := (o.getD f).toString
  let dep := b.args.any fun y => (env.deps.getD (env.c y) {}).contains a.x
  let wa := ba.map cx.writes |>.getD false
  let wb := bb.map cx.writes |>.getD false
  let w := match wa, wb with | true, true => "ab" | true, false => "a" | false, true => "b" | false, false => "-"
  let line := match cx.d.srcs.lookup b.x with | some s => toString (s.line + 1) | none => "?"
  return some s!"onewalk\t{cx.d.name}\tx{b.x}\t{nm ba a.f}\t{nm bb b.f}\tkind={if shared.length ≥ 2 then "key" else "whole"}\tdep={if dep then "yes" else "no"}\twrite={w}\tline={line}"

private def step (cx : Cx) (env : Env) (x : Var) (e : Expr) : Env × Option Call := Id.run do
  let mut env := env
  match e with
  | .lit _ => env := { env with lits := env.lits.insert x }
  | .var y => env := { env with canon := env.canon.insert x (env.c y) }
  | .proj s y =>
    let key := s!"{repr s}/{env.c y}"
    match env.projs.get? key with
    | some z => env := { env with canon := env.canon.insert x z }
    | none => env := { env with projs := env.projs.insert key x }
  | _ => pure ()
  let ds := (Expr.vars e).foldl (fun s y => s.union (env.deps.getD (env.c y) {})) ({} : HashSet Var)
  match e with
  | .call f args =>
    if cx.walks.contains f then
      let c : Call := { x, f, args := args.map (·.var) }
      return ({ env with prev := c :: env.prev, deps := env.deps.insert x (ds.insert x) }, some c)
    return ({ env with deps := env.deps.insert x ds }, none)
  | _ => return ({ env with deps := env.deps.insert x ds }, none)

private def jmpsTo (cx : Cx) (j : JoinId) (env : Env) (c : Code) : List (Env × List Var) :=
  Code.walk (ρ := Env) (fun env _ fc => match fc with
  | .let x _ _ e k => k (step cx env x e).1
  | .inc _ _ k | .dec _ k => k env
  | .jp _ _ _ b k => b env ++ k env
  | .cases _ alts d => alts.foldl (fun a pa => a ++ pa.2 env) (d.map (· env) |>.getD [])
  | .jmp j' as => if j' == j then [(env, as.map (·.var))] else []
  | .ret .. | .unreachable .. => []) env c

private def go (cx : Cx) (env : Env) (c : Code) : Array String :=
  Code.walkP (ρ := Env) (fun env _ fc => match fc with
  | .let x _ _ e (_, k) =>
    let (env', c) := step cx env x e
    let out := match c with
      | some c => env.prev.reverse.foldl (fun o a => match record cx env' a c with | some r => o.push r | none => o) #[]
      | none => #[]
    out ++ k env'
  | .inc _ _ (_, k) | .dec _ (_, k) => k env
  | .jp j ps _ (_, b) (k0, k) =>
    let js := jmpsTo cx j env k0
    let benv := match js with
      | [] => env
      | (e0, _) :: rest =>
        let common := e0.prev.filter fun c => rest.all fun pa => pa.1.prev.any (·.x == c.x)
        let pdeps := (ps.zip (List.range ps.length)).foldl (fun m ((p, _), i) =>
          m.insert p (js.foldl (fun s pa1 => match pa1.2[i]? with
            | some y => s.union (pa1.1.deps.getD (pa1.1.c y) {})
            | none => s) {})) env.deps
        { env with prev := common, deps := pdeps }
    b benv ++ k env
  | .cases _ alts d => alts.foldl (fun a pa2 => a ++ pa2.2.2 env) (d.map (·.2 env) |>.getD #[])
  | .jmp .. | .ret .. | .unreachable .. => #[]) env c

def survey (has writes : Name → Bool) (p : Program) (source : Name → Name := id) : Array String :=
  let ws := walks p
  let natPos := p.decls.foldl (fun m d => m.insert d.name (d.params.map fun (_, t) => t.facts.nat)) {}
  let walkedPos := walked p
  p.decls.foldl (fun a d => a ++ go { d, source, has, writes, walks := ws, natPos, walkedPos } {} d.body) #[]

end Hpl.OneWalk

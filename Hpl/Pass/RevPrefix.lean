module

public import Hpl.Pass.PassM
public import Hpl.Front.IRUtil
import Hpl.Front.Import.RtEntry
import Hpl.Front.CodeKit
import Hpl.Pass.Imply
public import Hpl.Spec.Hoist
import Gear.Dedup
import Hpl.Front.PrimSym
public import Hpl.Front.PrimView
open Gear (dedup)

public section

namespace Hpl.RevPrefix

open Std (HashMap)

inductive Leaf where
  | slice (a lo hi : Var) (rev : Bool)
  | get (a i d : Var)
  | elem (x : Var)

def maxLeaves := 8

structure Scope where
  apps : HashMap Var Prim.View := {}
  nats : HashMap Var Nat := {}

def Scope.bind (scope : Scope) (ops : Prim.Operations) (types : Thunk (HashMap Var Place.TL))
    (x : Var) (t : Place.TL) (ct : Bool) (e : Expr) : Scope := Id.run do
  if ct then return scope
  if let .lit (.nat n) := e then
    return { scope with nats := scope.nats.insert x n }
  let some app := ops.checked? types t ct e | return scope
  return { scope with apps := scope.apps.insert x app }

private def getLeaf (defs : Scope) (v : Var) : Leaf :=
  let get? : Option Leaf := do
    let app ← defs.apps[v]?
    guard (app.op == .arr .arr .get!)
    return .get (← app.arg? .arr) (← app.arg? .idx) (← app.arg? .dflt)
  get?.getD (.elem v)

def leaves (defs : Scope) : Nat → Prim.View → Except Bool (List Leaf)
  | 0, _ => throw true
  | fuel + 1, app => do
    let arg (k : Prim.Role) : Except Bool Var := (app.arg? k).elim (.error false) .ok
    let of (k : Prim.Role) : Except Bool (List Leaf) := do
      let x ← arg k
      let some e := defs.apps[x]? | throw false
      leaves defs fuel e
    let ls ← match app.op with
      | .arr .arr .extract => pure [Leaf.slice (← arg .arr) (← arg .idx) (← arg .idx2) false]
      | .arr .arr .reverse => pure ((← of .arr).reverse.map fun | .slice a lo hi r => Leaf.slice a lo hi !r | l => l)
      | .arr .arr .append => pure ((← of .arr) ++ (← of .arr2))
      | .arr .arr .push => pure ((← of .arr) ++ [getLeaf defs (← arg .val)])
      | _ => throw false
    if ls.length > maxLeaves then throw false else pure ls

private def isSize (defs : Scope) (e p : Var) : Bool :=
  defs.apps[e]?.any fun app => app.op == .arr .arr .size && app.arg? .arr == some p

def fast? (defs : Scope) : List Leaf → Option Var
  | [.slice p o k false, .get p' z _, .slice p'' k' e false] =>
    if p == p' && p == p'' && k == k' && defs.nats[o]? == some 1 && defs.nats[z]? == some 0 && isSize defs e p then some k else none
  | _ => none

def catOp (own : Bool) (args : List Var) (ls : List Leaf) (fast : Option Var := none) : CatOp :=
  { own, rotl := fast.map args.idxOf, leaves := ls.map fun
      | .slice a lo hi r => .slice (args.idxOf a) (args.idxOf lo) (args.idxOf hi) r
      | .get a i d => .get (args.idxOf a) (args.idxOf i) (args.idxOf d)
      | .elem x => .elem (args.idxOf x) }

def fastLog (o : CatOp) : String := if o.rotl.isSome then s!"\tfast={o.sym}" else ""

structure S where
  log : Array String := #[]

abbrev M := StateM S

def code (ops : Prim.Operations) (types : Thunk (HashMap Var Place.TL)) (fn : Lean.Name) (defs : Scope) (outer : List Code) (c : Code) : M Code :=
  Code.walk (ρ := Scope × List Code) (γ := M Code) (fun (defs, outer) c fc => match fc with
  | .let x t ct e fk => do
    let scope := defs.bind ops types x t ct e
    let k ← fk (scope, outer)
    let some app := scope.apps[x]? | return .let x t ct e k
    if sliceOps.contains app.op && !Version.mentions x k && !(k matches .ret _) then return k
    unless app.op matches .arr .arr .append | .arr .arr .push do return .let x t ct e k
    let ls ← match leaves defs (defs.apps.size + 1) app with
      | .ok ls => pure ls
      | .error fuelOut =>
        if fuelOut then modify fun s => { s with log := s.log.push s!"fuel-out\trevprefix\t{fn}" }
        return .let x t ct e k
    let srcs := ls.filterMap fun | .slice a .. => some a | _ => none
    let own := srcs.head?.filter fun p => srcs.all (· == p) && !Version.mentions p k && !outer.any (Version.mentions p)
    let args := dedup (own.toList ++ ls.flatMap fun | .slice a lo hi _ => [a, lo, hi] | .get a i d => [a, i, d] | .elem y => [y])
    if args.length > 9 then return .let x t ct e k
    let o := catOp own.isSome args ls (if own.isSome then fast? defs ls else none)
    modify fun s => { log := s.log.push s!"revprefix\t{fn}\tx_{x}\t{if own.isSome then "in place when exclusive" else "one allocation"}\tleaves={ls.length}{fastLog o}" }
    return .let x t false (.op (.cat o) (args.map Operand.of)) k
  | .jp j ps jc b k => do
    let b ← b (defs, outer)
    return .jp j ps jc b (← k (defs, b :: outer))
  | .cases x alts d => do
    let alts' ← alts.mapM fun p => return (p.1, ← p.2 (defs, outer))
    let d' ← match d with | some a => some <$> a (defs, outer) | none => pure none
    return .cases x alts' d'
  | .inc x n k => do return .inc x n (← k (defs, outer))
  | .dec x k => do return .dec x (← k (defs, outer))
  | .jmp .. | .ret _ | .unreachable => pure c) (defs, outer) c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] code

end

def decl (ops : Prim.Operations) (d : Decl) : M Decl :=
  if Imply.fresh ((Decl.binders d).map (·.1)) {} then return { d with body := ← code ops (Thunk.mk fun _ => d.tlMap) d.name {} [] d.body }
  else return d

def program (sources : Prim.Providers) (p : Program) : Program × Array String :=
  let ops := Prim.Operations.ofProgram p sources
  let (decls, s) := (p.decls.mapM (decl ops)).run {}
  (p.withDecls decls, s.log)

private def revPrefixFn : Lean.Name := Rt.Group.perms.key

private def revPrefix? (defs : Scope) : List Leaf → Option (List Var)
  | [.slice p z k true, .slice p' k' e false] => if p == p' && k == k' && defs.nats[z]? == some 0 && isSize defs e p then some [p, k] else none
  | _ => none

private def ofCat (args : List Var) : CatLeaf → Option Leaf
  | .slice a lo hi r => return .slice (← args[a]?) (← args[lo]?) (← args[hi]?) r
  | .get a i d => return .get (← args[a]?) (← args[i]?) (← args[d]?)
  | .elem x => return .elem (← args[x]?)

private def runtimeCall? (provider : Decl) (erased : Var) (types : HashMap Var Place.TL)
    (args : List Var) (ret : Ty) : Option Expr := do
  guard (provider.global.isNone && provider.ret.lay == ret)
  let mut rest := args
  let mut xs := #[]
  for (_, t) in provider.params do
    if t.key == .erasedTy then
      guard (t.lay == .obj)
      xs := xs.push (Operand.of erased)
    else
      let x :: tail := rest | none
      guard (types[x]?.any (·.lay == t.lay))
      rest := tail
      xs := xs.push (Operand.of x)
  guard rest.isEmpty
  return .call provider.name xs.toList

private def permCode (ops : Prim.Operations) (provider : Decl) (erased : Thunk Var) (d : Decl) : StateM (Array Var) Code :=
  let types := Thunk.mk fun _ => d.tlMap
  let defs := Thunk.mk fun _ => d.body.fold (b := ({} : Scope)) fun m c =>
    match c with
    | .let x t ct e _ => m.bind ops types x t ct e
    | _ => m
  Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => do
    let k ← k
    if let .op (.cat o) args := e then
      if o.own then
        if let some xs := (o.leaves.mapM (ofCat (args.map (·.var)))).bind (revPrefix? defs.get) then
          if let some call := runtimeCall? provider erased.get types.get xs t.lay then
            modify (·.push x)
            return .let x t false call k
    return .let x t ct e k }) () d.body

def perms (p : Program) : Program × Array String := Id.run do
  let some provider := p.decl? revPrefixFn | return (p, #[])
  let live := provider.params.filter (·.2.key != .erasedTy)
  let [(_, a), (_, k)] := live | return (p, #[])
  unless a.key.elem?.isSome && k.key.isNat && provider.ret.key == a.key do return (p, #[])
  let ops := Prim.Operations.ofProgram p
  let needsErased := live.length != provider.params.length
  let (decls, log) := (p.decls.mapM (m := StateM (Array String)) fun d => do
    let erased := Thunk.mk fun _ => d.firstVar
    let (body, sites) := (permCode ops provider erased d).run #[]
    if sites.isEmpty then return d
    for x in sites do
      modify (·.push s!"revprefix-perm\t{d.name}\tx_{x}\t{provider.name}")
    let body := if needsErased then Code.let erased.get .erased false (.lit .erased) body else body
    return { d with body }).run #[]
  return (p.withDecls decls, log)

end Hpl.RevPrefix

namespace Hpl.Pipeline.Passes
open Lean Hpl Hpl.Driver Hpl.Pipeline LogM

def revprefix : Pass Unit Unit {} {} where
  name := "revprefix"
  enabled c := !c.flags.off .revprefix
  Params := Prim.Providers
  params c _ :=
    let names := c.pre.primitiveDefs
    let source := c.p0.filter fun d => names.contains d.name
    { lean := names.filter fun n => !source.any (·.name == n), source }
  run sources _ p := do return (.out (← logged (RevPrefix.program sources p)), ())

def revprefixPerms : Pass Unit Unit {} {} where
  name := "revprefix-perms"
  label := "revprefix"
  enabled c := !c.flags.off .revprefix
  run _ _ p := do return (.out (← logged (RevPrefix.perms p)), ())

end Hpl.Pipeline.Passes

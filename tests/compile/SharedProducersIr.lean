import Leaner.Annot.Expect
import Hpl.Front.Import.Clone
import Hpl.Front.Shape
import Lean.Compiler.LCNF.PhaseExt
import Lean.Data.PersistentHashMap

open Lean Compiler.LCNF Hpl.Import

namespace SharedProducersIr

@[noinline, expect elab] def arrays (k : α) (v : β) : Array α × Array β :=
  ((Array.mkEmpty 4).push k, (Array.mkEmpty 4).push v)

@[noinline] def lists (k : α) (v : β) : List α × List β := ([k], [v])

@[noinline] def linked (s k v : α) : Array α × Array α :=
  let xs := #[s]
  (xs.push k, xs.push v)

@[noinline] def tagged (x : γ) (k : α) (v : β) : Array (γ × List α) × Array (γ × List β) :=
  (#[(x, [k])].push (x, []), #[(x, [v])].push (x, []))

@[noinline] def stateOr [Inhabited σ] (xs : List σ) : σ := xs.headD default

@[noinline] def pairs (xs : List (List String × Nat)) (ys : Array Nat) : (List String × Nat) × List Nat :=
  (stateOr xs, ys.foldr (· :: ·) [])

structure Cell where
  a : UInt32
  b : UInt32

def sharedOnce (d : Decl .pure) : CoreM Bool := do
  let .code c := d.value | return false
  let counts := Hpl.Lcnf.fold (fun (m : Std.HashMap FVarId Nat) node => match node with
    | .let l _ => match l.value with
      | .const _ _ args => args.foldl (fun m a => match a with | .fvar y => m.insert y (m.getD y 0 + 1) | _ => m) m
      | _ => m
    | _ => m) {} c
  let producers := Hpl.Lcnf.fold (fun (acc : Array FVarId) node => match node with
    | .let l _ => match l.value with
      | .const _ _ args => if args.all (fun a => !(a matches .fvar _)) || l.type.isAppOf ``Array then acc.push l.fvarId else acc
      | _ => acc
    | _ => acc) #[] c
  return producers.any (counts.getD · 0 ≥ 2)

def consistent (c : Hpl.Decl) : Bool :=
  let arr := Hpl.Ty.Lean.app ``Array [] [.var 0]
  c.body.letList.all fun (_, t, _, e) => match e with
    | .prim ``Array.push [_, a, v] =>
      let key (x : Hpl.Operand) := c.keyMap[x.var]?.filter Hpl.Ty.Lean.explicit
      (Hpl.Ty.Lean.substitution? [arr, .var 0] arr [key a, key v] (some t.key |>.filter Hpl.Ty.Lean.explicit) true).isSome
    | _ => true

def clone (g : Name) (args : Array (Option Lean.Expr)) : CoreM Hpl.Decl := do
  let some d ← monoDecl? g | throwError "missing {g}"
  unless g == `SharedProducersIr.linked._redArg || (← sharedOnce d) do throwError "{g}: Lean no longer shares one producer"
  let ((c, _, _), _) ← instImport { cx := ImportCx.ofEnv {} (← getEnv) } {} d (g.str "_hpl_lib") (args.map (·.map (Hpl.Ty.obj, ·))) #[] true
  return c

#eval show CoreM Unit from do
  let nat := some (mkConst ``Nat)
  let str := some (mkConst ``String)
  let bool := some (mkConst ``Bool)
  let cell := some (mkConst ``Cell)
  let node := `Lean.PersistentHashMap.mkCollisionNode._redArg
  for (g, args, ps, r) in [
      (`SharedProducersIr.arrays._redArg, #[none, str], ["lcAny", "String"], "Prod (Array lcAny) (Array String)"),
      (`SharedProducersIr.arrays._redArg, #[nat, str], ["Nat", "String"], "Prod (Array Nat) (Array String)"),
      (`SharedProducersIr.arrays._redArg, #[str, none], ["String", "lcAny"], "Prod (Array String) (Array lcAny)"),
      (`SharedProducersIr.lists._redArg, #[none, str], ["lcAny", "String"], "Prod (List lcAny) (List String)"),
      (`SharedProducersIr.lists._redArg, #[nat, str], ["Nat", "String"], "Prod (List Nat) (List String)"),
      (`SharedProducersIr.linked._redArg, #[none, nat, none], ["lcAny", "Nat", "lcAny"], "Prod (Array Nat) (Array Nat)"),
      (`SharedProducersIr.tagged._redArg, #[bool, nat, str], ["Bool", "Nat", "String"], "Prod (Array (Prod Bool (List Nat))) (Array (Prod Bool (List String)))"),
      (`SharedProducersIr.tagged._redArg, #[none, nat, str], ["lcAny", "Nat", "String"], "Prod (Array (Prod lcAny (List Nat))) (Array (Prod lcAny (List String)))"),
      (node, #[none, none, none, cell], ["lcAny", "lcAny", "lcAny", "SharedProducersIr.Cell"], "Lean.PersistentHashMap.Node lcAny SharedProducersIr.Cell"),
      (node, #[nat, none, nat, none], ["Nat", "lcAny", "Nat", "lcAny"], "Lean.PersistentHashMap.Node Nat lcAny"),
      (node, #[nat, cell, none, none], ["Nat", "SharedProducersIr.Cell", "lcAny", "lcAny"], "Lean.PersistentHashMap.Node Nat SharedProducersIr.Cell")] do
    let c ← clone g args
    unless consistent c do throwError "{g} {args}: a push disagrees with its array"
    let got := (c.params.map (toString ·.2.key), toString c.ret.key)
    unless got == (ps, r) do throwError "{g} {args}: {got} instead of {(ps, r)}"
  let linked := `SharedProducersIr.linked._redArg
  for args in [#[none, nat, str], #[str, nat, none]] do
    try
      let c ← clone linked args
      throwError "conflicting pushes onto one array passed: {c.params.map (toString ·.2.key)} → {c.ret.key}"
    catch e =>
      let some (.cannot fn why) := Hpl.Fail.of? e | throw e
      unless fn == toString linked && why.startsWith "inconsistent clone arguments" do throw e

#eval show CoreM Unit from do
  let ms := (← localMonos).filter fun d => !d.params.isEmpty && [`SharedProducersIr.pairs, `SharedProducersIr.stateOr].any (Name.isPrefixOf · d.name)
  let some d := ms.find? (·.name == `SharedProducersIr.pairs) | throwError "missing pairs"
  unless ← sharedOnce d do throwError "pairs: Lean no longer shares the empty list"
  for known in [false, true] do
    let solved := if known then ms else ms.filter (!Name.isPrefixOf `SharedProducersIr.stateOr ·.name)
    let (sh, rs) ← Hpl.Shape.infer solved #[]
    let ((c, _, _), _) ← importDecl { cx := ImportCx.ofEnv {} (← getEnv) } {} d (refine := sh.getD d.name {}) (rret := rs[d.name]?)
    let mut seen := 0
    for (_, _, _, e) in c.body.letList do
      let .call g (dflt :: _) := e | continue
      unless g == `SharedProducersIr.stateOr._redArg do continue
      let k := toString (c.keyMap[dflt.var]?.getD .anyTy)
      let want := if known then "Prod (List String) Nat" else "Prod (List lcAny) Nat"
      unless k == want do throwError "default for stateOr keyed {k}, expected {want}"
      seen := seen + 1
    unless seen == 1 do throwError "missing stateOr call"

end SharedProducersIr

module

public meta import Lean.Elab.Command
public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Meta.Eqns
import Lean.Meta.Match.MatcherApp.Basic
import Lean.Parser.Do

public section

namespace Hpl.CatchAll

syntax (name := mark) "catchall% " term : term
macro_rules | `(catchall% $t) => pure t

syntax (name := hpl_eqns) "hpl_eqns" (ppSpace ident)* : attr

end Hpl.CatchAll

end

public meta section

namespace Hpl.CatchAll
open Lean Elab Command Meta

meta initialize exhaustive : TagAttribute ← registerTagAttribute `exhaustive ""

def ctor? (env : Environment) (e : Expr) : Option (ConstructorVal × Array Expr) :=
  match e.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo v) =>
      if e.getAppNumArgs == v.numParams + v.numFields then some (v, e.getAppArgs.extract v.numParams) else none
    | _ => none
  | _ => none

partial def named (env : Environment) (path : List Nat) (p : Expr) (acc : Array (List Nat × Name)) : Array (List Nat × Name) :=
  match ctor? env p with
  | some (v, fs) =>
    let acc := if exhaustive.hasTag env v.induct then acc.push (path, v.name) else acc
    (List.range fs.size).foldl (fun acc j => named env (j :: path) fs[j]! acc) acc
  | none => acc

partial def disjoint (env : Environment) (a b : Expr) : Bool :=
  match ctor? env a, ctor? env b with
  | some (va, fa), some (vb, fb) => va.name != vb.name || (fa.zip fb).any fun (x, y) => disjoint env x y
  | _, _ =>
    match a, b with
    | .lit x, .lit y => x != y
    | _, _ => false

partial def covered (env : Environment) (path : List Nat) (k i : Expr) (acc : Array (List Nat × Name)) : Array (List Nat × Name) :=
  match ctor? env k, ctor? env i with
  | some (vk, fk), some (vi, fi) =>
    if vk.name == vi.name then (List.range fk.size).foldl (fun acc j => covered env (j :: path) fk[j]! fi[j]! acc) acc else acc
  | some _, none => if i.isFVar then named env path k acc else acc
  | _, _ => acc

def sites (matcher : Name) : MetaM (Array (Nat × Array Name)) := do
  let some info ← getMatcherInfo? matcher | return #[]
  let env ← getEnv
  let ty ← inferType (← mkConstWithLevelParams matcher)
  forallBoundedTelescope ty info.arity fun xs _ => do
    let alts := xs.extract (info.numParams + 1 + info.numDiscrs) info.arity
    let pats ← alts.mapM fun a => do forallTelescope (← inferType a) fun _ b => pure b.getAppArgs
    let mut out := #[]
    for i in [0:pats.size] do
      let mut acc := #[]
      for k in [0:i] do
        unless (pats[k]!.zip pats[i]!).any fun (a, b) => disjoint env a b do
          for j in [0:pats[i]!.size] do
            acc := covered env [j] pats[k]![j]! pats[i]![j]! acc
      let mut byPath : Std.HashMap (List Nat) (Array Name) := {}
      for (p, c) in acc do
        let cs := byPath.getD p #[]
        unless cs.contains c do byPath := byPath.insert p (cs.push c)
      if let some (_, cs) := byPath.toList.find? (·.2.size ≥ 2) then out := out.push (i, cs)
    return out

partial def firstOrig? : Syntax → Option String.Pos.Raw
  | .node _ _ args => args.findSome? firstOrig?
  | .atom (.original _ p _ _) _ | .ident (.original _ p _ _) .. => some p
  | _ => none

def marked (alt : Syntax) : Bool :=
  match alt[3].find? (·.isOfKind ``mark) with
  | some m => m.getPos? == firstOrig? alt[3]
  | none => false

structure Site where
  decl : Name
  ref : Syntax
  ctors : Array Name

def linter : Linter where
  run cmd := do
    let found ← IO.mkRef (#[] : Array Site)
    let seen ← IO.mkRef (∅ : Std.HashSet String.Pos.Raw)
    for t in (← get).infoState.trees do
      t.visitM' (postNode := fun ci info _ => do
        let .ofTermInfo ti := info | return
        unless ti.stx.isOfKind ``Lean.Parser.Term.match || ti.stx.isOfKind ``Lean.Parser.Term.doMatch do return
        let some alts := ti.stx.getArgs.find? (·.isOfKind ``Lean.Parser.Term.matchAlts) | return
        let some pos := alts[0][0][1].getPos? (canonicalOnly := true) | return
        if (← seen.get).contains pos then return
        let r ← ci.runMetaM ti.lctx do
          let e ← instantiateMVars ti.expr
          let some app ← matchMatcherApp? e.consumeMData | return none
          return some (← sites app.matcherName)
        let some ss := r | return
        seen.modify (·.insert pos)
        let groups := alts[0].getArgs.flatMap fun alt => (alt[1].getSepArgs.map (alt, ·))
        for (i, cs) in ss do
          let (ref, ok) := if h : i < groups.size then (groups[i].2, !marked groups[i].1) else (ti.stx, true)
          if ok then found.modify (·.push { decl := privateToUserName (ci.parentDecl?.getD .anonymous), ref, ctors := cs }))
    for s in (← found.get) do
      logErrorAt s.ref m!"catch-all decl={s.decl} ctors={s.ctors.toList.map privateToUserName}: name the constructors or mark the arm catchall%"

meta initialize addLinter linter

meta initialize eqnsAttr : ParametricAttribute (Array Name) ←
  registerParametricAttribute {
    name := `hpl_eqns
    descr := ""
    getParam := fun _ stx => stx[1].getArgs.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
  }

meta initialize registerGetEqnsFn fun n => do return eqnsAttr.getParam? (← getEnv) n

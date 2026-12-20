module

public meta import Lean
public import Hpl.Front.LeanWf

public meta section

namespace Hpl.Rules
open Lean Elab Command Tactic

structure Rule where
  set : Name
  key : Array Name := #[]
  tac : Syntax
  hygienic : Bool
  deriving Inhabited

initialize ruleExt : SimplePersistentEnvExtension Rule (NameMap (Array Rule)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.set ((m.getD r.set #[]).push r)
    addImportedFn := fun ass => ass.foldl (fun m as => as.foldl (fun m r => m.insert r.set ((m.getD r.set #[]).push r)) m) {}
  }

def preresolve (s : Syntax) : CommandElabM Syntax := do
  match s with
  | .ident info raw val _ =>
    let cs ← liftCoreM <| (do
      let rs ← resolveGlobalName val
      let exact := rs.filter (·.2.isEmpty)
      return (if exact.isEmpty then rs else exact).map fun (n, fs) => .decl n fs) <|> pure []
    return .ident info raw val cs
  | .node info k args => return .node info k (← args.attach.mapM fun ⟨a, _⟩ => preresolve a)
  | s => return s

def withScope (mod : Name) (sc : MacroScope) : Syntax → Syntax
  | .ident info raw val pre => .ident info raw (addMacroScope mod val sc) pre
  | .node info k args => .node info k (args.map (withScope mod sc))
  | s => s

def specialKeys : List Name := [`fvar, `letE, `lam, `other]

def headKey (e : Expr) : Name :=
  match e.consumeMData.headBeta.getAppFn.consumeMData with
  | .const n _ => n
  | .fvar _ => `fvar
  | .letE .. => `letE
  | .lam .. => `lam
  | _ => `other

def goalKey (tgt : Expr) : Array Name :=
  let tgt := tgt.consumeMData
  if !tgt.isApp then #[] else
  let m := tgt.appArg!.consumeMData.headBeta
  let h := headKey m
  if h == ``Bind.bind && m.getAppNumArgs == 6 then #[h, headKey (m.getArg! 4), headKey (m.getArg! 5).consumeMData.eta]
  else #[h]

def keyMatches (key goal : Array Name) : Bool :=
  key.size ≤ goal.size && (List.range key.size).all fun i => key[i]! == `_ || key[i]! == goal[i]!

syntax keyPart := ident <|> "_"
syntax (name := addRule) "add_rule " ident (" at " keyPart+)? " => " tactic : command

@[command_elab addRule] def elabAddRule : CommandElab
  | `(add_rule $set:ident $[at $ks*]? => $tac:tactic) => do
    let tac ← preresolve tac.raw
    let hygienic := (← getOptions).getBool `hygiene true
    let key ← (ks.getD #[]).mapM fun k => do
      match k with
      | `(keyPart| $i:ident) =>
        let n := i.getId.eraseMacroScopes
        if specialKeys.contains n then pure n else liftCoreM (realizeGlobalConstNoOverloadWithInfo i)
      | _ => pure `_
    modifyEnv (ruleExt.addEntry · { set := set.getId.eraseMacroScopes, key, tac, hygienic })
  | _ => throwUnsupportedSyntax

syntax (name := runRules) "run_rules " ident : tactic

@[tactic runRules] def evalRules : Tactic := fun stx => do
  let set := stx[1]
  let rs := (ruleExt.getState (← getEnv)).getD set.getId.eraseMacroScopes #[]
  let mod ← getMainModule
  let key ← if rs.any (!·.key.isEmpty) then
      (do pure (goalKey (← instantiateMVars (← (← getMainGoal).getType)))) <|> pure #[]
    else pure #[]
  let s ← saveState
  let mut last : Option (Exception × SavedState) := none
  let mut i := rs.size
  while i > 0 do
    i := i - 1
    let r := rs[i]!
    unless keyMatches r.key key do continue
    let tac ← if r.hygienic then withFreshMacroScope do pure (withScope mod (← getCurrMacroScope) r.tac) else pure r.tac
    try
      evalTactic tac
      return
    catch ex =>
      match ex with
      | .error .. => last := some (ex, ← saveState)
      | .internal id _ =>
        if id == abortTacticExceptionId then last := some (ex, ← saveState)
        else if id != unsupportedSyntaxExceptionId then throw ex
      s.restore (restoreInfo := true)
  match last with
  | some (ex, s') => s'.restore (restoreInfo := true); throw ex
  | none => throwError "no {set.getId.eraseMacroScopes} rule"

end Hpl.Rules

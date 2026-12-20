module

public import Hpl.Specs.WP
public import Lean.Elab.Tactic
meta import Lean.Elab.Tactic

@[expose] public section

namespace Hpl

universe u

variable {ι : Type u} {ε σ ρ α β : Type} {A : ε → Prop} {r : ρ} {s s' : σ} {P Q : α → σ → Prop}
  {m : Type → Type} [Monad m] {v : ∀ {β : Type}, m β → Except ε β} [WP.View m ε v]

abbrev WP.R (A : ε → Prop) (x : ReaderT ρ (StateT σ m) α) (r : ρ) (s : σ) (Q : α → σ → Prop) : Prop :=
  WP A (x r) s Q

open Lean Meta Elab Tactic in
meta def WP.jpElab (thm : Name) (pre : Array Expr) (n1 n2 : Nat) (ok : Expr → Bool := fun _ => true) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isApp do throwError "jp: not a goal about a program"
  let m := tgt.appArg!
  let rec strip (m : Lean.Expr) (fuel : Nat) : MetaM Lean.Expr := do
    match fuel, m.headBeta with
    | fuel + 1, Lean.Expr.letE n _ v b _ =>
      if n.eraseMacroScopes == `__do_jp then return m.headBeta else strip (b.instantiate1 v) fuel
    | _, m => return m
  let m' ← strip m 64
  let Lean.Expr.letE n t v b _ := m' |
    if m' == m then throwError "jp: no let" else replaceMainGoal [← g.replaceTargetDefEq (mkApp tgt.appFn! m')]
  unless ok t do throwError "jp: unexpected join point type"
  let e ← mkAppM thm (pre ++ #[v, Lean.Expr.lam n t b .default])
  let (mvs, _, ty) ← forallMetaTelescopeReducing (← inferType e) (some 2)
  unless ← withReducible (isDefEq ty tgt) do throwError "jp: type mismatch"
  g.assign (mkAppN e mvs)
  let (_, g1) ← mvs[0]!.mvarId!.introN n1
  let (_, g2) ← mvs[1]!.mvarId!.introN n2
  replaceMainGoal [g1, g2]

section Step
variable {R R' : σ → σ → Prop}

abbrev WP.R.Step (R : σ → σ → Prop) (x : ReaderT ρ (StateT σ m) α) : Prop := ∀ r, WP.Step R (x r)

end Step

end Hpl

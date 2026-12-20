module

public import Hpl.Specs.Fuel
public meta import Hpl.Specs.Rules

@[expose] public section

namespace Hpl.Interp

set_option linter.unusedVariables false

syntax (name := rules_step_intro) "step_intro" : tactic
macro_rules (kind := rules_step_intro) | `(tactic| step_intro) => `(tactic| run_rules step_intro)

def Step (n m : Nat) : Prop :=
    (∀ cx, Ctx.Mono cx → ∀ d env c, Le (exec n cx d env c) (exec m cx d env c)) ∧
    (∀ cx, Ctx.Mono cx → ∀ d j ps body o, Le (jpLoop n cx d j ps body o) (jpLoop m cx d j ps body o)) ∧
    (∀ cx, Ctx.Mono cx → ∀ f args, Le (callFn n cx f args) (callFn m cx f args)) ∧
    (∀ cx, Ctx.Mono cx → ∀ e args, Le (callExt n cx e args) (callExt m cx e args)) ∧
    (∀ cx, Ctx.Mono cx → ∀ b args body body', Le body body' → Le (external n cx b args body) (external m cx b args body')) ∧
    (∀ cx, Ctx.Mono cx → ∀ k, Le (constVal n cx k) (constVal m cx k)) ∧
    (∀ cx, Ctx.Mono cx → ∀ f args, Le (apply n cx f args) (apply m cx f args)) ∧
    (∀ cx, Ctx.Mono cx → ∀ fn args, Le (callBoxed n cx fn args) (callBoxed m cx fn args)) ∧
    (∀ cx, Ctx.Mono cx → ∀ d env t e, Le (expr n cx d env t e) (expr m cx d env t e)) ∧
    (∀ cx, Ctx.Mono cx → ∀ d el op args u, Le (aop n cx d el op args u) (aop m cx d el op args u))

set_option hygiene false in
add_rule step_intro => (
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := ih
  obtain ⟨c1, c2, c3⟩ := le_conv n m h
  have co := le_copyOut n m h
  have pe := le_persist n m h)

set_option hygiene false in
add_rule le_base => exact ⟨hcx.prims, hcx.raw⟩

set_option hygiene false in
add_rule le_base => refine prim?_ok hcx _ _ ‹_› _ _ (fun _ _ => ?_) _

end Hpl.Interp

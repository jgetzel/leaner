module

public import Hpl.Front.IRUtil
public import Std.Data.HashSet.Lemmas
public import Hpl.Specs.Lib.List
public import Hpl.Spec.Wf

public section

namespace Hpl

section Library

@[expose] def Code.All (P : Code → Prop) (c : Code) : Prop := Code.para (fun c fc => P c ∧ match fc with
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k
  | .jp _ _ _ b k => b ∧ k
  | .cases _ alts d => (∀ a ∈ alts, a.2) ∧ ∀ a ∈ d, a
  | .jmp .. | .ret _ | .unreachable => True) c

@[expose] def Code.Any (P : Code → Prop) (c : Code) : Prop := ∃ n ∈ c.nodes, P n

@[expose] def Code.AllIn {ρ : Type} (sc : Code.Scope ρ) (P : ρ → Code → Prop) (r : ρ) (c : Code) : Prop :=
  Code.walk (fun r c fc => P r c ∧ match fc.enter sc r with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k
    | .jp _ _ _ b k => b ∧ k
    | .cases _ alts d => (∀ a ∈ alts, a.2) ∧ ∀ a ∈ d, a
    | .jmp .. | .ret _ | .unreachable => True) r c

inductive Code.Rel (R : Code → Code → Prop) : Code → Code → Prop
  | «let» {x t ct e k x' t' ct' e' k'} : R (.let x t ct e k) (.let x' t' ct' e' k') → Code.Rel R k k' →
      Code.Rel R (.let x t ct e k) (.let x' t' ct' e' k')
  | jp {j ps jc b k ps' jc' b' k'} : R (.jp j ps jc b k) (.jp j ps' jc' b' k') → Code.Rel R b b' → Code.Rel R k k' →
      Code.Rel R (.jp j ps jc b k) (.jp j ps' jc' b' k')
  | jmp {j xs j' xs'} : R (.jmp j xs) (.jmp j' xs') → Code.Rel R (.jmp j xs) (.jmp j' xs')
  | cases {x alts d x' alts' d'} : R (.cases x alts d) (.cases x' alts' d') → alts.map (·.1) = alts'.map (·.1) →
      (∀ i (h : i < alts.length) (h' : i < alts'.length), Code.Rel R alts[i].2 alts'[i].2) →
      (∀ a a', d = some a → d' = some a' → Code.Rel R a a') → d.isSome = d'.isSome →
      Code.Rel R (.cases x alts d) (.cases x' alts' d')
  | ret {x x'} : R (.ret x) (.ret x') → Code.Rel R (.ret x) (.ret x')
  | unreachable : R .unreachable .unreachable → Code.Rel R .unreachable .unreachable
  | inc {x n k x' n' k'} : R (.inc x n k) (.inc x' n' k') → Code.Rel R k k' → Code.Rel R (.inc x n k) (.inc x' n' k')
  | dec {x k x' k'} : R (.dec x k) (.dec x' k') → Code.Rel R k k' → Code.Rel R (.dec x k) (.dec x' k')

inductive Code.Cong (S : Code → Code → Prop) : Code → Code → Prop
  | step {c c'} : S c c' → Code.Cong S c c'
  | refl {c} : Code.Cong S c c
  | «let» {x t ct e k k'} : Code.Cong S k k' → Code.Cong S (.let x t ct e k) (.let x t ct e k')
  | jp {j ps jc b k b' k'} : Code.Cong S b b' → Code.Cong S k k' → Code.Cong S (.jp j ps jc b k) (.jp j ps jc b' k')
  | cases {x alts d alts' d'} : alts.map (·.1) = alts'.map (·.1) →
      (∀ i (h : i < alts.length) (h' : i < alts'.length), Code.Cong S alts[i].2 alts'[i].2) →
      (∀ a a', d = some a → d' = some a' → Code.Cong S a a') → d.isSome = d'.isSome →
      Code.Cong S (.cases x alts d) (.cases x alts' d')
  | inc {x n k k'} : Code.Cong S k k' → Code.Cong S (.inc x n k) (.inc x n k')
  | dec {x k k'} : Code.Cong S k k' → Code.Cong S (.dec x k) (.dec x k')

end Library

section DropRC

@[expose] def Code.dropRC (keep : Expr → Option Expr) (c : Code) : Code := Code.rewrite (ρ := Unit) { node := fun _ _ fc => match fc with
  | .let x t ct e k => match keep e with
    | some e' => .let x t ct e' k
    | none => k
  | .jp j ps _ b k => .jp j ps {} b k
  | .jmp j xs => .jmp j xs
  | .cases x alts d => .cases x alts d
  | .ret x => .ret x
  | .unreachable => .unreachable
  | .inc _ _ k => k
  | .dec _ k => k } () c

attribute [irreducible] Code.dropRC

end DropRC

namespace Pass

@[expose] def scopedScope : Code.Scope (List Var × List (JoinId × Nat)) where
  letK r x _ _ := (x :: r.1, r.2)
  jpBody r j ps _ := (ps.map (·.1) ++ r.1, (j, ps.length) :: r.2)
  jpK r j ps _ := (r.1, (j, ps.length) :: r.2)

@[expose] def ScopedNode (r : List Var × List (JoinId × Nat)) : Code → Prop
  | .let _ _ _ e _ => ∀ y ∈ Expr.vars e, y ∈ r.1
  | .jp .. => True
  | .jmp j xs => (∀ y ∈ xs, y.var ∈ r.1) ∧ r.2.lookup j = some xs.length
  | .cases x .. => x.var ∈ r.1
  | .ret x => x.var ∈ r.1
  | .unreachable => True
  | .inc x .. => x ∈ r.1
  | .dec x .. => x ∈ r.1

@[expose] def unshadowedScope : Code.Scope (List JoinId) where
  jpBody J j _ _ := j :: J
  jpK J j _ _ := j :: J

@[expose] def UnshadowedNode (J : List JoinId) : Code → Prop
  | .jp j .. => j ∉ J
  | .let .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. | .dec .. => True

end Pass

end Hpl

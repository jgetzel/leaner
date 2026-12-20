module

public import Hpl.Sem.Interp

public section

namespace Hpl.Interp

def NumLe : Val → Nat → Prop
  | .box k, u => k ≤ u
  | .int k, u => k.toNat ≤ u
  | .ref _, u => 2 ^ 63 ≤ u
  | _, _ => False

def NatV : Val → Nat → Prop
  | .box k, x => k = x ∧ x < 2 ^ 63
  | .ref _, x => 2 ^ 63 ≤ x
  | _, _ => False

structure ArithSpec (cx : Ctx) : Prop where
  add : ∀ n d env t a b st v st', expr n cx d env t (.prim `Nat.add [a, b]) st = .ok (v, st') →
    ∃ va vb x y, env[a.var]? = some va ∧ env[b.var]? = some vb ∧ NatV va x ∧ NatV vb y ∧ NatV v (x + y)
  sub : ∀ n d env t a b st v st', expr n cx d env t (.prim `Nat.sub [a, b]) st = .ok (v, st') →
    ∃ va vb x y, env[a.var]? = some va ∧ env[b.var]? = some vb ∧ NatV va x ∧ NatV vb y ∧ NatV v (x - y)
  len : ∀ n d env t a st v st', expr n cx d env t (.prim `String.length [a]) st = .ok (v, st') → NumLe v (2 ^ 61)
  ilen : ∀ n d env t a st v st', expr n cx d env t (.prim `String.Internal.length [a]) st = .ok (v, st') → NumLe v (2 ^ 61)

structure CmpSpec (cx : Ctx) : Prop where
  decLt : ∀ n d env t a b st v st' x y, env[a.var]? = some (.box x) → env[b.var]? = some (.box y) → x < 2 ^ 63 → y < 2 ^ 63 →
    expr n cx d env t (.prim `Nat.decLt [a, b]) st = .ok (v, st') → v = .int (if x < y then 1 else 0)
  decLe : ∀ n d env t a b st v st' x y, env[a.var]? = some (.box x) → env[b.var]? = some (.box y) → x < 2 ^ 63 → y < 2 ^ 63 →
    expr n cx d env t (.prim `Nat.decLe [a, b]) st = .ok (v, st') → v = .int (if x ≤ y then 1 else 0)

structure PrimSpec (cx : Ctx) : Prop extends ArithSpec cx, CmpSpec cx

def St.up (st : St) (j : Nat) : St := { st with steps := st.steps + j }

def Le (m m' : M α) : Prop :=
  ∀ st v st' j, m.run st = .ok (v, st') → m'.run (st.up j) = .ok (v, st'.up j)

def PrimOk (p : Prim) : Prop :=
  ∀ ap ap' : Val → List Val → M Val, (∀ f xs, Le (ap f xs) (ap' f xs)) → ∀ args, Le (p ap args) (p ap' args)

end Hpl.Interp

namespace Hpl.Pass
open Hpl.Interp

def obs (cx : Ctx) (r : Run) : Except Err OV × Nat × String × Nat :=
  (r.result, r.panics.size, r.out, if cx.counted then r.leaked else 0)

def Refines (E : Lean.Name → Prop) (A : Lean.Name → List OV → Prop) (cx cx' : Ctx) : Prop :=
  ∀ f args s n, E f → A f args → (run cx f args s n).result matches .ok _ →
    ∃ s' n', obs cx' (run cx' f args s' n') = obs cx (run cx f args s n)

end Hpl.Pass

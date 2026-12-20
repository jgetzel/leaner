module

public import Hpl.Pass.Imply
public import Hpl.Specs.Imply.Sim
public import Hpl.Specs.Pass.Base
import all Hpl.Pass.Imply
public import Hpl.Specs.Lib.Map

@[expose] public section

namespace Hpl.Imply
open Hpl.Interp

def AliasOk (vx vy : Val) : Prop := vx = vy ∨ ∃ n, num vx = some n ∧ num vy = some n

def R (s : Bool) (x y : Nat) : Prop := if s then x < y else x ≤ y

def CmpRes (s : Bool) (vx vz : Val) (bit : UInt64) : Prop :=
  (bit = 0 ∨ bit = 1) ∧
  ((∃ x y, vx = .int x ∧ vz = .int y ∧ (bit = 1 ↔ R s x.toNat y.toNat)) ∨
   (∃ x y, vx = .iw x ∧ vz = .iw y ∧ (bit = 1 ↔ (if s then x < y else x ≤ y))) ∨
   (∃ x y, vx = .box x ∧ vz = .box y ∧ x < 2 ^ 63 ∧ y < 2 ^ 63 ∧ (bit = 1 ↔ R s x y)) ∨
   (∃ x r, vx = .box x ∧ vz = .ref r ∧ x < 2 ^ 63 ∧ bit = 1) ∨
   (∃ r y, vx = .ref r ∧ vz = .box y ∧ y < 2 ^ 63 ∧ bit = 0))

def EqRes (vx vz : Val) (bit : UInt64) : Prop :=
  (bit = 0 ∨ bit = 1) ∧
  ((∃ x y, vx = .int x ∧ vz = .int y ∧ (bit = 1 ↔ x = y)) ∨
   (∃ x y, vx = .iw x ∧ vz = .iw y) ∨
   (∃ x y, vx = .box x ∧ vz = .box y ∧ (bit = 1 ↔ x = y)) ∨
   (∃ x r, vx = .box x ∧ vz = .ref r) ∨ (∃ r y, vx = .ref r ∧ vz = .box y))

def SubRes (vz va vb : Val) : Prop :=
  (∃ x y, va = .int x ∧ vb = .int y ∧ vz = .int (if x ≥ y then x - y else 0)) ∨
  (∃ x y, NatV va x ∧ NatV vb y ∧ NatV vz (x - y)) ∨
  (∃ x y, va = .iw x ∧ vb = .iw y)

structure RelOk (s : Bool) (va vb : Val) : Prop where
  le : ∀ u, NumLe vb u → NumLe va u
  lt : s = true → ∀ u, NumLe vb u → u ≠ 0 → NumLe va (u - 1)
  num : ∀ x y, num va = some x → num vb = some y → R s x y

structure Holds (f : F) (env : Env) : Prop where
  ub : ∀ (x : Var) (u : Nat), f.ub[x]? = some u → ∃ v, env[x]? = some v ∧ NumLe v u
  ex : ∀ (x : Var) (n : Nat), f.ex[x]? = some n → ∃ v, env[x]? = some v ∧ num v = some n
  al : ∀ x y : Var, f.al[x]? = some y → ∃ vx vy, env[x]? = some vx ∧ env[y]? = some vy ∧ AliasOk vx vy
  rel : ∀ (s : Bool) (a b : Var), (s, a, b) ∈ f.rel → ∃ va vb, env[a]? = some va ∧ env[b]? = some vb ∧ RelOk s va vb
  cmp : ∀ (g : Var) (s : Bool) (a b : Var), f.cmp[g]? = some (s, a, b) → ∃ bit vx vz va vb, env[g]? = some (.int bit) ∧ env[a]? = some va ∧
    env[b]? = some vb ∧ AliasOk vx va ∧ AliasOk vz vb ∧ CmpRes s vx vz bit
  eqs : ∀ g a b : Var, f.eqs[g]? = some (a, b) → ∃ bit vx vz va vb, env[g]? = some (.int bit) ∧ env[a]? = some va ∧
    env[b]? = some vb ∧ AliasOk vx va ∧ AliasOk vz vb ∧ EqRes vx vz bit
  subs : ∀ z p q : Var, f.subs[z]? = some (p, q) → ∃ vz vp vq va vb, env[z]? = some vz ∧ env[p]? = some vp ∧
    env[q]? = some vq ∧ AliasOk va vp ∧ AliasOk vb vq ∧ SubRes vz va vb

def Pos (v : Val) : Prop := (∃ n, num v = some n ∧ 1 ≤ n) ∨ ∃ r, v = .ref r

end Hpl.Imply

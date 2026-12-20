module

public import Hpl.Front.IRUtil
public import Hpl.Sem.Interp.Own
public import Hpl.Pass.PassTypes

public section

section

namespace Hpl.Interp
namespace NarrowSound
open Std (HashMap)

inductive FragE : Expr → Prop
  | lit {l : Lit} : Own.FragLit l → FragE (.lit l)
  | var {y : Operand} : FragE (.var y)
  | natSmall {ty : Ty} {y : Operand} : FragE (.natSmall ty y)
  | natBox {y : Operand} : FragE (.natBox y)
  | arith {op : ArithOp} {a b : Operand} : op ≠ .subx → FragE (.arith op a b)
  | natCmp {op : ArithOp} {a b : Operand} {sr : Bool} : FragE (.natCmp op a b sr)
  | call {g : Lean.Name} {ys : List Operand} : FragE (.call g ys)

inductive FragC (D : Lean.Name → Prop) : Code → Prop
  | «let» {x : Var} {t : Place.TL} {ct : Bool} {e : Expr} {k : Code} : FragE e → (∀ g ys, e = .call g ys → D g) → FragC D k →
      FragC D (.let x t ct e k)
  | jp {j : JoinId} {ps : List (Var × Place.TL)} {jc : JpContract} {b k : Code} : FragC D b → FragC D k → FragC D (.jp j ps jc b k)
  | jmp {j : JoinId} {ys : List Operand} : FragC D (.jmp j ys)
  | cases {x : Operand} {alts : List (Nat × Code)} {d : Option Code} :
      (∀ a ∈ alts, FragC D a.2) → (∀ c ∈ d, FragC D c) → FragC D (.cases x alts d)
  | ret {y : Operand} : FragC D (.ret y)
  | unreachable : FragC D .unreachable
  | inc {x : Var} {n : Nat} {k : Code} : FragC D k → FragC D (.inc x n k)
  | dec {x : Var} {k : Code} : FragC D k → FragC D (.dec x k)

def Dc (ix : Ctx) (g : Lean.Name) : Prop := ∃ dg, ix.decls[g]? = some dg

abbrev FSt := Check.Facts.St

def Box (v : Val) (b : Nat) : Prop := ∃ n, v = .box n ∧ n ≤ b
def Wd (v : Val) (b : Nat) : Prop := ∃ w : UInt64, v = .int w ∧ w.toNat ≤ b

def Fact : Bool → Val → Nat → Prop
  | true => Box
  | false => Wd

def Pre (n : Bool) (v : Val) (b : Nat) : Prop := (n = true → b ≤ Hpl.Narrow.smallMaxOn 64) → Fact n v b

def kn : Check.Facts.LK → Bool → Bool
  | .nat, _ => true
  | .word, _ => false
  | .same, n => n

def LinkV (vx vy : Val) (d : Int) (k : Check.Facts.LK) : Prop :=
  ∀ n b, (n = true → b ≤ Hpl.Narrow.smallMaxOn 64) → Fact n vx b → Pre (kn k n) vy (Int.ofNat b + d).toNat

def nv (h : Array Cell) : Val → Option Nat
  | .box n => some n
  | .ref a => match h[a]? with
    | some c => match c.obj with
      | .nat n => if 2 ^ 63 ≤ n then some n else none
      | _ => none
    | none => none
  | _ => none

def rel : ArithOp → Nat → Nat → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | _, a, b => a == b

def relW : ArithOp → UInt64 → UInt64 → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | _, a, b => a == b

def CmpV (h : Array Cell) (env : Env) : ArithOp × Var × Var × Bool → Val → Prop
  | (op, a, b, true), v => ∃ va vb na nb, env[a]? = some va ∧ env[b]? = some vb ∧ nv h va = some na ∧ nv h vb = some nb ∧
      v = .int (if rel op na nb then 1 else 0)
  | (op, a, b, false), v =>
      (∃ wa wb, env[a]? = some (.int wa) ∧ env[b]? = some (.int wb) ∧ v = .int (if relW op wa wb then 1 else 0)) ∨
      ((∃ ia, env[a]? = some (.iw ia)) ∧ (∃ ib, env[b]? = some (.iw ib)) ∧ ∃ w, v = .int w)

structure Holds (s : FSt) (env : Env) (h : Array Cell) : Prop where
  nat : ∀ (x : Var) (b : Nat), s.nat[x]? = some b → ∃ v, env[x]? = some v ∧ Box v b
  word : ∀ (x : Var) (b : Nat), s.word[x]? = some b → ∃ v, env[x]? = some v ∧ Wd v b
  lower : ∀ (x : Var) (b : Nat), s.lower[x]? = some b →
    (∃ n, env[x]? = some (.box n) ∧ b ≤ n) ∨ (∃ w : UInt64, env[x]? = some (.int w) ∧ b ≤ w.toNat)
  cmp : ∀ (x : Var) c, s.cmp[x]? = some c → ∃ v, env[x]? = some v ∧ CmpV h env c v
  links : ∀ (x : Var) l, s.links[x]? = some l → ∀ (y : Var) d k, (y, d, k) ∈ l →
    ∃ vx vy, env[x]? = some vx ∧ env[y]? = some vy ∧ LinkV vx vy d k

def env0 {α : Type} (ps : List (Var × α)) (vs : List Val) : Env := (ps.zip vs).foldl (fun e q => e.insert q.1.1 q.2) {}

def NarrowBug : Err → Prop
  | .bug s => (∃ x : Var, s = s!"natSmall of x_{x}, a big Nat (Narrow proved it small)") ∨
      s = "natCmp: the operand proved small is a big Nat" ∨ (∃ n : UInt64, s = s!"natBox of {n} ≥ 2^63")
  | _ => False

abbrev Safe {α} (m : M α) (st : St) (P : α → St → Prop) : Prop := WP (fun e => ¬ NarrowBug e) m st P

end NarrowSound
end Hpl.Interp
end

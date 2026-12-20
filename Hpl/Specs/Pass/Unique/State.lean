module

public import Hpl.Pass.Unique.State

@[expose] public section

namespace Hpl.Unique

open Std

def StateSpec : Prop :=
  (∀ (n : Nat) (x : Var) (liveAfter : Bool) (busy : LiveSet) (c : Ctx) (s : S),
    tracked c x = false → (consume n x liveAfter busy).exec c s = (.uniq none [], s)) ∧
  (∀ (k : Obs) (x : Var) (v : Seen) (c : Ctx) (s : S),
    ((observe k x v).exec c s).2.seen[(k, x)]? = some (match s.seen[(k, x)]? with | some w => w.join v | none => v)) ∧
  (∀ (a b : Seen), a.join b = b.join a) ∧
  (∀ (a b : Option Spine), (Seen.uniq a).join (.uniq b) = .uniq (if a = b then a else none))

end Hpl.Unique

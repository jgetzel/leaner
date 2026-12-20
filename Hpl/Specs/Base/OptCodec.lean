module

public import Gear.OptCodec
public import Hpl.Base.Options
open Gear

@[expose] public section

namespace Hpl

def OptVal.Lawful (α : Type) [OptVal α] : Prop :=
  (∀ (k : Lean.Name) (v d : α) (o : Lean.Options), OptVal.get (OptVal.put k v o) k d = v) ∧
  (∀ (k k' : Lean.Name) (v d : α) (o : Lean.Options), k ≠ k' → OptVal.get (OptVal.put k v o) k' d = OptVal.get o k' d)

def OptCodecSpec : Prop :=
  OptVal.Lawful Bool ∧ OptVal.Lawful Nat ∧ OptVal.Lawful String ∧ OptVal.Lawful (Option Nat) ∧ OptVal.Lawful (Option String) ∧
  ∀ (c : Options.FrontCfg) (o : Lean.Options), Options.FrontCfg.ofOptions (c.toOptions o) = .ok c

end Hpl

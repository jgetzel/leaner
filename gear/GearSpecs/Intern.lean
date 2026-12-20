module

public import Gear.Intern

@[expose] public section

namespace Gear.Intern

variable {α : Type} [BEq α] [Hashable α]

def Wf (t : Intern α) : Prop := ∀ (a : α) (i : Nat), t.ids[a]? = some i ↔ t.vals[i]? = some a

def InternSpec : Prop :=
  ∀ {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (t : Intern α) (a : α), Wf t →
    Wf (t.intern a).2 ∧ (t.intern a).2.get? (t.intern a).1 = some a ∧
    (∀ i, i < t.size → (t.intern a).2.get? i = t.get? i) ∧
    ((t.intern a).2.intern a).1 = (t.intern a).1 ∧ (t.intern a).2.size ≤ t.size + 1

end Gear.Intern

module

public import Gear.Fresh

public section

namespace Gear.Fresh

def FreshSpec : Prop :=
  ∀ (used : Std.HashSet Lean.Name) (n : Lean.Name), pick used n ∉ used

end Gear.Fresh

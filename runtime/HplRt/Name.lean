module

@[expose] public section

namespace HplRt.Name

def same : Lean.Name → Lean.Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => s == t && same p q
  | .num p m, .num q n => m == n && same p q
  | _, _ => false

def eq (a b : @& Lean.Name) : Bool := a.hash == b.hash && same a b

end HplRt.Name

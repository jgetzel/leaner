module

public import Gear.Bits

public section

namespace Gear.Bits

def BitsSpec : Prop :=
  ∀ (xs : List Nat) (i : Nat), (maskOf xs).testBit i = xs.contains i

end Gear.Bits

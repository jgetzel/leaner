module

public import HplRt.NatMachine

@[expose] public section
namespace HplRt.Nat

abbrev Small (n : Nat) : Prop := limbCount n < 2 ^ 28

end HplRt.Nat

namespace HplRt.Int
open HplRt.Nat

abbrev SmallI (a : Int) : Prop := Small a.natAbs

end HplRt.Int

module

public section

namespace Gear.Bits

def maskOf (xs : List Nat) : Nat := xs.foldl (fun m i => m ||| (1 <<< i)) 0

end Gear.Bits

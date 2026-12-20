module

public import Std.Data.HashSet.Basic
import Std.Data.HashSet.Lemmas

public section

namespace Gear
open Std (HashSet)

def dedup [BEq α] [Hashable α] (xs : List α) : List α := go xs {} []
where
  go : List α → HashSet α → List α → List α
    | [], _, acc => acc.reverse
    | x :: xs, s, acc => if s.contains x then go xs s acc else go xs (s.insert x) (x :: acc)

end Gear

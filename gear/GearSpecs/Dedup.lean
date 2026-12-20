module

public import Gear.Dedup
import all Gear.Dedup

public section

namespace Gear

def DedupSpec : Prop :=
  ∀ {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α] (xs : List α), dedup xs = xs.eraseDups

end Gear

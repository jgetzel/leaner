module

public import Std.Data.HashMap.Lemmas
public import Std.Data.TreeMap.Lemmas

public section

namespace Hpl

namespace HashMap

variable {α β : Type _} [BEq α] [Hashable α] [LawfulBEq α]

section foldl

variable {δ : Type _} (k : δ → α) (g : δ → β)

end foldl

end HashMap

namespace TreeMap

end TreeMap

end Hpl

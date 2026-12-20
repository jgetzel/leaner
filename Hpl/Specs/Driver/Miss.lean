module

public import Hpl.Driver.Miss

public section

namespace Hpl.Miss

def MissSpec : Prop :=
  (∀ s, (Reason.ofId s).id = s) ∧
  (∀ r ∈ Reason.named, Reason.ofId r.id = r)

end Hpl.Miss

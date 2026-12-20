module

public import Hpl.Check.OracleLcnf

public section

namespace Hpl.Oracle

def OracleLcnfSpec : Prop :=
  ∀ target c env acc, acc.size ≤ (callArgTypes target c env acc).size

end Hpl.Oracle

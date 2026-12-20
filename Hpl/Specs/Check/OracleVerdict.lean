module

public import Hpl.Check.OracleVerdict

public section

namespace Hpl.Oracle

def OracleVerdictSpec : Prop :=
  ∀ known found x, x ∈ freshFindings known found →
    x ∈ found ∧ known.contains (findingKey x.1 x.2) = false

end Hpl.Oracle

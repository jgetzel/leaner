module

public import Hpl.Check.OracleGen

public section

namespace Hpl.Oracle

def OracleGenSpec : Prop :=
  Function.Injective G.reseed ∧ (∀ n v, (le n v).length = n)

end Hpl.Oracle

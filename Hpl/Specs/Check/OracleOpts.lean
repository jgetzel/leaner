module

public import Hpl.Check.OracleOpts

public section

namespace Hpl.Oracle

def OracleOptsSpec : Prop :=
  (∀ s : String, '\t' ∉ (esc s).toList) ∧
  (∀ kind site fn kv, (record false kind site fn kv).startsWith "oracle\t")

end Hpl.Oracle

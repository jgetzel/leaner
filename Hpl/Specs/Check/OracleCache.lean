module

public import Hpl.Check.OracleCache

public section

namespace Hpl.Oracle

def OracleCacheSpec : Prop :=
  ∀ x : ByteArray, (blobName x).endsWith s!"-{x.size}"

end Hpl.Oracle

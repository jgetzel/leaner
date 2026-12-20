module

public import Hpl.Check.OraclePlant

public section

namespace Hpl.Oracle

def OraclePlantSpec : Prop :=
  (∀ stage, plantAt none stage = stage.prog) ∧
  (∀ (s : String) (stage : Pipeline.Snap), (s.splitOn ":").head! ≠ stage.name → plantAt (some s) stage = stage.prog)

end Hpl.Oracle

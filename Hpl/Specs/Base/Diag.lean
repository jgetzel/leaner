module

public import Hpl.Base.Diag

public section

namespace Hpl

def DiagSpec : Prop :=
  (∀ i ∈ DiagId.closed, DiagId.ofText? i.text = some i) ∧
  (∀ o, DiagId.ofText? (DiagId.shared o).text = some (.shared o)) ∧
  (∀ k, DiagId.ofText? (DiagId.expect k).text = some (.expect k)) ∧
  (∀ f : Diag.Fix, (f.fields.map (·.1)).Nodup)

end Hpl

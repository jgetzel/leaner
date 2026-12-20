module

public import Hpl.Driver.DriverMain

@[expose] public section

namespace Hpl.Spec.Driver

def DeclaredInputsSpec : Prop :=
  ∀ (T : Type) (lib : LibTable), DeclaredInputs (@Hpl.Driver.runArgs T lib)

end Hpl.Spec.Driver

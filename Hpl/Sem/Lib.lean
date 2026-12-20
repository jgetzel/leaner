module

public import Hpl.Sem.Interp

public section

namespace Hpl
open Interp

structure LibTable where
  prim : Lean.Name → Nat → Option (Prim × Bool)
  natRet : Lean.Name → Bool

def LibTable.empty : LibTable := ⟨fun _ _ => none, fun _ => false⟩

end Hpl

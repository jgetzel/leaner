module

public import Hpl.Front.IR.Code
import Hpl.Front.IR.Made

public section

namespace Hpl.Trmc
def selfTail (r : Var) (t : Ty) : Code → Bool
  | .ret r' => (t matches .obj) && r == r'.var
  | _ => false

def loopName (g : Lean.Name) : Lean.Name := Hpl.Made.trmc.name g
end Hpl.Trmc

module

public import Hpl.Pass.Operands

public section

namespace Hpl

def OperandsSpec : Prop := ∀ e : Expr, e.operands.map (·.1) = e.ops

end Hpl

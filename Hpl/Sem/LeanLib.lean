module

public import Hpl.Sem.Lib
import Hpl.Sem.LeanLib.Table
import Hpl.Sem.LeanLib.Guards

public section

namespace Hpl
open Lean Interp LeanLib

private def guarded (n : Name) (k : Nat) : Option Prim := do
  let (_, g) ← guards.find? (·.1 == n)
  let (p, _) ← tablePrim n k (proofs := true)
  return fun ap args => do
    unless ← g args do bug s!"{n}: precondition of its proof argument does not hold"
    p ap args

def libTable : LibTable where
  prim n k := match tablePrim n k with
    | some r => some r
    | none => guarded n k <&> (·, false)
  natRet n := (tableSig n).any (·.2 == .nat)

end Hpl

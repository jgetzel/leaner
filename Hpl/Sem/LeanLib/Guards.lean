module

public import Hpl.Sem.Interp

public section

namespace Hpl.LeanLib
open Interp

def guards : List (Lean.Name × (List Val → M Bool)) :=
  let strPos (args : List Val) : M Bool := do
    let [s, p, _] := args | return false
    let .str t ← getObj s | return false
    return (← natVal p) < t.utf8ByteSize
  let validChar (args : List Val) : M Bool := do
    let [n, _] := args | return false
    return decide (Nat.isValidChar (← natVal n))
  let below (bound : Nat) (args : List Val) : M Bool := do
    let [n, _] := args | return false
    return (← natVal n) < bound
  let bounded : List (Lean.Name × Nat) := [(``UInt8.ofNatLT, UInt8.size), (``UInt16.ofNatLT, UInt16.size), (``UInt32.ofNatLT, UInt32.size),
    (``UInt64.ofNatLT, UInt64.size), (``USize.ofNatLT, USize.size), (``USize.ofNat32, 4294967296)]
  (`Char.ofNatAux, validChar) :: (`String.Pos.get, strPos) :: bounded.map (fun (n, b) => (n, below b)) ++ Prim.table (· matches .str .getFast | .str .nextFast | .str .getByte) fun r => some (r.name, strPos)

end Hpl.LeanLib

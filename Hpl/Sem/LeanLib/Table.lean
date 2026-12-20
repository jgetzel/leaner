module

import all Hpl.Sem.LeanLib.Table.Imports
public import Hpl.Sem.LeanLib.Kinds
import Hpl.Base.ImportAll
import Hpl.Sem.LeanLib.TableGen

public section

namespace Hpl.LeanLib
open Lean Interp

hpl_check_import_all Init Std Lean

hpl_prim_table

private unsafe def primMap : Std.HashMap Name (String × NonScalar) :=
  primEntries.foldl (fun m (n, s, f) => m.insert n (s, f)) {}

private unsafe def tableSigImpl (n : Name) : Option (Array Arg × K) := primMap[n]?.bind (decSig ·.1)

@[implemented_by tableSigImpl] opaque tableSig (n : Name) : Option (Array Arg × K)

private unsafe def tablePrimImpl (n : Name) (k : Nat) (proofs : Bool := false) : Option (Prim × Bool) := do
  let (ks, rk) ← usableSig k proofs (tableSig n)
  let (_, f) ← primMap[n]?
  return mkLeanPrim n f ks rk

@[implemented_by tablePrimImpl] opaque tablePrim (n : Name) (k : Nat) (proofs : Bool := false) : Option (Prim × Bool)

end Hpl.LeanLib

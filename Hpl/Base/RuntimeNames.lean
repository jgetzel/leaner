module

public import Lean.Data.Name

public section

namespace Hpl

def Startup.toolchain (m : Lean.Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

def maxClosureArgs : Nat := 16

namespace Rt

inductive ApplyEntry
  | n
  | m
  | fixed (arity : Nat)
  deriving DecidableEq, Repr

def ApplyEntry.forArity (arity : Nat) : ApplyEntry :=
  if arity ≤ maxClosureArgs then .fixed arity else .m

def ApplyEntry.leanSym (entry : ApplyEntry) : String :=
  "lean_apply_" ++ match entry with
  | .n => "n"
  | .m => "m"
  | .fixed arity => toString arity

def uncheckedName (base : String) (scalarElems : Bool := false) : String :=
  "hpl_u_" ++ base ++ if scalarElems then "_s" else ""

def noCapacityCheckName (base : String) : String :=
  "hpl_nc_" ++ base

end Rt
end Hpl

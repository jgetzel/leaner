module

public section

namespace Hpl.Fuse

def totalNs : List String := ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize",
  "Float", "Float32", "Bool", "Nat", "Int"]

def inTotalNs (f : Lean.Name) : Bool := match f with | .str p _ => totalNs.contains p.toString | _ => false

end Hpl.Fuse

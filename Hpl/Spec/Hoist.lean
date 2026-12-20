module

public import Hpl.Front.Prim

public section

namespace Hpl.RevPrefix

def sliceOps : List PrimOp := [.arr .arr .extract, .arr .arr .reverse, .arr .arr .append, .arr .arr .push]

def slicePrims : List Lean.Name := Prim.rows.flatMap fun r =>
  if sliceOps.contains r.op then r.names else []

end Hpl.RevPrefix

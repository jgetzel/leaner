module

public import Hpl.Front.IR.Ty
import Hpl.Front.CatchAll

public section

namespace Hpl

def Cont.element : Cont → Ty
  | .arr => .obj
  | .bytes => .u8
  | .floats => .f64

def Ty.arrayExtent (bits : Nat) (el : Ty) : Nat :=
  let bytes := match el.elemPlace with
    | .ptr | .strided _ => bits / 8
    | .contig | .planar | .fixed _ => match el with
      | .struct .. | .sum _ => 1
      | _ => catchall% el.bytesOn (bits / 8)
  (2 ^ bits - 1) / max 1 bytes

def Ty.arraySizeBound (bits : Nat) (el : Ty) : Nat :=
  min (Narrow.smallMaxOn bits) (el.arrayExtent bits)

end Hpl

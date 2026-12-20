module

public import Hpl.Front.IR.Ty

public section

namespace Hpl

def Ty.all : List Ty := [.bool, .u8, .u16, .u32, .u64, .usize, .f64, .f32]

def Ty.leanName : Ty → Lean.Name
  | .bool => `Bool | .u8 => `UInt8 | .u16 => `UInt16 | .u32 => `UInt32
  | .u64 => `UInt64 | .usize => `USize | .f64 => `Float | .f32 => `Float32
  | .obj | .int | .struct .. | .arr _ | .adt _ | .sum _ | .u128 => .anonymous

end Hpl

module
import Leaner.Annot.CLayout

@[c_layout] public structure P where
  x : Float32
  n : UInt16
  deriving Inhabited

@[extern "p_sum_lean", c_ffi p_sum] public opaque pSum (xs : @& Array P) : IO UInt32

public def main : IO Unit := IO.println s!"ffilink {(default : P).n}"

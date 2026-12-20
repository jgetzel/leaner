import Leaner.Annot.CLayout

@[c_layout] structure GP where
  x : Float32
  n : UInt16
  deriving Inhabited

@[extern "gp_sum_lean", c_ffi gp_sum] opaque gpSum (xs : @& Array GP) : IO UInt32

def glueLibSum (n : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:n] do
    s := s * 31 + i.toUInt64 + (default : GP).n.toUInt64
  return s

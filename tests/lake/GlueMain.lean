import GlueLib

@[c_layout] structure GQ where
  y : Float
  m : UInt8
  deriving Inhabited

@[extern "gq_sum_lean", c_ffi gq_sum] opaque gqSum (xs : @& Array GQ) : IO UInt32

def main : IO Unit :=
  IO.println s!"glue {glueLibSum 1000} {(default : GQ).m} {(default : GP).n}"

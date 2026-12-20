import tests.ffi.FfiCLib

def main (args : List String) : IO UInt32 := do
  IO.println (← greet s!"multi {args.length}")
  return 0

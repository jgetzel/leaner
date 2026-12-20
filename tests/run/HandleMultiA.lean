import tests.run.HandleLib

def main (args : List String) : IO UInt32 := do
  IO.println (← roundTrip (args.headD "f"))
  IO.print (← firstLine)
  return 0

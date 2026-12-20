import tests.run.HandleLib

def main (args : List String) : IO UInt32 := do
  let p : System.FilePath := args.headD "f"
  IO.println (← roundTrip p)
  IO.FS.writeFile (p.toString ++ ".m") "main bytes"
  IO.println (← IO.FS.readFile (p.toString ++ ".m"))
  IO.print (← firstLine)
  IO.print (← (← IO.getStdin).getLine)
  return 0

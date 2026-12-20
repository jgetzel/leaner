@[noinline] def roundTrip (p : System.FilePath) : IO String := do
  IO.FS.withFile p .write fun h => h.putStr "lib bytes"
  IO.FS.readFile p

@[noinline] def firstLine : IO String := do (← IO.getStdin).getLine

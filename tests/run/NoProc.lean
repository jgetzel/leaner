def main : IO UInt32 := do
  let o ← IO.Process.output { cmd := "true" }
  IO.println s!"exit {o.exitCode}"
  return 0

def main : IO UInt32 := do
  let t0 ← IO.monoNanosNow
  let t1 ← IO.monoNanosNow
  IO.println s!"clock: {decide (t0 ≤ t1)} {decide (t0 > 0)}"
  return 0

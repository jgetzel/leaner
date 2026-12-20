def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 16777216
  let mut a := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (((i * 7 + 3) % 13).toFloat / 8.0)
  let t0 ← IO.monoNanosNow
  let mut p := (List.replicate n 0.0).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
  let mut run := 0.0
  for i in [0:n] do
    run := run + a[i]!
    p := p.set! i run
  let mut dot := 0.0
  for i in [0:n] do
    dot := dot + a[i]! * p[i]!
  let t1 ← IO.monoNanosNow
  IO.println s!"{dot.toBits} {t1 - t0}"
  return 0

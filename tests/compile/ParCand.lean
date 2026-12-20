def scale (a : FloatArray) (n : Nat) : FloatArray := Id.run do
  let mut b := a
  for i in [0:n] do
    b := b.set! i (b[i]! * b[i]! * 2.0 + b[i]! * 3.0 + 1.0)
  return b

def chain (a : Array UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 1
  for i in [0:a.size] do
    s := (s * (6364136223846793005 : UInt64) + a[i]!) ^^^ (s >>> (7 : UInt64))
  return s

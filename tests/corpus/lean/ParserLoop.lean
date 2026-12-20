def gen (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (n * 10)
  let mut s := seed
  for i in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let mut v := (s >>> 16) % 100000000
    let mut digits : Array UInt8 := #[]
    repeat
      digits := digits.push (48 + (v % 10).toUInt8)
      v := v / 10
      if v == 0 then break
    for d in digits.reverse do
      buf := buf.push d
    buf := buf.push (if i % 4 == 3 then 10 else 32)
  return buf

partial def go (buf : ByteArray) (i : Nat) (sum cur lines : UInt64) : UInt64 × UInt64 :=
  if h : i < buf.size then
    let c := buf.get i h
    if c >= 48 && c <= 57 then go buf (i+1) sum (cur * 10 + (c - 48).toUInt64) lines
    else go buf (i+1) (sum + cur) 0 (if c == 10 then lines + 1 else lines)
  else (sum + cur, lines)

def parse (buf : ByteArray) : UInt64 × UInt64 := go buf 0 0 0 0

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 10000000
  let buf := gen n (n.toUInt64 + 1)
  let t0 ← IO.monoNanosNow
  let (sum, lines) := parse buf
  let t1 ← IO.monoNanosNow
  IO.println s!"{sum * 1000003 + lines} {t1 - t0}"
  return 0

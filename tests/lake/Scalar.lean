import Helper

@[noinline] def arith (x y : UInt64) : UInt64 :=
  if x < y then x * 3 + y / (x % 5) else (x - y) ^^^ (y <<< 3) ||| x / y

@[noinline] def flt (x y : Float) : Float :=
  if x < y then x * 2.5 + Float.sqrt y else if x == y then x / 3.0e-2 else (x - y) * 4

partial def sumLoop (i n acc : UInt64) : UInt64 :=
  if i < n then sumLoop (i + 1) n ((acc ^^^ (i * (7 : UInt64))) + (acc >>> 5)) else acc

mutual
partial def isEven (n : UInt32) : Bool := if n == 0 then true else isOdd (n - 1)
partial def isOdd (n : UInt32) : Bool := if n == 0 then false else isEven (n - 1)
end

@[noinline] def logic (x : UInt8) (c d : Bool) : Bool := (c && x > 3 || !c) != (d || x == 7)

@[noinline] def joinVal (c : Bool) (a b : UInt16) : UInt16 :=
  let y := if c then a * b + 1 else a - b
  let z := y * y + (y >>> 2)
  if z > a then z - a else z + b

@[noinline] def mixed (x : USize) (s : UInt64) (f : Float) : Float :=
  let k := if x > 100 then (x - 100).toUInt64 else s
  k.toFloat * f + f.toUInt64.toFloat

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def tabRun (n : Nat) : UInt64 := Id.run do
  let mut t : Tab := { keys := #[], vals := #[] }
  let mut s : UInt64 := 7
  for _ in [0:n] do
    s := lcg s
    t := t.add ((s >>> 33) % 97) s
  return t.total

def specials : List UInt64 := [0, 1, 2, 3, 5, 7, 255, 65535, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
  0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x8000000000000000,
  0x3FF0000000000000, 0x0000000000000001]

def main : IO Unit := do
  let mut s : UInt64 := 42
  let mut ins : Array (UInt64 × UInt64) := #[]
  for a in specials do
    for b in specials do ins := ins.push (a, b)
  for _ in [0:3000] do
    s := lcg s; let a := s; s := lcg s; ins := ins.push (a, s >>> (a % 64))
  for (a, b) in ins do
    let fa := Float.ofBits a; let fb := Float.ofBits b
    IO.println s!"{a} {b}: {arith a b} {(flt fa fb).toBits} {logic a.toUInt8 (a % 2 == 0) (b % 3 == 0)} \
      {joinVal (b % 2 == 1) a.toUInt16 b.toUInt16} {(mixed a.toUSize b fa).toBits} {isEven (a % 5000).toUInt32}"
  IO.println s!"loop {sumLoop 0 30000000 1}"
  IO.println s!"deep {isEven 3000001} {isOdd 3000001}"
  IO.println s!"helper {step 3 9} {step 9 3} {step 0xFFFFFFFFFFFFFFFF 5}"
  IO.println s!"tab {tabRun 0} {tabRun 50} {tabRun 20000}"

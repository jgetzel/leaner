def pick (n : Nat) (a b : USize) : USize := if n % 2 == 0 then a else b

def shifts (n : Nat) : List USize :=
  let one : USize := 1
  let k : USize := n.toUSize
  [one <<< 31, one <<< 32, one <<< 63, one <<< 64, one <<< (k + 24), one <<< (k + 25), one <<< (k + 56),
   (0xFFFFFFFF : USize) >>> 31, (0xFFFFFFFF : USize) >>> 32, (0xFFFFFFFF : USize) >>> (k + 25),
   ((0 : USize) - 1) >>> 31, ((0 : USize) - 1) >>> 32, ((0 : USize) - 1) >>> 63, ((0 : USize) - 1) >>> (k + 56)]

def wraps (n : Nat) : List USize :=
  let mx : USize := 0xFFFFFFFF
  let z : USize := n.toUSize - 7
  [mx + 1, mx + z + 1, mx * mx, mx * (z + 2), (0 : USize) - 1, z - 1, z - (z + 1) * 3,
   (2^32 : Nat).toUSize, (2^32 + 5 : Nat).toUSize, (2^63 + 9 : Nat).toUSize, (2^64 - 1 : Nat).toUSize, (2^64 + 3 : Nat).toUSize,
   (n + 2^32 - 1).toUSize + 1, (n + 2^33 + 11).toUSize, mx / (z + 2), mx % (z + 3), mx &&& (z + 0xF0F0F0F0), mx ^^^ (z + 0xF0F0F0F0), mx ||| (z + 1)]

def widen (n : Nat) : List Nat :=
  let a := (n + 2^32 - 7).toUSize
  [a.toNat, (a + 8).toNat, a.toUInt32.toNat, (a + 8).toUInt32.toNat, a.toUInt64.toNat, (a - 8).toUInt64.toNat, (n.toUInt64 + 0xFFFFFFFF00000000).toUSize.toNat,
   (0xFFFFFFFFFFFFFFFF : UInt64).toUSize.toNat, (0x1FFFFFFFF : UInt64).toUSize.toNat, (0xFFFFFFFF : UInt32).toUSize.toNat, USize.size, USize.size - 1, (USize.size - 1 : Nat).toUSize.toNat]

def cmps (n : Nat) : List Bool :=
  let a : USize := 4294967295
  let b := a + n.toUSize
  [a < b, a ≤ b, a == b, b < a, a + 1 == 0, b + 1 == 0, a.toNat + 1 < USize.size, decide (a.toNat + 1 = USize.size)]

def acc (xs : Array USize) : USize × USize × USize := Id.run do
  let mut a : USize := 0
  let mut m : USize := 0
  let mut x : USize := 0
  for v in xs do
    a := a + v
    m := m &&& v
    x := x ^^^ v
  return (a, m, x)

def sumTo (n : USize) : USize := Id.run do
  let mut s : USize := 0
  let mut i : USize := 0
  while i < n do
    s := s + (i * 0x10000001)
    i := i + 1
  return s

@[noinline] def andZ (xs : List Nat) : USize := xs.foldr (fun x s => s &&& (x.toUSize ||| 0x80000001)) 0xFFFFFFFF

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat!
  IO.println s!"shifts {shifts n}"
  IO.println s!"wraps {wraps n}"
  IO.println s!"widen {widen n}"
  IO.println s!"cmps {cmps n}"
  let xs : Array USize := (Array.range (n + 3)).map fun i => (0xFFFFFFFF - i.toUSize) * (i.toUSize + 3)
  IO.println s!"acc {acc xs} {xs}"
  IO.println s!"loop {sumTo (n.toUSize * 1000)} {pick n 0xFFFFFFFF (0 - 1)} {pick (n + 1) 0xFFFFFFFF ((0 : USize) - 1)}"
  IO.println s!"foldr {andZ (List.range (n + 40))} {andZ []} {andZ [1]} {andZ (List.range 5)}"
  let arr := Array.replicate (n + 1) (0xFFFFFFFF : USize)
  IO.println s!"arr {arr.size.toUSize + arr[0]!} {arr.usize + 0xFFFFFFFF} {(arr.foldl (· + ·) 0)} {(arr.foldl (· * ·) 3)}"

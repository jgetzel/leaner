structure Body where
  m : Float
  v : Float

def loopArr (a : Array Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  if i < a.size then loopArr a (i + 1) (acc.push (a[i]! + 1)) else acc

def fan (n : Nat) : Array Nat :=
  let a := (Array.range n).map (· * 3)
  let b := loopArr a 0 #[]
  b.push a.size

def energy (e : Float) : List Body → Float
  | [] => e
  | b :: bs => energy (bs.foldl (fun e c => e - b.m * c.m) (e + b.v)) bs

partial def sumTo (n : Nat) (acc : UInt64) : UInt64 := if n == 0 then acc else sumTo (n - 1) (acc + n.toUInt64)

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 5
  IO.println s!"{(fan n).size} {energy 0 [⟨1, 2⟩, ⟨3, 4⟩]} {sumTo n 0}"

structure S where
  x : UInt64
  y : UInt64
  z : UInt64

namespace AdoptLib

def mkS (n : Nat) : Array S := go n #[] where
  go (i : Nat) (a : Array S) : Array S :=
    match i with
    | 0 => a
    | i + 1 => go i (a.push { x := i.toUInt64, y := i.toUInt64 * 3, z := i.toUInt64 * 7 + 1 })

def sumX (a : Array S) : UInt64 := go 0 0 where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then go (i + 1) (acc * 31 + a[i].x) else acc

def mkP (n : Nat) : Array (Nat × Nat) := go n #[] where
  go (i : Nat) (a : Array (Nat × Nat)) : Array (Nat × Nat) :=
    match i with
    | 0 => a
    | i + 1 => go i (a.push (i, i * i + 1))

def sumP (a : Array (Nat × Nat)) : Nat := go 0 0 where
  go (i : Nat) (acc : Nat) : Nat :=
    if h : i < a.size then go (i + 1) ((acc + a[i].1 * a[i].2) % 1000000007) else acc

def sumQ (a : Array (UInt64 × UInt64)) : UInt64 := go 0 0 where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then go (i + 1) (acc * 131 + a[i].1) else acc

end AdoptLib

namespace KeepLib

def dotW (w : Array UInt64) (a : Array (Nat × Nat)) : Nat := go 0 0 where
  go (i : Nat) (acc : Nat) : Nat :=
    if h : i < a.size then go (i + 1) ((acc + a[i].1 * a[i].2 + (w[i]?.getD 1).toNat) % 1000000007) else acc

end KeepLib

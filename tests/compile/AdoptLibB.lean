namespace AdoptLibB

def dotQ (a : Array (UInt64 × UInt64)) : UInt64 := go 0 0 where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then go (i + 1) (acc + a[i].1 * a[i].2) else acc

end AdoptLibB

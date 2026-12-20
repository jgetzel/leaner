@[noinline] def sumA (n : Nat) (k : UInt64) : UInt64 := ((Array.range n).map (·.toUInt64 * k)).foldl (· + ·) 0
@[noinline] def foldA (n : Nat) : Nat := (Array.range n).foldl (fun a i => a * 3 + i) 1
@[noinline] def listA (n : Nat) (k : Nat) : Nat := ((List.range n).map (· * k)).foldl (· + ·) 0

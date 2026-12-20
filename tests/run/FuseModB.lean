@[noinline] def sumB (n : Nat) (a b c : UInt64) : UInt64 := ((Array.range n).map (fun i => i.toUInt64 * a + b)).foldl (fun s x => s ^^^ (x + c)) 7
@[noinline] def foldB (n : Nat) (m : Nat) : Nat := (Array.range n).foldl (fun a i => (a + i * m) % 1000000007) 5
@[noinline] def listB (n : Nat) (a b : Nat) : Nat := ((List.range n).map (fun i => i * a + b)).foldl (fun s x => (s * 31 + x) % 1000000007) 3

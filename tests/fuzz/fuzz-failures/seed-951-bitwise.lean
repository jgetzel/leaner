@[noinline] def g (a b : Bool) : Bool := a || b
@[noinline] def one (x : Nat) : Nat := Nat.bitwise g x 3
@[noinline] def bitG (a b : Bool) : Bool := if a && b then panic! "bitG" else a || b
@[noinline] def bitCount (xs : Array Nat) (f : Bool → Bool → Bool) : Nat := (xs.map (fun x => Nat.bitwise f x 3)).foldl (fun n _ => n + 1) 0
@[noinline] def bitCountG (xs : Array Nat) : Nat := bitCount xs bitG

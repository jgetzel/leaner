@[noinline] def mapped (xs : List Nat) (t : Nat) : Nat := (xs.map (· * 3 + t)).foldr (fun x s => s * 3 % 1000003 + x) 0
@[noinline] def branchy (xs : List Nat) : Nat := xs.foldr (fun x s => if x % 3 == 0 then s * 7 % 1000003 else s + x) 1
@[noinline] def keep (xs : List Nat) (k : Nat) : List Nat := xs.foldr (fun x s => if x % 2 == 0 then (x + k) :: s else s) []

def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  let xs := List.range n
  let ys := keep xs 3
  IO.println s!"{n} {mapped xs 5} {branchy xs} {ys.length} {ys.foldl (· + ·) 0}"

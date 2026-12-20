structure S where
  o : Option String
  k : Nat

@[noinline] def mkS (s : String) (k : Nat) : S := { o := if k % 2 == 0 then some (s ++ "x") else none, k }
@[noinline] def useS (p : S) : Nat := match p.o with | some t => t.length + p.k | none => p.k
@[noinline] def dupS (p : S) : Nat := useS p + useS p
@[noinline] def keep (p : S) (acc : Array S) : Array S := (acc.push p).push p
@[noinline] def wrap (p : S) : Option S := if p.k % 3 == 0 then none else some p
@[noinline] def useW (w : Option S) : Nat := match w with | some p => useS p | none => 1
@[noinline] def dupW (w : Option S) : Nat := useW w + useW w

def main : IO Unit := do
  let mut acc := 0
  let mut arr : Array S := #[]
  for i in [0:100] do
    let p := mkS (toString i) i
    acc := acc + dupS p
    acc := acc + dupW (wrap (mkS (toString i) (i + 1)))
    arr := keep (mkS (toString (i+1)) i) arr
  IO.println acc
  IO.println (arr.foldl (fun a p => a + useS p) 0)

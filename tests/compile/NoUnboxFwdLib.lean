structure Ix where
  cols : Array Nat
  colls : Array Nat

def eqPrefix (cons : Array (Nat × Nat × Nat)) (base : Nat) (ix : Ix) : Array Nat :=
  (List.range ix.cols.size).foldl (fun (acc : Array Nat × Bool) k =>
    if !acc.2 then acc else
    let c := ix.cols.getD k 0
    match cons.find? (fun (s, op, coll) => s == base + c && op == 0 && coll == ix.colls.getD k 0) with
    | some (_, _, e) => (acc.1.push e, true)
    | none => (acc.1, false)) (#[], true) |>.1

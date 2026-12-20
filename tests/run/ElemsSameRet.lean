import Leaner.Annot.Expect
@[expect decl] def mydrop : Nat → List Nat → List Nat
  | 0, l => l
  | _, l@([]) => l
  | n+1, _ :: t => mydrop n t

@[expect run] def main (args : List String) : IO Unit := do
  for k in [0, 1, 3, 5] do
    let r := mydrop (args.length + k) [1, 2, args.length]
    IO.println (match r with | [] => "empty" | _ => s!"nonempty {r}")

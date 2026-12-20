import InPlaceMid

@[noinline] def updateWith (m k : Nat) : Update :=
  if m == k then fun a i => a.set! 0 (i + m)
  else fun a i => a.set! 0 (i * m)

def main (args : List String) : IO Unit := do
  let [mode, m, k, n] := args | throw (IO.userError "usage: InPlaceX MODE M K N")
  let (m, k, n) := (m.toNat!, k.toNat!, n.toNat!)
  let r ← match mode with
    | "xhandoff" => pure (runHandoff m k n)
    | "xmixed" => pure (runMixed (updateWith m k) k n)
    | _ => throw (IO.userError s!"unknown mode {mode}")
  IO.println r

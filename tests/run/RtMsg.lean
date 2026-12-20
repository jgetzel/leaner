def main (args : List String) : IO Unit := do
  match args with
  | ["panic"] => IO.println s!"{([] : List Nat).head!}"
  | _ => throw (IO.userError "boom")

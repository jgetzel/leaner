import Lean.Data.Json

@[noinline] def keys (s : String) : Nat := match Lean.Json.parse s with
  | .ok (.obj kvs) => kvs.size
  | _ => 0

def main : IO Unit := IO.println s!"{keys "{\"a\": 1, \"b\": [2, 3]}"}"

import Lean.Data.Json
structure T where
  id : Nat
  owner : Option String
  deriving Lean.FromJson, Repr
structure D where
  ts : List T := []
  next : Nat := 1
  deriving Lean.FromJson, Repr
def decode (s : String) : Except String D := Lean.Json.parse s >>= Lean.fromJson?
def main : IO Unit := do
  for s in ["{\"ts\":[{\"id\":1,\"owner\":\"a\"},{\"id\":2,\"owner\":null},{\"id\":123456789012345678901234567890}],\"next\":7}",
            "{\"ts\":[],\"next\":0}", "{}", "{\"ts\":[{\"owner\":\"x\"}]}", "{\"ts\":3}", "[", "{\"ts\":[{\"id\":1}],\"next\":\"n\"}"] do
    IO.println (repr (decode s))

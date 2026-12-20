import Leaner.Annot.Expect
abbrev M := StateT (Array UInt64) (Except String)

@[noinline, expect decl] def check1 (i : UInt64) : M Unit := do
  if i == 0xFFFFFFFFFF then throw "big"
  modify (·.push i)

@[noinline, expect decl] def work (n : Nat) : M Unit := do
  for i in [0:n] do
    check1 i.toUInt64

@[noinline, expect decl] def run (n : Nat) : UInt64 :=
  match (work n).run #[] with
  | .ok (_, a) => a.foldl (· + ·) 0
  | .error _ => 0

@[expect run,
  prof "\"event\":\"share-copy\"" × 0,
  prof "\"event\":\"inc\".*\"count\":(10[1-9]|1[1-9]\\d|[2-9]\\d\\d|[1-9]\\d\\d\\d+)," × 0,
  prof "\"event\":\"unique\".*\"count\":([1-9]\\d\\d\\d+),",
  c "hpl_v[0-9]* x_" under "--profile"]
def main : IO Unit := do
  for n in [0, 1, 7, 1000] do IO.println s!"run {n} = {run n}"

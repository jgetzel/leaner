import tests.run.LayoutConstLib
def step (acc : Array UInt64) (i : Nat) : Array UInt64 :=
  if i % 97 == 0 then LayoutConstLib.table
  else if i % 89 == 0 then LayoutConstLib.zero
  else acc.push (acc.foldl (· + ·) i.toUInt64)

def loop : Nat → Array UInt64 → Array UInt64
  | 0, a => a
  | k+1, a => loop k (step a k)

def main (args : List String) : IO Unit := do
  let n := (args.headD "1000").toNat!
  let r := loop n #[]
  IO.println s!"{r.size} {r.foldl (· + ·) 0}"

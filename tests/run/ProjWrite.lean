import tests.run.ProjWriteMid

@[extern "recupd_count"] opaque allocCount (which : UInt8) : IO UInt64

def allocated : IO UInt64 := return (← allocCount 1) + (← allocCount 3)

def fill (l : PwLog) (k : Nat) : IO PwLog := do
  let mut l := l
  for i in [0:k] do
    l := step l i
  return l

def main (args : List String) : IO Unit := do
  let w := 64 + args.length
  let base := PwLog.empty w
  let one := step base 1
  IO.println s!"{one.n} {one.log.size} {one.gen} {base.n} {base.log.size}"
  for k in [1000, 10000] do
    let b0 ← allocated
    let l ← fill (PwLog.empty w) k
    let b1 ← allocated
    let sum := l.pages.foldl (fun a v => a + v.toNat) 0
    IO.println s!"{k} {l.n} {l.log.size} {l.gen} {sum}"
    IO.eprintln s!"bytes {k} {b1 - b0}"

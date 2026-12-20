structure P where
  a : USize
  b : USize
  deriving Inhabited

def mk (n : Nat) : Array P := Id.run do
  let mut xs : Array P := #[]
  for i in [0:n] do
    xs := xs.push { a := i.toUSize * 0x01000193, b := (i.toUSize + 1) ^^^ 0xFFFF0000 }
  return xs

def sweep (xs : Array P) : Array P := Id.run do
  let mut ys := xs
  for i in [0:ys.size] do
    let p := ys[i]!
    ys := ys.set! i { a := p.a + p.b, b := p.a - p.b }
  return ys

def main (args : List String) : IO Unit := do
  let n := args.head!.toNat! + 40
  let xs := mk n
  let zs := mk (n + 3)
  let xs := sweep (sweep xs)
  let zs := sweep zs
  IO.println s!"{xs.foldl (fun s p => s + p.a * 3 + p.b) (0 : USize)} {xs[n-1]!.a} {xs[n-1]!.b} {xs[0]!.b}"
  IO.println s!"{zs.foldl (fun s p => s + p.a * 5 + p.b) (0 : USize)} {zs[n+2]!.a} {zs[n+2]!.b} {zs[0]!.b}"

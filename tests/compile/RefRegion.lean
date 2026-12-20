import tests.compile.RefRegionLib
import Leaner.Annot.Expect

@[noinline] def viaSet (n : Nat) : IO Nat := do
  let r ← IO.mkRef #[]
  fill r n
  let a ← r.get
  return a.size + a.getD (a.size - 1) 0

@[noinline] def viaSwap (n : Nat) : IO Nat := do
  let r ← IO.mkRef #[7]
  let old ← trade r n
  let a ← r.get
  return old.size + old.getD 0 0 + a.size + a.getD (a.size - 1) 0

@[noinline] def viaStash (n : Nat) : IO Nat := do
  let r ← IO.mkRef #[]
  let a := Array.range n
  stash r a
  let b ← r.get
  return a.size + b.size + b.getD (b.size - 1) 0

@[noinline] def viaFresh (n : Nat) : IO Nat := do
  let r ← fresh n
  r.modify (·.push 9)
  let a ← r.get
  return a.size + a.getD (a.size - 1) 0

@[noinline] def viaTwin (n : Nat) : IO Nat := do
  let (r, s) ← twin n
  r.set (n + 5)
  return (← s.get) + (← r.get)

@[noinline] def viaClosure (n k : Nat) : IO Nat := do
  let r ← IO.mkRef #[]
  build r (fun m => (Array.range m).push k) n
  let a ← r.get
  return a.size + a.getD (a.size - 1) 0

@[expect run,
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\tunattributed=0\\trefused=0\\t" under "!"]
def main (args : List String) : IO Unit := do
  let n := 5 + args.length
  IO.println (← viaSet n)
  IO.println (← viaSwap n)
  IO.println (← viaStash n)
  IO.println (← viaFresh n)
  IO.println (← viaTwin n)
  IO.println (← viaClosure n (n + 3))

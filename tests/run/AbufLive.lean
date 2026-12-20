import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline, expect decl] def drop (a : Array Nat) : Nat := (a.push 1).size

@[noinline, expect decl] def copy (a : Array Nat) (n : Nat) : Array Nat := a.set! 0 n

@[expect run, flags "--runtime" "lean", out "^leak 0$"]
def main (args : List String) : IO Unit := do
  let n := args.length + 3
  let s := Array.range (n + 1)
  IO.println s!"{drop (Array.range n)} {s.size}"
  let a ← liveBlocks
  IO.println s!"{(copy s n).toList}"
  let b ← liveBlocks
  IO.println s!"{s.toList}"
  IO.println s!"leak {(b : Int) - a}"

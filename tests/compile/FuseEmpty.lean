import Leaner.Annot.Expect

@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline, expect decl] def collect (xs : Array UInt64) : Nat :=
  let ys := (((#[] : Array UInt64) ++ xs).map (fun (x : UInt64) => x.toNat % 100)).filter (· % 3 != 1)
  let zs := ys.toList
  zs.length + zs.foldl (· + ·) 0

@[expect flags "--runtime" "lean", run, variant "-Z" "disable=lb",
  herr "^fuse\\tcollect\\t.*\\tfused\\t" under "-Z disable=lb --explain",
  out "^leak 0$"]
def main : IO Unit := do
  let round (_ : Unit) : IO Unit := do
    IO.println (collect #[21, 73, 0])
    IO.println (collect #[])
  round ()
  let before ← liveBlocks
  round ()
  IO.println s!"leak {(← liveBlocks) - before}"

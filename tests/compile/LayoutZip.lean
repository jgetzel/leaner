import Leaner.Annot.Expect
def dot (xs ys : Array Float) : Float := (xs.zip ys).foldl (fun s (a, b) => s + a * b) 0.0

def dot2 (xs ys : Array Float) : Float :=
  let ps := xs.zip ys
  ps.foldl (fun s (a, b) => s + a * b) 0.0 + ps.foldl (fun s (a, _) => s + a) 0.0

@[noinline] def copyZip (source : IO.Ref (Array Float)) (dest : IO.Ref (Array (Float × Float))) (n : Nat) : IO Unit := do
  for _ in [:n] do
    let xs ← source.get
    let ys ← source.get
    dest.set (xs.zip ys)

@[expect run,
  record "clone" "Array.zip._redArg._hpl_lib.k*" "Array.zipWithMAux._at_.Array.zip.spec_0._redArg" "cloned" "*",
  c "= hpl_a[0-9]*_push_u\\(" in "^Array\\.zipWithMAux.*\\._hpl_lib\\.k[0-9a-f]+\\._hpl_fast$",
  noc "lean_array_push|lean_alloc_ctor|lean_box_float|hpl_[as][0-9]*_box\\(" in "^Array\\.zipWithMAux.*\\._hpl_lib\\.k[0-9a-f]+\\._hpl_fast$",
  herr "note: Array\\.zip\\._redArg\\._hpl_lib: x_[0-9]+: (box|unbox) " under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let n := (args.headD "2000").toNat!
  let xs := (Array.range n).map (·.toFloat)
  let ys := (Array.range n).map fun i => 2.0 * i.toFloat
  let source ← IO.mkRef xs
  let dest ← IO.mkRef #[]
  copyZip source dest 2
  unless (← dest.get).size == xs.size do throw (IO.userError "zip result has the wrong length")
  let mut s := 0.0
  for k in [0:20] do
    s := s + dot xs ys + dot2 xs ys + k.toFloat
  IO.println s!"{s}"

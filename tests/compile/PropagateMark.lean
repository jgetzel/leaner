import Leaner.Annot.Expect

@[noinline, expect emitted] def relay (xs : @& Array α) (ys : Array β) : Array β :=
  xs.propagateMark ys

@[noinline, expect emitted] def score (xs : Array (String × Nat)) : Nat :=
  xs.foldl (fun k x => k * 31 + x.1.length + x.2) 0

@[noinline, expect emitted] def run (xs : Array String) (ys : Array (String × Nat)) : Nat :=
  let zs := relay xs ys
  score (zs.push ("end", 42)) + 3 * score zs + 7 * score ys + xs.size

@[noinline, expect emitted] def other (a b : ByteArray) (c d : FloatArray) (s t : String) : IO Unit := do
  IO.println ((a.propagateMark b).get! 0, (c.propagateMark d).get! 0, s.propagateMark t)

@[expect run, exec args "x",
  exec args "marked" env "LEAN_ABORT_ON_NONLINEAR=1" exit 1 stderr "markLinear. was used non-linearly",
  c "= lean_array_propagate_mark", c "= lean_sarray_propagate_mark", c "= lean_string_propagate_mark"]
def main (args : List String) : IO Unit := do
  let xs := Array.replicate (1 + args.length) "source"
  let ys := Array.replicate (2 + args.length) ("value", 2^68 + args.length)
  IO.println (run (if args == ["marked"] then xs.markLinear else xs) ys)
  other ⟨#[1]⟩ ⟨#[2]⟩ ⟨#[3.0]⟩ ⟨#[4.0]⟩ "source" "target"

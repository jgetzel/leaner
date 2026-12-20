import Leaner.Annot.Expect
@[expect run,
  record "clone" "main" "List.toArrayImpl" "cloned" "calls List.toArrayImpl._hpl_lib.k*, List.toArrayImpl._hpl_lib.k*, List.toArrayImpl._hpl_lib" × 1,
  record "libret" "List.toArrayImpl._hpl_lib.k*" "Array (Float)" × 1,
  record "libret" "List.toArrayImpl._hpl_lib.k*" "Array (UInt64)" × 1,
  record "clone" "List.toArrayImpl._hpl_lib.k*" "List.lengthTR._redArg" "cloned" "calls List.lengthTR._redArg._hpl_lib" × 2,
  record "clone" "List.toArrayImpl._hpl_lib" "List.lengthTR._redArg" "cloned" "calls List.lengthTR._redArg._hpl_lib" × 1]
def main (args : List String) : IO Unit := do
  let n := (args.headD "3000").toNat!
  let ns : List Nat := List.range n
  let fs : List Float := (List.range n).map (·.toFloat)
  let us : List UInt64 := (List.range n).map (·.toUInt64)
  IO.println s!"{ns.length} {fs.toArray.foldl (· + ·) 0.0} {us.toArray.foldl (· + ·) 0}"

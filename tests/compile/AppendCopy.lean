import tests.compile.AppendCopyLib
import Leaner.Annot.Expect

def grow : Nat → Array UInt64 → Array UInt64
  | 0, a => a
  | n+1, a => grow n (Array.replicate (n % 3) n.toUInt64 ++ a)

@[expect run, flags "--hpli" "{dir}/hpli", exec args "100",
  c "\"fn\":\"Array.append._redArg\",\"kind\":\"copy\"" lib "AppendCopyLib.hpli",
  herr "grow.*keeps|for an argument of `Array.append" under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 100
  let a := grow n #[1, 2, 3]
  IO.println s!"{a.foldl (· + ·) 0} {(padFront a 2).size}"

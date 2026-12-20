import tests.compile.AdoptLib
import tests.compile.AdoptLibB
import Leaner.Annot.Expect

@[noinline] def runOne (f : Array (UInt64 × UInt64) → UInt64) (xs : Array (UInt64 × UInt64)) : UInt64 :=
  f xs

@[noinline] def runSuffix (f : Nat → UInt64 → UInt64) (i : Nat) : UInt64 :=
  f i 7

@[expect run, flags "--runtime" "lean" "--strict" "-Z" "disable=clone" "--hpli" "{dir}/hpli",
  herr "^abi\\.(mismatch|convert)" under "--explain" × 0,
  herr "^soa\tArray \\(Prod UInt64 UInt64\\)\tplanes\tadopted$" under "--explain",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumQ\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\"",
  c "= \\1\\(" bind "AdoptLib.hpli" "\"fn\":\"AdoptLib\\.sumQ\\.go\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\""]
def main (args : List String) : IO Unit := do
  let a := (Array.range (100 + args.length)).map fun i => (i.toUInt64, i.toUInt64)
  IO.println (runOne AdoptLib.sumQ a)
  IO.println (runSuffix (AdoptLib.sumQ.go a) 8)

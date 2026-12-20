import tests.compile.AdoptLib
import tests.compile.AdoptLibB
import Leaner.Annot.Expect

@[expect run, flags "--runtime" "lean" "--strict" "-Z" "disable=clone" "-Z" "disable=stride" "--hpli" "{dir}/hpli",
  c "^soa\tArray \\(Prod UInt64 UInt64\\)\tplanes\t" lib "AdoptLib.notes",
  c "^soa\tArray \\(Prod UInt64 UInt64\\)\tkept\t" lib "AdoptLibB.notes",
  herr "^abi\\.(mismatch|convert)" under "--explain" × 0,
  c "= \\1\\(" bind "AdoptLibB.hpli" "\"fn\":\"AdoptLibB\\.dotQ\",\"kind\":\"refined\".*\"sym\":\"([^\"]*)\"",
  noc "hpl_l_AdoptLib_"]
def main : IO Unit := do
  let a := (Array.range 1000).map fun i => (i.toUInt64, i.toUInt64)
  let b := (Array.range 50).map fun i => (i, i * 2)
  IO.println (AdoptLibB.dotQ a)
  IO.println b[4]!

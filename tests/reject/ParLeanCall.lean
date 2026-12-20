import LeanerPar
import Leaner.Annot.Expect

@[noinline, expect fail "error\\[par\\.call\\] ", flags "--runtime" "lean" "-Z" "disable=clone"]
def leanCall (s : String) (a : FloatArray) : FloatArray := a.parMap fun x => x + (s.splitOn ",").length.toFloat

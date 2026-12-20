import Leaner.Annot.Expect

@[expect src "tests/corpus/real/lean/Ray.lean",
  herr "^sum\t[^\t]+\tx_\\d+\tby-value\tOption Float\t-$" under "--explain",
  herr "^sum\t.*\tkept\t.*\trecursive$" under "--explain",
  herr "^sum\t" under "--explain -Z disable=sum" × 0]
def carrier : Nat := 0

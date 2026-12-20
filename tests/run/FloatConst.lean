import Leaner.Annot.Expect
@[expect emitted] def floatConsts : IO Unit := do
  IO.println (Float.nan.isNaN)
  IO.println (Float.inf.isInf)
  IO.println (decide (Float.inf > 1e300))

@[expect run] def main : IO Unit := floatConsts

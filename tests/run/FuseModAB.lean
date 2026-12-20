import tests.run.FuseModA
import tests.run.FuseModB

def main : IO Unit := do
  IO.println (sumA 1000 3, foldA 50, listA 1000 7)
  IO.println (sumB 1000 5 11 13, foldB 1000 17, listB 1000 19 23)

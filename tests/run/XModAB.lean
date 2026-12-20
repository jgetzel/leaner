import tests.run.XModA
import tests.run.XModB

def main : IO Unit := do
  IO.println (runA 20000)
  IO.println (runB 30000)

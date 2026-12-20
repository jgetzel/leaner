module

import Hpl.Driver.Cli
import Hpl.Check.Cli
import Hpl.Driver.DriverIOImpl
import Hpl.Sem.LeanLib

public section

private def front : Hpl.Driver.FrontEnd where
  run io toolRead lib o c := match c with
    | .hpl c => Hpl.Cli.run io toolRead lib o c
    | .check c => Hpl.CheckCli.run io lib o c

def main (args : List String) : IO UInt32 := do
  let rc ← Hpl.DriverIOImpl.run Hpl.libTable front args
  try (← IO.getStdout).flush catch _ => pure ()
  try (← IO.getStderr).flush catch _ => pure ()
  IO.Process.exit rc.toUInt8

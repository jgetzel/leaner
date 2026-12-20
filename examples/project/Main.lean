module
import Hello.Native

def sumSquares (n : Nat) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [0:n] do
    s := s + i.toUInt64 * i.toUInt64
  return s

public def main : IO Unit := do
  IO.println s!"hello: sum of squares below 1000 = {sumSquares 1000}"
  IO.println s!"raylib: ColorToInt RED = {Hello.colorToInt Hello.red}, Fade(RED, 0.5).a = {(Hello.fade Hello.red 0.5).a}"
  IO.println s!"libpq: version {← Hello.pqLibVersion}, status of a connection to no server = {← Hello.connectStatus "host=/nonexistent dbname=none connect_timeout=1"}"

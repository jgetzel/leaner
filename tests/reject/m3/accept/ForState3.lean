import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def f (n : Nat) : unique ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n * 2)
  let mut x : UInt64 := 12345
  let mut y : UInt64 := 1
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    y := y + x
    b := b.push (x >>> 33).toUInt8
  return b.push y.toUInt8

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  record "unique" "infer" "*" "*" "*x_1:u(0:u,1:u(0:u,1:u))*" "ret=u(0:u,1:u(0:u,1:u))*"]
def main : IO Unit := IO.println (f 100).size

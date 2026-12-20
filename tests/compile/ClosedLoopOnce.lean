import Leaner.Annot.Expect
@[inline] def closedPush (n : UInt8) : FloatArray := (FloatArray.emptyWithCapacity 4).push (Float.sin n.toFloat)
@[inline] def closedRead (n : UInt8) : Float := (#[1, 2, 3][n.toNat % 3]!).toFloat

@[noinline, expect decl,
  c "lean_mk_empty_float_array" in "pushSizes",
  noc "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "pushSizes"]
def pushSizes (n : Nat) : Nat := Id.run do
  let mut as : Array FloatArray := #[]
  for i in [0:n] do
    as := as.push (closedPush i.toUInt8)
  return as.foldl (fun s a => s + a.size) 0

@[noinline, expect decl,
  noc "lean_mk_empty_array_with_capacity" in "readSum",
  c "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "readSum"]
def readSum (n : Nat) : Float := Id.run do
  let mut s : Float := 0
  for i in [0:n] do
    s := s + closedRead i.toUInt8
  return s

@[expect run] def main (args : List String) : IO Unit := do
  IO.println s!"{pushSizes (1000 + args.length)} {readSum (1000 + args.length)}"

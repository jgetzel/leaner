import Leaner.Annot.Expect
@[noinline, expect decl] def fill (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 2
  for i in [0:n] do b := b.push (i * 7).toUInt8
  return b

@[noinline, expect decl] def shared (b : ByteArray) : ByteArray × ByteArray := (b.push 200, b.push 201)

@[noinline, expect decl] def ffill (n : Nat) : FloatArray := Id.run do
  let mut b := FloatArray.emptyWithCapacity 1
  for i in [0:n] do b := b.push (i.toFloat * 0.5)
  return b

@[noinline, expect decl] def fshared (b : FloatArray) : FloatArray × FloatArray := (b.push 1.5, b.push 2.5)

@[noinline, expect decl] def digits (k : Nat) : Array UInt8 := Id.run do
  let mut d : Array UInt8 := #[]
  for i in [0:k] do d := d.push (48 + i.toUInt8)
  return d

@[noinline, expect decl] def revs (k : Nat) : Array UInt8 × Array UInt8 := let d := digits k; (d.reverse, d)

@[expect run] def main (args : List String) : IO UInt32 := do
  let n := 1000 + args.length
  let b := fill n
  IO.println s!"{b.size} {b.data.foldl (fun a x => a + x.toNat) 0}"
  let (p, q) := shared (b.extract 0 3)
  IO.println s!"{p.data} {q.data} {b.size}"
  let f := ffill n
  IO.println s!"{f.size} {f.data.foldl (· + ·) 0}"
  let (p, q) := fshared (ffill 3)
  IO.println s!"{p.data} {q.data}"
  for k in [0, 1, 2, 7, 8, 9, 40] do
    let (r, d) := revs (k + args.length)
    IO.println s!"{r} {d}"
  return 0

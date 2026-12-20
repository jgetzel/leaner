import Leaner.Annot.Expect

structure W where
  f0 : Float
  f1 : UInt8
  f2 : UInt8
  f3 : UInt8
  f4 : UInt8
  f5 : UInt8
  f6 : UInt8
  f7 : UInt8
  f8 : UInt8
  f9 : UInt8
  f10 : UInt8
  f11 : UInt8
  f12 : UInt8
  f13 : UInt8
  f14 : UInt8
  f15 : UInt8
  f16 : UInt8
  f17 : UInt8
  f18 : UInt8
  f19 : UInt8
  f20 : UInt8
  f21 : UInt8
  f22 : UInt8
  f23 : UInt8
  f24 : UInt8
  f25 : UInt8
  f26 : UInt8
  f27 : UInt8
  f28 : UInt8
  f29 : UInt8
  f30 : UInt8
  f31 : UInt8
  f32 : UInt8
  f33 : UInt8
  f34 : UInt8
  f35 : UInt8
  f36 : UInt8
  f37 : UInt8
  f38 : UInt8
  f39 : UInt8
  f40 : UInt8
  f41 : UInt8
  f42 : UInt8
  f43 : UInt8
  f44 : UInt8
  f45 : UInt8
  f46 : UInt8
  f47 : UInt8
  f48 : UInt8
  f49 : UInt8
  f50 : UInt8
  f51 : UInt8
  f52 : UInt8
  f53 : UInt8
  f54 : UInt8
  f55 : UInt8
  f56 : UInt8
  f57 : UInt8
  f58 : UInt8
  f59 : UInt8
  f60 : UInt8
  f61 : UInt8
  f62 : UInt8
  f63 : UInt8
  f64 : UInt16
deriving Inhabited, Repr

def mkW (k : Nat) : W := { (default : W) with f0 := k.toFloat, f1 := k.toUInt8, f40 := 3, f63 := (2 * k).toUInt8, f64 := k.toUInt16 * 300 }

@[expect decl,
  c "^/\\* Array \\(W\\), planar: one plane per field",
  oracle "^oracle\tsummary\t.*\tfailures=0\t" under "!"]
def buildW (n : Nat) : Array W := Id.run do
  let mut a : Array W := Array.mkEmpty 1
  for k in [0:n] do
    a := a.push (mkW k)
  return a

@[expect decl]
def stepW (a : Array W) : Array W := Id.run do
  let mut a := a
  for i in [0:a.size] do
    let w := a[i]!
    a := a.set! i { w with f1 := w.f1 + w.f63, f64 := w.f64 + 1 }
  return a

@[expect decl]
def sumW (a : Array W) : Float := Id.run do
  let mut s := 0
  for i in [0:a.size] do
    s := s + a[i]!.f0 + a[i]!.f1.toFloat + a[i]!.f40.toFloat + a[i]!.f64.toFloat
  return s

@[expect run]
def main (args : List String) : IO UInt32 := do
  let n := 9 + args.length
  let mut w := buildW n
  for _ in [0:3] do
    w := stepW w
  IO.println s!"{sumW w} {w[n - 1]!.f1} {w[2]!.f64} {w[n - 1]!.f40} {w[0]!.f63}"
  let w2 := ((w.push (mkW 50)).swapIfInBounds 0 n).pop
  IO.println s!"{sumW w2} {w2[0]!.f0} {w2.size} {w2[0]!.f64}"
  let w3 := w2 ++ (Array.replicate 3 (mkW 7))
  IO.println s!"{sumW w3} {w3.size} {w3[w3.size - 1]!.f63}"
  return 0

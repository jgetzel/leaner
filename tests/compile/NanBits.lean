import Leaner.Annot.Expect
structure P where
  x : Float
  y : Float32
  n : UInt64

@[noinline, expect decl] def mkP (b : UInt64) (c : UInt32) : P := { x := Float.ofBits b, y := Float32.ofBits c, n := b }
@[noinline, expect decl] def showP (p : P) : String := s!"{p.x.toBits} {p.y.toBits} {p.x.isNaN} {p.y.isNaN} {p.x} {p.y} {p.n}"
@[noinline, expect decl] def swapP (p : P) : P := { p with x := p.y.toFloat, y := p.x.toFloat32 }

@[noinline, expect decl] def viaFloatArray (bs : Array UInt64) : Array UInt64 := Id.run do
  let mut fa : FloatArray := FloatArray.empty
  for b in bs do fa := fa.push (Float.ofBits b)
  let mut out := #[]
  for i in [0:fa.size] do out := out.push (fa.get! i).toBits
  return out

@[noinline, expect decl] def viaArray (bs : Array UInt64) : Array UInt64 :=
  (bs.map Float.ofBits).map Float.toBits

@[noinline, expect decl] def viaArray32 (bs : Array UInt32) : Array UInt32 :=
  (bs.map Float32.ofBits).map Float32.toBits

@[noinline] def pick {α : Type} (b : Bool) (x y : α) : α := if b then x else y
@[noinline, expect decl] def viaBox (b : UInt64) (c : UInt32) (k : Bool) : UInt64 × UInt32 :=
  let x := pick k (Float.ofBits b) 1.5
  let y := pick k (Float32.ofBits c) 2.5
  (x.toBits, y.toBits)

@[noinline, expect decl] def viaOption (b : UInt64) : Option Float := if b == 0 then none else some (Float.ofBits b)
@[noinline, expect decl] def optBits (o : Option Float) : UInt64 := match o with | some x => x.toBits | none => 7

@[noinline, expect decl] def viaList (bs : List UInt64) : List UInt64 := (bs.map Float.ofBits).map Float.toBits

@[noinline, expect decl] def roundTrip (b : UInt64) : UInt64 := (Float.ofBits (Float.ofBits b).toBits).toBits
@[noinline, expect decl] def roundTrip32 (c : UInt32) : UInt32 := (Float32.ofBits (Float32.ofBits c).toBits).toBits

@[noinline, expect decl] def arith (b : UInt64) : String :=
  let x := Float.ofBits b
  s!"{(x + 0.0).toBits} {(x * 1.0).toBits} {(-x).toBits} {x.abs.toBits} {x.toFloat32.toBits} {x.toFloat32.toFloat.toBits} {x == x} {decide (x < x)} {x.toUInt64} {x.sqrt.toBits}"

@[noinline, expect decl] def arith32 (c : UInt32) : String :=
  let x := Float32.ofBits c
  s!"{(x + 0.0).toBits} {(-x).toBits} {x.abs.toBits} {x.toFloat.toBits} {x.toFloat.toFloat32.toBits} {x == x} {x.toUInt32}"

def nanConst : String :=
  let x := Float.ofBits 0x7FF0000000000001
  let y := Float32.ofBits 0x7F800001
  let z := Float.ofBits 0xFFF8000000000000
  s!"{x.toBits} {y.toBits} {z.toBits} {(0.0 / 0.0 : Float).toBits} {(-(0.0 / 0.0 : Float)).toBits} {Float.nan.toBits}"

@[expect run,
  c "^/\\* hpl: mkP \\*/$" × 1,
  c "^(LEAN_EXPORT|static) [a-z0-9_]*\\*? *l_mkP\\(.*\\) *\\{$" × 1]
def main (args : List String) : IO Unit := do
  let z : UInt64 := args.length.toUInt64
  let z32 : UInt32 := args.length.toUInt32
  let bs : Array UInt64 := #[0x7FF0000000000001, 0x7FF4000000000BAD, 0xFFF8000000000000, 0xFFF0000000000001, 0x7FF8000000000123,
    0x7FF8000000000000, 0x7FF0000000000000, 0x3FF8000000000000].map (· + z)
  let cs : Array UInt32 := #[0x7F800001, 0x7FA00BAD, 0xFFC00000, 0xFF800001, 0x7FC00123, 0x7FC00000, 0x7F800000, 0x3FC00000].map (· + z32)
  for i in [0:bs.size] do
    let b := bs[i]!
    let c := cs[i]!
    let p := mkP b c
    IO.println s!"struct {showP p} | {showP (swapP p)}"
    IO.println s!"box {viaBox b c true} {viaBox b c false} {optBits (viaOption b)} {optBits (viaOption z)}"
    IO.println s!"bits {roundTrip b} {roundTrip32 c}"
    IO.println s!"arith {arith b} | {arith32 c}"
  IO.println s!"floatarray {viaFloatArray bs}"
  IO.println s!"array {viaArray bs} {viaArray32 cs}"
  IO.println s!"list {viaList bs.toList}"
  IO.println s!"const {nanConst}"

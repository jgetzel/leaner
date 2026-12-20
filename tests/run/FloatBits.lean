def pats64 : List UInt64 :=
  [0, 0x8000000000000000, 1, 0x000fffffffffffff, 0x3ff0000000000000, 0xbff8000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
   0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000000, 0x7ff0000000000001, 0x7ff4000000000000, 0x7ff8000000000001,
   0xfff0000000000001, 0x7fffffffffffffff, 0xffffffffffffffff, 0x43e0000000000000, 0xc3e0000000000001, 0x4070000000000000,
   0xc060200000000000, 0x41f0000000000000, 0xc1e0000000000001]

def pats32 : List UInt32 :=
  [0, 0x80000000, 1, 0x007fffff, 0x3f800000, 0xbfc00000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001,
   0x7fa00000, 0x7fc00001, 0xff800001, 0x7fffffff, 0xffffffff, 0x5f000000, 0xdf000001, 0x43800000, 0xc3010000, 0x4f800000, 0xcf000001]

def b (x : Bool) : String := if x then "1" else "0"

def f64 (u : UInt64) : String :=
  let f := Float.ofBits u
  s!"{u} {f.toBits} {b f.isNaN}{b f.isInf}{b f.isFinite} {f.toUInt8} {f.toUInt16} {f.toUInt32} {f.toUInt64} {f.toUSize} " ++
  s!"{f.toInt8} {f.toInt16} {f.toInt32} {f.toInt64} {f.toISize} {f.toFloat32.toBits} {(f * 2).toBits} {(-f).toBits} {b (f == f)}"

def f32 (u : UInt32) : String :=
  let f := Float32.ofBits u
  s!"{u} {f.toBits} {b f.isNaN}{b f.isInf}{b f.isFinite} {f.toUInt8} {f.toUInt16} {f.toUInt32} {f.toUInt64} {f.toUSize} " ++
  s!"{f.toInt8} {f.toInt16} {f.toInt32} {f.toInt64} {f.toISize} {f.toFloat.toBits} {(f * 2).toBits} {(-f).toBits} {b (f == f)}"

def main (args : List String) : IO UInt32 := do
  let k := args.length
  for u in pats64 do IO.println (f64 (u ^^^ k.toUInt64))
  for u in pats32 do IO.println (f32 (u ^^^ k.toUInt32))
  let s64 := pats64.foldl (fun s u => s + (Float.ofBits (u ^^^ k.toUInt64)).toBits) 0
  let s32 := pats32.foldl (fun s u => s + (Float32.ofBits (u ^^^ k.toUInt32)).toBits) 0
  IO.println s!"{s64} {s32}"
  return 0

import Leaner.Annot.Expect

@[noinline] def fs (x : Float) : String := x.toString
@[noinline] def fs32 (x : Float32) : String := x.toString

def mix (h : UInt64) (s : String) : UInt64 := s.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) (h * 31 + 7)

def next (x : UInt64) : UInt64 := let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)

def specials : List UInt64 :=
  ([0, 0x8000000000000000, 1, 0x8000000000000001, 0xFFFFFFFFFFFFF, 0x10000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000000, 0x7FF0000000000001, 0x3FF0000000000000,
   0x3FE0000000000000, 0x4330000000000000, 0x4340000000000000, 0x43E0000000000000, 0x3EB0C6F7A0B5ED8D, 0x3EA0C6F7A0B5ED8D] : List UInt64) ++
  (List.range 30).flatMap fun k => let b : UInt64 := UInt64.ofNat (1023 - k) <<< (52 : UInt64); [b, b + 1, b - 1, b ||| 0x8000000000000000]

def specials32 : List UInt32 :=
  ([0, 0x80000000, 1, 0x80000001, 0x7FFFFF, 0x800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00001,
   0x3F800000, 0x4B000000, 0x4B800000] : List UInt32) ++
  (List.range 30).flatMap fun k => let b : UInt32 := UInt32.ofNat (127 - k) <<< (23 : UInt32); [b, b + 1, b - 1, b ||| 0x80000000]

@[expect run,
  variant "--runtime" "hpl" "-Z" "allow-rt",
  herr " rt .*sym=lean_float(32)?_to_string " under "--runtime leaner -Z allow-rt --explain" × 0]
def main (args : List String) : IO Unit := do
  let n := 20000 + args.length
  for b in specials do IO.println s!"{b} {fs (Float.ofBits b)}"
  for b in specials32 do IO.println s!"{b} {fs32 (Float32.ofBits b)}"
  let mut x : UInt64 := 0x9E3779B97F4A7C15
  for blk in [0:20] do
    let mut h : UInt64 := blk.toUInt64
    let mut h32 : UInt64 := blk.toUInt64
    for i in [0:n / 20] do
      x := next x
      let e : UInt64 := (x >>> (52 : UInt64)) % 80
      let b : UInt64 := if i % 3 == 0 then (x &&& 0x800FFFFFFFFFFFFF) ||| ((1023 - 40 + e) <<< (52 : UInt64)) else x
      h := mix h (fs (Float.ofBits b))
      let b32 : UInt32 := if i % 3 == 0 then (x.toUInt32 &&& 0x807FFFFF) ||| ((127 - 20 + (e % 40).toUInt32) <<< (23 : UInt32)) else x.toUInt32
      h32 := mix h32 (fs32 (Float32.ofBits b32))
    IO.println s!"block {blk} {h} {h32}"

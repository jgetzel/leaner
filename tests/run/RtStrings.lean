import Leaner.Annot.Expect

@[noinline] def u8 (s : String) : ByteArray := s.toUTF8
@[noinline] def ofU8 (b : ByteArray) : Option String := String.fromUTF8? b
@[noinline] def valid (b : ByteArray) : Bool := ByteArray.validateUTF8 b
@[noinline] def cmpS (s t : String) : Ordering := compare s t
@[noinline] def ltS (s t : String) : Bool := decide (s < t)
@[noinline] def eqS (s t : String) : Bool := s == t
@[noinline] def cmpB (a b : ByteArray) : Ordering := ByteArray.compare a b
@[noinline] def eqSl (s t : String.Slice) : Bool := s == t
@[noinline] def ltSl (s t : String.Slice) : Bool := decide (s < t)
@[noinline] def cmpSl (s t : String.Slice) : Ordering := compare s t
@[noinline] def starts (s t : String) : Bool := s.startsWith t
@[noinline] def prevP (s : String) (k : Nat) : Nat := (String.Pos.Raw.prev s ⟨k⟩).byteIdx
@[noinline] def validP (s : String) (k : Nat) : Bool := String.Pos.Raw.isValid s ⟨k⟩

@[extern "lean_string_push_cold"] opaque pushColdX (s : String) (c : UInt32) : String
@[extern "lean_string_utf8_next_fast_cold"] opaque nextColdX (i : USize) (c : UInt8) : Nat

def oc : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

def ba (l : List Nat) : ByteArray := ⟨(l.map (·.toUInt8)).toArray⟩

@[expect run,
  variant "--runtime" "hpl" "-Z" "allow-rt",
  herr " rt .*sym=lean_(string_to_utf8|string_from_utf8_unchecked|string_validate_utf8|string_compare|string_lt|string_eq_cold|byte_array_compare|byte_array_lt|string_memcmp|string_memcmp_lt|string_memcmp_compare|string_utf8_prev|string_is_valid_pos|string_push_cold|string_utf8_next_fast_cold) " under "--runtime leaner -Z allow-rt --explain" × 0]
def main (args : List String) : IO Unit := do
  let n := args.length
  let nul := "ab" ++ String.singleton (Char.ofNat 0) ++ "c"
  let words : List String := ["", "a", "ab", "abc", "abd", "abcdefgh", "abcdefghi", "abcdefgh" ++ toString n, "é", "aé", "∀x", "𝒫(A)", "z", "abcdefghijklmnopqrstuvwxyz", "abcdefghijklmnopqrstuvwxyZ", "日本語テキスト", nul]
  for s in words do
    let b := u8 s
    IO.println s!"{b.size} {b.toList} {ofU8 b} {valid b}"
  IO.println (words.map fun s => words.map fun t => (oc (cmpS s t), ltS s t, eqS s t, oc (cmpB (u8 s) (u8 t)), starts s t))
  let sls := words.flatMap fun s => [s.toSlice, s.toSlice.drop 1, s.toSlice.drop (2 + n)]
  IO.println (sls.map fun s => sls.map fun t => (eqSl s t, ltSl s t, oc (cmpSl s t)))
  let bad : List (List Nat) := [[0x80], [0xC0, 0x80], [0xC2], [0xC2, 0x41], [0xE0, 0x80, 0x80], [0xED, 0xA0, 0x80], [0xEF, 0xBF, 0xBF],
    [0xF0, 0x90, 0x80, 0x80], [0xF4, 0x90, 0x80, 0x80], [0xF8, 0x88, 0x80, 0x80, 0x80], [0xFF], [0xF0, 0x9F, 0x98]]
  for l in bad do
    for pre in [0, 1, 7, 8, 9, 15, 16, 17] do
      let b := ba ((List.replicate (pre + n) 0x61) ++ l ++ List.replicate 9 0x62)
      IO.print s!"{valid b}{if valid b then (ofU8 b).map (·.length) else none} "
    IO.println ""
  let long := String.join ((List.range (300 + n)).map fun i => if i % 37 == 5 then "é∀" else "abcdefg")
  IO.println s!"{valid (u8 long)} {(ofU8 (u8 long)).map (·.length)} {long.length} {oc (cmpS long (long ++ "a"))} {eqS long (long ++ "q")}"
  let cs : List UInt32 := [0x41, 0xE9, 0x2200, 0x1D4AB, 0x7A, 0x7FF, 0x800, 0xFFFF, 0x10000]
  let base := "x" ++ toString n
  let grown := (List.range 40).foldl (fun s i => pushColdX s (cs[i % cs.length]?.getD 0x41)) base
  let shared := pushColdX base 0x2200
  IO.println s!"{grown} {grown.length} {grown.utf8ByteSize} {shared} {base} {shared.length} {shared.utf8ByteSize}"
  IO.println ((List.range 256).map fun c => nextColdX (5 + n).toUSize c.toUInt8)
  for s in ["", "a", "aé", "∀x", "𝒫(A)", "日本語"] do
    IO.println s!"{(List.range (s.utf8ByteSize + 3)).map fun k => (prevP s k, validP s k)} {prevP s (2 ^ 64 + n)} {validP s (2 ^ 64 + n)}"

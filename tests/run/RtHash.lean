import Leaner.Annot.Expect
import Std.Data.HashMap

@[extern "lean_nat_hash"] opaque natHash (n : @& Nat) : UInt64

@[noinline] def hs (s : String) : UInt64 := s.hash
@[noinline] def hb (b : ByteArray) : UInt64 := b.hash
@[noinline] def hn (n : Nat) : UInt64 := natHash n

@[expect run,
  variant "--runtime" "hpl" "-Z" "allow-rt",
  herr " rt .*sym=lean_(string_hash|byte_array_hash|nat_big_hash) " under "--runtime leaner -Z allow-rt --explain" × 0]
def main (args : List String) : IO Unit := do
  let n := args.length
  let src := (List.range 48).foldl (fun s i => s.push (if i % 5 == 3 then 'é' else if i % 11 == 7 then '∀' else Char.ofNat (97 + (i * 7 + n) % 26))) ""
  IO.println ((List.range 49).map fun k => (k, hs (String.ofList (src.toList.take k))))
  let bytes (k : Nat) : ByteArray := ⟨(Array.range k).map fun i => (i * 37 + 200 + n).toUInt8⟩
  IO.println ((List.range 41).map fun k => hb (bytes k))
  IO.println (hb (bytes 100000), hs (String.ofList (List.replicate 100003 'x')))
  let big : List Nat := [0, 7 + n, 2 ^ 63 - 1, 2 ^ 63 + n, 2 ^ 64 - 1, 2 ^ 64 + n, 2 ^ 64 * (5 + n), 2 ^ 128 + 12345, 3 ^ 100 + n, 2 ^ 1000 - 1]
  IO.println (big.map hn)
  let m : Std.HashMap String Nat := (List.range 300).foldl (fun m i => m.insert s!"key{i * 31 + n}" i) {}
  IO.println (m.toList.take 40)

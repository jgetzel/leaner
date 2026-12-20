module

import all Gear.Codec

public section

namespace Gear.Cache

def header (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216),
     UInt8.ofNat (n / 4294967296), UInt8.ofNat (n / 1099511627776), UInt8.ofNat (n / 281474976710656),
     UInt8.ofNat (n / 72057594037927936)]⟩

def entry (k v : ByteArray) : ByteArray :=
  if k.size < 2^64 then header k.size ++ k ++ v else .empty

def lead (e : ByteArray) : Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7].foldr (fun i n => (e.get! i).toNat + 256 * n) 0

@[inline] private def getItemOf (expected : Option Nat) : Codec.Dec ByteArray := do
  let h ← Codec.getBytes 8
  match expected with
  | none => Codec.getBytes (lead h)
  | some n => if n < 2^64 ∧ h = header n then Codec.getBytes n else Codec.Dec.fail

private def getItem := getItemOf none

def hit? (k e : ByteArray) : Option ByteArray := do
  let (key, i) ← getItemOf (some k.size) e 0
  if key = k then some (e.extract i e.size) else none

def unpair (e : ByteArray) : Option (ByteArray × ByteArray) := do
  let (key, i) ← getItem e 0
  return (key, e.extract i e.size)

def entry2 (k r a v : ByteArray) : ByteArray := entry k (entry r (entry a v))

def hit2? (k : ByteArray) (ask : ByteArray → ByteArray) (e : ByteArray) : Option ByteArray := do
  let (r, inner) ← unpair (← hit? k e)
  hit? (ask r) inner

def parts (ps : Array (ByteArray × ByteArray)) : ByteArray :=
  ps.foldl (fun acc (n, x) => acc ++ entry (entry n x) .empty) .empty

private def itemsFrom (s : ByteArray) (i : Nat) (acc : Array ByteArray) : Array ByteArray :=
  match _h : getItem s i with
  | some (it, j) => itemsFrom s j (acc.push it)
  | none => acc
termination_by s.size - i
decreasing_by
  simp only [getItem, getItemOf, bind, Codec.Dec.bind, Codec.getBytes] at _h
  split at _h <;> simp_all <;> omega

def items (s : ByteArray) (acc : Array ByteArray := #[]) : Array ByteArray := itemsFrom s 0 acc

end Gear.Cache

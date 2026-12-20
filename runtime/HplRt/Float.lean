module

public import HplRt.Fmt

@[expose] public section

namespace HplRt.Float

def fixedAbsNat (m k : Nat) : Nat :=
  let p := m * 1000000
  let q := p >>> k
  let r := p - (q <<< k)
  let h := 1 <<< k
  if 2 * r > h || (2 * r == h && q % 2 == 1) then q + 1 else q

def fixedAbs (m k : Nat) : Nat :=
  if m ≥ 2 ^ 53 || (64 ≤ k && k < 74) then fixedAbsNat m k
  else if k ≥ 74 then 0
  else
    let ku := k.toUInt64
    let mu := m.toUInt64
    let f := mu &&& ((1 <<< ku) - 1)
    let (q, r) : UInt64 × UInt64 :=
      if k ≤ 44 then
        let p := f * (1000000 : UInt64)
        (p >>> ku, p &&& ((1 <<< ku) - 1))
      else
        let lo32 : UInt64 := 0xFFFFFFFF
        let w32 : UInt64 := 32
        let c : UInt64 := 1000000
        let b := (f &&& lo32) * c
        let hi := (f >>> w32) * c + (b >>> w32)
        let s := ku - w32
        (hi >>> s, ((hi &&& ((1 <<< s) - 1)) <<< w32) ||| (b &&& lo32))
    let half : UInt64 := if k == 0 then 0 else 1 <<< (ku - 1)
    let q := if r > half || (r == half && k != 0 && q % 2 == 1) then q + 1 else q
    (mu >>> ku).toNat * 1000000 + q.toNat

def pushDigits (s : String) (f p : Nat) : Nat → String
  | 0 => s
  | k + 1 => pushDigits (s.push (Fmt.digitChar (f / p % 10))) f (p / 10) k

def fixed (neg : Bool) (m s k : Nat) : String :=
  let n := if k ≤ s then (m <<< (s - k)) * 1000000 else fixedAbs m (k - s)
  let s := if neg then "-" else ""
  pushDigits ((s ++ Fmt.decimal (n / 1000000)).push '.') (n % 1000000) 100000 6

def ofParts (neg : Bool) (ex fr : Nat) (expBits fracBits : Nat) : String :=
  let bias := (1 <<< (expBits - 1)) - 1
  if ex == (1 <<< expBits) - 1 then (if fr != 0 then "NaN" else if neg then "-inf" else "inf")
  else if ex == 0 then fixed neg fr 1 (bias + fracBits)
  else fixed neg (fr + (1 <<< fracBits)) ex (bias + fracBits)

def toString (x : Float) : String :=
  let b := x.toBits
  ofParts (b >>> 63 == 1) ((b >>> 52) &&& 0x7FF).toNat (b &&& 0xFFFFFFFFFFFFF).toNat 11 52

def toString32 (x : Float32) : String :=
  let b := x.toBits
  ofParts (b >>> 31 == 1) ((b >>> 23) &&& 0xFF).toNat (b &&& 0x7FFFFF).toNat 8 23

def FloatSpec : Prop :=
  (∀ m k : Nat, fixedAbs m k = fixedAbsNat m k) ∧
  (∀ m k : Nat, 2 * fixedAbs m k * 2 ^ k ≤ 2 * (m * 10 ^ 6) + 2 ^ k ∧ 2 * (m * 10 ^ 6) ≤ 2 * fixedAbs m k * 2 ^ k + 2 ^ k ∧
    (2 * (m * 10 ^ 6) + 2 ^ k = 2 * fixedAbs m k * 2 ^ k ∨ 2 * (m * 10 ^ 6) = 2 * fixedAbs m k * 2 ^ k + 2 ^ k → fixedAbs m k % 2 = 0)) ∧
  (∀ (neg : Bool) (m s k : Nat), ∃ n : Nat,
    (k ≤ s → n = m * 2 ^ (s - k) * 10 ^ 6) ∧ (s < k → n = fixedAbs m (k - s)) ∧
    fixed neg m s k = (if neg then "-" else "") ++ Fmt.decimal (n / 10 ^ 6) ++ "." ++
      String.ofList (List.replicate (6 - (Fmt.decimal (n % 10 ^ 6)).length) '0') ++ Fmt.decimal (n % 10 ^ 6)) ∧
  (∀ x : Float, toString x = ofParts (x.toBits >>> 63 == 1) ((x.toBits >>> 52) &&& 0x7FF).toNat (x.toBits &&& 0xFFFFFFFFFFFFF).toNat 11 52) ∧
  (∀ (neg : Bool) (fr : Nat), fr ≠ 0 → ofParts neg (2 ^ 11 - 1) fr 11 52 = "NaN" ∧ ofParts neg (2 ^ 8 - 1) fr 8 23 = "NaN") ∧
  (∀ neg : Bool, ofParts neg (2 ^ 11 - 1) 0 11 52 = (if neg then "-inf" else "inf") ∧ ofParts neg (2 ^ 8 - 1) 0 8 23 = (if neg then "-inf" else "inf"))

end HplRt.Float

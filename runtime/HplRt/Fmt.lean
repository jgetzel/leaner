module

@[expose] public section

namespace HplRt.Fmt

def digitChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def decimal (n : Nat) (acc : String := "") : String :=
  let acc := (digitChar (n % 10)).toString ++ acc
  if n < 10 then acc else decimal (n / 10) acc

def numDigits (v : Nat) : Nat := if v < 10 then 1 else numDigits (v / 10) + 1

def log2N (n : Nat) : Nat := if n < 2 then 0 else log2N (n / 2) + 1

def zeros : Nat → String → String
  | 0, s => s
  | n + 1, s => zeros n (s.push '0')

def fracOf (s : String) (d1 d2 : Nat) : String :=
  if d2 != 0 then (s.push (digitChar d1)).push (digitChar d2) else if d1 != 0 then s.push (digitChar d1) else s

def fmtG3 (num den : Nat) : String :=
  if num == 0 then "0" else
  let dn := numDigits num
  let dd := numDigits den
  let ge := if dn ≥ dd then num ≥ den * 10 ^ (dn - dd) else num * 10 ^ (dd - dn) ≥ den
  let eB := if ge then dn + 400 - dd else dn + 399 - dd
  let (n, d) := if 402 ≥ eB then (num * 10 ^ (402 - eB), den) else (num, den * 10 ^ (eB - 402))
  let m := n / d
  let r := n % d
  let m := m + (if 2 * r > d || (2 * r == d && m % 2 == 1) then 1 else 0)
  let (m, eB) := if m == 1000 then (100, eB + 1) else (m, eB)
  let d0 := m / 100
  let d1 := (m / 10) % 10
  let d2 := m % 10
  let neg := eB < 400
  let a := if neg then 400 - eB else eB - 400
  let frac := d1 != 0 || d2 != 0
  if (neg && a > 4) || (!neg && a ≥ 3) then
    let s := "".push (digitChar d0)
    let s := if frac then fracOf (s.push '.') d1 d2 else s
    let s := (s.push 'e').push (if neg then '-' else '+')
    (if a < 10 then s.push '0' else s) ++ decimal a
  else if neg then fracOf ((zeros (a - 1) "0.").push (digitChar d0)) d1 d2
  else if a == 2 then ((("".push (digitChar d0)).push (digitChar d1)).push (digitChar d2))
  else if a == 1 then
    let s := ("".push (digitChar d0)).push (digitChar d1)
    if d2 != 0 then (s.push '.').push (digitChar d2) else s
  else
    let s := "".push (digitChar d0)
    if frac then fracOf (s.push '.') d1 d2 else s

def toDouble (num den : Nat) : Nat × Nat :=
  let q (sB : Nat) : Nat × Nat := if sB ≥ 1100 then (num * 2 ^ (sB - 1100), den) else (num, den * 2 ^ (1100 - sB))
  let sB := 1152 + log2N den - log2N num
  let sB := if (q sB).1 / (q sB).2 < 2 ^ 52 then sB + 1 else sB
  let (n, d) := q sB
  let m := n / d
  let r := n % d
  let m := m + (if 2 * r > d || (2 * r == d && m % 2 == 1) then 1 else 0)
  if m == 2 ^ 53 then (2 ^ 52, sB - 1) else (m, sB)

def dblExact (m sB : Nat) : Nat × Nat := if sB ≥ 1100 then (m, 2 ^ (sB - 1100)) else (m * 2 ^ (1100 - sB), 1)

def timeText (dt : UInt64) : String :=
  if dt == 0 then "0ms" else
  let (m1, s1) := toDouble dt.toNat 1000000000
  let (n1, d1) := dblExact m1 s1
  if n1 < d1 then
    let (m2, s2) := toDouble (n1 * 1000) d1
    let (n2, d2) := dblExact m2 s2
    fmtG3 n2 d2 ++ "ms"
  else fmtG3 n1 d1 ++ "s"

def FmtSpec : Prop := ∀ n : Nat, n < 10 → (digitChar n).toNat = 48 + n

end HplRt.Fmt

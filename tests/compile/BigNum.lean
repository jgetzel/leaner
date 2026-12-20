import Leaner.Annot.Expect
def step (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def gen (s : UInt64) (k : Nat) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:k] do
    s := step s
    let x := match (s >>> 60).toNat with
      | 0 => 0
      | 1 => 0xFFFFFFFFFFFFFFFF
      | 2 => 1
      | 3 => 0x8000000000000000
      | _ => step s
    n := n * 2 ^ 64 + x.toNat
  return (n, s)

def sizes : List Nat := [0, 1, 2, 3, 5, 8, 13, 17, 33, 64, 70]

def borders : List Nat :=
  [0, 1, 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 127, 2 ^ 128 - 1,
   2 ^ 128, 2 ^ 192 - 2 ^ 64, 3 * 2 ^ 126]

def mixh (h x : Nat) : Nat := (h * 1000003 + x) % 2305843009213693951

def natOps (a b : Nat) : List Nat :=
  [a + b, a * b, a - b, b - a, a / b, a % b, b / (a + 1), b % (a + 1), a &&& b, a ||| b, a ^^^ b, a >>> (b % 300), a <<< (b % 300),
   if a == b then 1 else 0, if a < b then 1 else 0, if a ≤ b then 1 else 0, Nat.gcd a b, Nat.log2 a, a.succ,
   (a.toUInt64).toNat, a.toUSize.toNat, a.toUInt32.toNat, a.toUInt16.toNat, a.toUInt8.toNat]

def intOps (a b : Int) : List Int :=
  [a + b, a * b, a - b, -a, a / b, a % b, Int.tdiv a b, Int.tmod a b, Int.fdiv a b, Int.fmod a b, a.toNat, a.natAbs,
   if a == b then 1 else 0, if a < b then 1 else 0, if a ≤ b then 1 else 0, if 0 ≤ a then 1 else 0, a.toInt64.toInt, a.toInt32.toInt,
   a.toInt16.toInt, a.toInt8.toInt, a.toISize.toInt, a * b / b, (a * b).ediv a, Int.ediv a 7, Int.emod a (-7)]

@[expect run, flags "--runtime" "lean",
  variant "-Z" "bignum=lean",
  variant "-Z" "bignum=gmp",
  variant "--split" "3" "-Z" "bignum=lean",
  noobj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)" under "-Z bignum=lean",
  noobj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)" under "-Z bignum=gmp",
  obj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)"]
def main : IO Unit := do
  let mut s : UInt64 := 12345
  let mut nums : Array Nat := borders.toArray
  for k in sizes do
    for _ in [0:3] do
      let (n, s') := gen s k
      s := s'
      nums := nums.push n
  IO.println s!"{nums.size} numbers, {nums.foldl (fun h x => mixh h x) 0}"
  let mut h := 0
  let mut hi := 0
  for a in nums do
    for b in nums do
      let hs := (natOps a b).foldl mixh 0
      h := mixh h hs
      for (x, y) in [((a : Int), (b : Int)), (-(a : Int), (b : Int)), ((a : Int), -(b : Int)), (-(a : Int), -(b : Int))] do
        hi := (intOps x y).foldl (fun h v => mixh h v.natAbs + (if v < 0 then 1 else 0)) hi
  IO.println s!"nat {h}"
  IO.println s!"int {hi}"
  let (x, s2) := gen s 9
  let (y, _) := gen s2 4
  IO.println s!"{x}\n{y}\n{x / y}\n{x % y}\n{x * y}\n{x <<< 130}\n{x >>> 70}\n{Nat.gcd (x * 6) (y * 4)}"
  IO.println s!"{-(x : Int) / y} {-(x : Int) % y} {Int.tdiv (-(x : Int)) y} {Int.tmod (-(x : Int)) y} {((-(x : Int)) * y).toNat}"
  let v := 2 ^ 127 + 2 ^ 64 - 1
  let u := v * (2 ^ 64 - 1) + v - 1
  IO.println s!"{u / v} {u % v} {(u * 2 ^ 64 + 5) / v} {(u * 2 ^ 64 + 5) % v}"
  let w := (2 ^ 64 - 1) * 2 ^ 128 + (2 ^ 64 - 1) * 2 ^ 64
  IO.println s!"{w / (2 ^ 128 - 1)} {w % (2 ^ 128 - 1)} {(w * 2 ^ 64) / (2 ^ 127 + 1)} {(w * 2 ^ 64) % (2 ^ 127 + 1)}"
  IO.println s!"{(3 : Nat) ^ 200} {(2 ^ 70 : Nat) ^ 5} {Nat.pow 0 (2 ^ 70)} {Nat.pow 1 (2 ^ 70)} {Nat.log2 (3 ^ 200)}"
  IO.println s!"{Nat.powMod (3 ^ 50) (2 ^ 80 + 1) (2 ^ 100 + 7)} {Nat.powMod 7 0 1} {Nat.powMod 7 5 0}"
  IO.println s!"{123456789012345678901234567890123456789 + 1} {(-98765432109876543210987654321 : Int) - 1}"
  IO.println s!"{(2 ^ 100 : Nat) >>> (2 ^ 64)} {(2 ^ 100 : Nat) >>> (2 ^ 70)} {(5 : Nat) >>> (2 ^ 64)} {(2 ^ 100 : Nat) >>> 6400}"
  IO.println s!"{(1 : Nat) <<< 63} {(1 : Nat) <<< 64} {(2 ^ 62 : Nat) <<< 1} {(2 ^ 62 - 1 : Nat) <<< 1} {(0 : Nat) <<< (2 ^ 70)}"
  for v in [2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64] do
    let v : Int := v
    IO.println s!"{v + 1} {v - 1} {-v} {-v - 1} {(-v) * 2} {v * -1 + v} {(-v - 1) / 2} {(-v) % 3} {(v * v) / (-v)} {Int.toNat (-v * v)}"
  IO.println s!"{Int.ofNat (2 ^ 64) - Int.ofNat (2 ^ 64 + 3)} {(Int.negSucc (2 ^ 64)).natAbs} {(-(2 ^ 64 : Int)).toInt64} {(2 ^ 63 : Int).toInt64}"

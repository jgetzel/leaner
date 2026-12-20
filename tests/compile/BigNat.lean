import Leaner.Annot.Expect

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fib (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return a

def mix (xs : List Nat) : Nat := xs.foldl (fun acc x => acc * 3 + x * x - acc / 7) 1

@[expect run, flags "--runtime" "lean",
  variant "-Z" "bignum=lean",
  variant "-Z" "bignum=gmp",
  noobj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)" under "-Z bignum=lean",
  noobj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)" under "-Z bignum=gmp",
  obj " lean_(nat_big_|int_big_|big_|cstr_to_|nat_shiftl|nat_pow|nat_powmod|nat_gcd|nat_log2|nat_overflow_mul|[a-z0-9]*_of_big_)"]
def main (args : List String) : IO Unit := do
  let k := args.length
  let f := fact (60 + k)
  IO.println s!"{f}"
  IO.println s!"{fib (300 + k)}"
  IO.println s!"{f - fact (59 + k)} {fact (59 + k) - f}"
  IO.println s!"{f == fact 60} {decide (f < fact (61 + k))} {decide (fact (61 + k) ≤ f)} {decide (f = f + 1)}"
  IO.println s!"{(f + 12345).toUInt64} {(f * 7).toUSize} {(f + 3).toUInt32} {(f + 9).toUInt8}"
  IO.println s!"{(2^64 + 5 + k : Nat) * (2^64 + 7)} {(2^63 + k : Nat) + 2^63} {(2^63 + k : Nat) * 2}"
  IO.println s!"{mix (List.range (200 + k))}"
  IO.println s!"{((18446744073709551615 : UInt64) - k.toUInt64).toNat + 1} {USize.toNat (18446744073709551615 - k.toUSize)}"
  let big := (List.range (100 + k)).foldl (fun a i => a * (i + 2) + 1) 1
  IO.println s!"{big % 1000000007} {big / fact (30 + k)}"

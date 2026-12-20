import Leaner.Annot.Expect
@[noinline, expect decl,
  c "hpl_a\\d+_push",
  c "hpl_i_box",
  c "hpl_i_add\\(x_",
  noc "lean_int_(add|sub|mul|neg|dec_lt)\\(x_",
  c "lean_int_add\\(x_" under "--decl prims --decl allPairs --decl walk --decl grow --decl pairs --decl divs --decl divAll --decl convs --decl convAll -Z disable=int",
  noc "hpl_i_add\\(x_" under "--decl prims --decl allPairs --decl walk --decl grow --decl pairs --decl divs --decl divAll --decl convs --decl convAll -Z disable=int",
  c "hpl_i_ediv\\(x_",
  c "hpl_i_emod\\(x_",
  c "hpl_i_int8_of_int\\(x_",
  noc "lean_int_(ediv|emod|div|mod)\\(x_",
  hout "^tests/compile/Int\\.lean:[0-9:]* site grow\\._hpl_fast#[0-9]* bignum [a-z-]* Int\\.mul c=lean_int_mul origin-fn=grow$" under "--report --only site --decl grow",
  prof "\"event\":\"exec\",\"fn\":\"grow[^\"]*\",\"kind\":\"bignum\".*\"count\":[1-9]",
  prof "\"event\":\"slow\",\"fn\":\"grow[^\"]*\",\"kind\":\"bignum\".*\"count\":[1-9]",
  prof "\"event\":\"slow\",\"fn\":\"walk[^\"]*\",\"kind\":\"bignum\"" × 0]
def mk (x : UInt64) : Int := Int.ofNat x.toNat - 7
@[noinline, expect decl]
def neg (n : Nat) : Int := Int.negSucc n
@[noinline, expect decl]
def lit (b : Bool) : Int := if b then -5 else 12345678901234567890123456789
@[noinline, expect decl]
def sumI (n : Nat) (i : Nat) (acc : Int) : Int :=
  if i < n then sumI n (i + 1) (acc + (if i % 3 == 0 then Int.negSucc i else Int.ofNat i)) else acc
termination_by n - i
@[noinline, expect decl]
def arrs (n : Nat) : Array Nat := #[n, n + 1, 3] ++ (Array.mk [n, 7]) ++ #[]
@[noinline, expect decl]
def arrSum (n : Nat) : Nat := (arrs n).foldl (· + ·) 0
def vals : Array Int :=
  let b : List Int := [0, 1, 2^31 - 1, 2^31, 2^62 - 1, 2^62, 2^63 - 1, 2^63, 2^64, 3000000000]
  (b ++ b.map (-·)).toArray
@[noinline, expect decl]
def prims (a b : Int) : Int :=
  let c := a + b; let d := a - b; let e := a * b; let f := -a
  let g : Int := if a < b then 1 else 0; let h : Int := if a ≤ b then 3 else 0; let k : Int := if a == b then 7 else 0
  let l : Int := if a ≥ 0 then 11 else 0
  c * 3 + d * 5 + e * 7 + f * 11 + g + h + k + l + Int.ofNat a.natAbs + Int.negSucc a.natAbs
@[noinline, expect decl]
def allPairs (n : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for a in vals do
    for b in vals do
      acc := acc + prims (a + n) b * (acc % 1000003 + 1) + (prims a (b - n)) - acc / 7
  return acc
@[noinline, expect decl]
def walk (n : Nat) (i : Nat) (x : Int) : Int :=
  if i < n then walk n (i + 1) ((x * 131 + (if i % 2 == 0 then Int.ofNat i else -Int.ofNat i)) % 1000000007) else x
termination_by n - i
@[noinline, expect decl]
def grow (n : Nat) (i : Nat) (x : Int) : Int :=
  if i < n then grow n (i + 1) (x * x - 3) else x
termination_by n - i
@[noinline, expect decl]
def pairs (n : Nat) : String := Id.run do
  let mut s := ""
  for a in vals do
    for b in vals.toList.take (3 + n) do
      s := s ++ s!"{a + b} {a - b} {a * b} {-a} {decide (a < b)} {decide (a ≤ b)} {decide (a = b)} {a.natAbs} {a.toNat}\n"
  return s
def dvals : Array Int :=
  let b : List Int := [0, 1, 2, 2^31, 2^31 - 1, 2^62 - 1, 2^62, 2^63, 2^64 + 5, 7, 1000000007]
  (b ++ b.map (-·)).toArray
@[noinline, expect decl]
def divs (a b : Int) : Int :=
  a / b * 3 + a % b * 5 + a.tdiv b * 7 + a.tmod b * 11 + a.fdiv b * 13 + a.fmod b * 17 + a.ediv b * 19 + a.emod b * 23
@[noinline, expect decl]
def divAll (n : Nat) : String := Id.run do
  let mut s := ""
  for a in dvals do
    for b in dvals do
      s := s ++ s!"{a / b} {a % b} {a.tdiv b} {a.tmod b} {a.ediv b} {a.emod b} {divs (a + n) b} {divs a (b - n)}\n"
  return s
@[noinline, expect decl]
def convs (a : Int) : String :=
  s!"{Int8.ofInt a} {Int16.ofInt a} {Int32.ofInt a} {Int64.ofInt a} {ISize.ofInt a} {(Int8.ofInt a).toInt} {(Int16.ofInt a).toInt} {(Int32.ofInt a).toInt} {(Int64.ofInt a).toInt} {(ISize.ofInt a).toInt}"
@[noinline, expect decl]
def convAll (n : Nat) : String := Id.run do
  let mut s := ""
  for a in dvals ++ #[127, 128, -128, -129, 32767, 32768, -32768, -32769, 2^31 - 1, 2^31, -2^31 - 1, 2^63 - 1, 2^63, -2^63, -2^63 - 1, 2^64] do
    s := s ++ convs (a + n) ++ " " ++ convs a ++ "\n"
  return s
@[noinline] def edge (n : Nat) : Int :=
  let a : Int := Int.ofNat (2 ^ 62 - 1 - n % 2)
  (a + a) * 3 - (-a - a) + a * a - Int.negSucc (2 ^ 62 - 1 - n % 2)
@[noinline] def leanDouble (a : Array Int) : Array Int := a.map (· * 2)
@[noinline, expect decl]
def arrI (n : Nat) : Array Int := Id.run do
  let mut a : Array Int := #[]
  for v in vals do a := a.push (v + n)
  a := a.set! 2 (-(2^40)) |>.set! 3 (2^40) |>.swapIfInBounds 0 5
  a := a.push (-1) |>.push (2^62) |>.pop
  return leanDouble a
@[noinline, expect decl]
def arrGet (a : Array Int) (i : Nat) : Int := a[i]! + a.getD (i + 1) 9 + (a[i + 100]?.getD 4)
@[noinline, expect decl]
def arrSumI (n : Nat) : Int := Id.run do
  let a := arrI n
  let mut s : Int := 0
  for i in [0:a.size] do s := s + arrGet a i * (i : Int)
  return s + a.foldl (· + ·) 0
inductive Tr where | leaf | node (l : Tr) (v : Int) (w : Float) (r : Tr)
@[noinline, expect decl]
def Tr.ins : Tr → Int → Tr
  | .leaf, x => .node .leaf x 1.5 .leaf
  | .node l v w r, x => if x < v then .node (l.ins x) v w r else .node l v w (r.ins x)
@[noinline, expect decl]
def Tr.sum : Tr → Int
  | .leaf => 0
  | .node l v w r => l.sum + v + r.sum + Int.ofNat w.toUInt8.toNat
@[noinline] def Tr.show : Tr → String
  | .leaf => "."
  | .node l v w r => s!"({l.show} {v} {w} {r.show})"
@[noinline, expect decl]
def treeOf (n : Nat) : Tr := vals.foldl (fun t v => t.ins (v * v - n)) .leaf
@[noinline, expect decl]
def treeS (n : Nat) : String := s!"{(treeOf n).sum} {(treeOf n).show}"
def intConst : Int := -5
@[expect run]
def main (args : List String) : IO Unit := do
  let n := args.length
  IO.println s!"{mk n.toUInt64} {mk 100} {neg n} {neg (2^70)} {lit true} {lit (n == 0)} {sumI (1000 + n) 0 0} {intConst} {arrs n} {arrSum n} {allPairs n} {edge n} {walk (3000 + n) 0 5} {grow (6 + n) 0 3} {arrI n} {arrSumI n}"
  IO.println (treeS n)
  IO.print (pairs n)
  IO.print (divAll n)
  IO.print (convAll n)

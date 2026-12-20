import Leaner.Annot.Expect
@[noinline, expect decl,
  noc "hpl_i_(add|sub|mul|le|eq)|hpl_i_lt\\(x_[1-9]" in "^inRange(\\._hpl)?$"]
def inRange (n : Nat) : Int :=
  let a : Int := 3 * 7 + 1
  let b : Int := Int.negSucc 4
  if a < b then 100 + Int.ofNat n else a * b - 2
@[noinline, expect decl,
  c "^(x_[0-9]+) = hpl_i_unbox\\(x_0\\);$" "^x_[0-9]+ = hpl_i_lt\\(\\1, " in "^top(\\._hpl)?$" under "-Z disable=extract",
  c "hpl_i_add" in "^top(\\._hpl)?$" under "-Z disable=extract",
  c "\\(size_t\\)x_[0-9]* - \\(size_t\\)" in "^top(\\._hpl)?$" under "-Z disable=extract"]
def top (x : Int) : Int :=
  let a : Int := 4611686018427387903
  let b : Int := 1
  if x < 0 then a - b + b else a + b - b
@[noinline, expect decl,
  c "hpl_i_add" in "^over(\\._hpl)?$" under "-Z disable=extract"]
def over (x : Int) : Int :=
  let a : Int := 4611686018427387903
  let b : Int := 2
  if x < 0 then a + b - b else 0
@[noinline, expect decl,
  c "hpl_i_mul" in "^overMul(\\._hpl)?$" under "-Z disable=extract"]
def overMul (x : Int) : Int :=
  let a : Int := 2147483648
  let b : Int := 2147483648
  if x < 0 then a * b else a * (b - 1)
@[noinline, expect decl,
  c "hpl_i_sub" in "^lowEdge(\\._hpl)?$" under "-Z disable=extract"]
def lowEdge (x : Int) : Int :=
  let a : Int := Int.negSucc 4611686018427387903
  let b : Int := Int.ofNat 1
  if x == 0 then a + b - b else a - b + b
@[noinline, expect decl,
  noc "hpl_i_(add|sub|mul|le|eq)" in "^cmps(\\._hpl)?$",
  c "hpl_i_lt\\(" in "^cmps(\\._hpl)?$" × 1,
  c "^(x_[0-9]+) = hpl_i_unbox\\(x_0\\);$" "^x_[0-9]+ = hpl_i_lt\\(\\1, " in "^cmps(\\._hpl)?$"]
def cmps (x : Int) : Int :=
  let a : Int := 10
  let b : Int := 10
  if x < 0 then 0 else (if a ≤ b then 1 else 2) + (if a < b then 4 else 8) + (if a == b then 16 else 32)
@[expect run]
def main (args : List String) : IO Unit := do
  let n := args.length
  IO.println s!"{inRange n} {top (Int.ofNat n - 1)} {top (Int.ofNat n)} {over (-1)} {over (Int.ofNat n)} {overMul (Int.ofNat n)} {overMul (-1)} {lowEdge (Int.ofNat n)} {lowEdge 0} {cmps 0} {cmps (-1)}"

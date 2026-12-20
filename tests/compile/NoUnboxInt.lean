import Leaner.Annot.Expect
def edges : List Int := [0, 1, -1, 7, -7, 2147483647, -2147483648, 2147483648, -2147483649, 2999999776, -3000000000,
  4611686018427387903, -4611686018427387904, 4611686018427387904, 9223372036854775807, -9223372036854775808, 18446744073709551616]

@[noinline, expect decl,
  flags "-Z" "no-unbox",
  noc "hpl_i_[a-z0-9_]*\\(x_"]
def ofAbs (x : Int) : Int := Int.ofNat x.natAbs
@[noinline, expect decl]
def mix (a b : Int) : Int := a * 3 - b + Int.negSucc a.natAbs + a / (b + 2) + a % 5
@[noinline, expect decl]
def cmp (a b : Int) : Bool := a < b || a == -b
@[noinline, expect decl]
def viaRef (x : Int) : IO Int := do
  let r ← IO.mkRef (0 : Int)
  r.set (ofAbs x + 1)
  r.modify (· - 2)
  r.get
@[noinline, expect decl]
def arr (xs : List Int) : Array Int := xs.foldl (fun a x => a.push (x - 1)) #[]
@[noinline, expect decl]
def sumArr (a : Array Int) : Int := a.foldl (· + ·) 0
@[noinline, expect decl]
def conv (x : Int) : Int := (Int64.ofInt x).toInt + (Int32.ofInt x).toInt + x.toNat

@[expect run]
def main : IO Unit := do
  for a in edges do
    let v ← viaRef a
    IO.println s!"{a}: {ofAbs a} {v} {conv a} {edges.map (mix a ·)} {edges.map (cmp a ·)}"
  IO.println s!"{arr edges} {sumArr (arr edges)}"

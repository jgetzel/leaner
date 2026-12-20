import Std.Data.HashMap
import Leaner.Annot.Expect

@[noinline] def lookups (m : Std.HashMap String Nat) (n : Nat) : Nat := Id.run do
  let keys : Array String := (Array.range 512).map fun i => s!"k{i * 7919 % 100003}" ++ (if i % 3 == 0 then "-long" else "")
  let mut acc := 0
  for i in [0:n] do
    acc := acc + m.getD keys[i % 512]! 0
  return acc

@[noinline] def edits (n : Nat) : Nat × String × Array Nat := Id.run do
  let base := toString (6 * 7) ++ "-"
  let cells := (Array.range 8).map (· * 3)
  let mut t := 0
  for i in [0:n] do
    let s := base.push (Char.ofNat (97 + i % 26)) ++ toString i
    let c := cells.set! (i % 8) i
    t := t + s.length + s.utf8ByteSize + c.foldl (· + ·) 0
  return (t, base, cells)

@[noinline] def bigs (n : Nat) : List String := (List.range n).map fun (i : Nat) =>
  let a : Int := 2 ^ 70 + (i : Int)
  let b : Int := -(2 ^ 80) - (i : Int)
  let p : Nat := 2 ^ 70 + i
  let q : Nat := 2 ^ 80 + i
  s!"{a / b} {a % b} {Int.ediv a b} {Int.emod a b} {b / a} {b % a} {p / q} {p % q} {q / p} {q % p} {Int.fdiv a b}"

@[expect run, flags "--runtime" "lean", exec args "300",
  variant "--runtime" "hpl" "-Z" "allow-rt",
  variant "-Z" "bignum=lean",
  noc "lean_mk_empty_array_with_capacity|Array_ofFn|Nat_reprFast" in "loop\\._at_\\.lookups\\.spec_[0-9]+\\._redArg\\._hpl_[tu]\\._hpl_(fast|slow)$",
  c "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "loop\\._at_\\.lookups\\.spec_[0-9]+\\._redArg\\._hpl_[tu]\\._hpl_(fast|slow)$",
  noc "lean_mk_empty_array_with_capacity|Array_ofFn|Nat_reprFast" in "loop\\._at_\\.lookups\\.spec_[0-9]+\\._redArg\\._hpl_[tu]\\._hpl_(fast|slow)$" under "--runtime leaner -Z allow-rt",
  c "___hpl__closed__[0-9a-f]+[_a-zA-Z0-9]*\\(\\)" in "loop\\._at_\\.lookups\\.spec_[0-9]+\\._redArg\\._hpl_[tu]\\._hpl_(fast|slow)$" under "--runtime leaner -Z allow-rt"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 300
  let keys : Array String := (Array.range 512).map fun i => s!"k{i * 7919 % 100003}" ++ (if i % 3 == 0 then "-long" else "")
  let m : Std.HashMap String Nat := keys.foldl (fun m k => m.insert k k.length) {}
  IO.println s!"{m.size} {lookups m n} {edits 40} {bigs 3}"

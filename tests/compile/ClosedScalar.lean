import Leaner.Annot.Expect

@[noinline] def chars (k : Nat) : Nat := "aé界😀x".toList.length + k

@[noinline] def mix (xs : Array UInt64) : UInt64 := Id.run do
  let mut x : UInt64 := 7
  for v in xs do x := (x ^^^ v) * 1099511628211
  return x

@[noinline] def fixed (k : UInt64) : UInt64 :=
  (k ^^^ mix #[2, 5, 3, 9, 11, 28, 46, 73, 333, 2, 16, 57, 2049, 33, 4, 577]) * 33

@[noinline] def branch (n : UInt64) : UInt64 :=
  let a := if n % 2 == 0 then #[n, 5] else #[3, n]
  mix a

@[noinline] partial def spin (x : UInt64) : UInt64 := spin (x * 3 + 1)

@[noinline] def guarded (n : Nat) : UInt64 :=
  if n == 53 then spin 9 else if n == 88 then #[(3 : UInt64), 7][99]! else fixed n.toUInt64

@[expect run, flags "--runtime" "lean",
  exec, exec args "a" "b" "c",
  variant "-Z" "disable=consteval",
  variant "--runtime" "hpl",
  c "lean_unsigned_to_nat\\(5u\\)" in "^chars$",
  noc "opaqueFix|lengthTRAux|lean_alloc" in "^chars$",
  c "UINT64_C\\(8573802657872923177\\)" in "^fixed$",
  noc "lean_alloc|Array_forIn" in "^fixed$",
  noc "Array_forIn" in "^fixed$" under "-Z disable=consteval",
  c "hpl__closed" in "^fixed$" under "-Z disable=consteval",
  c "hpl__closed" in "^guarded", c "spin" in "_hpl_closed", c "get_bang|array_get" in "_hpl_closed",
  herr "consteval guarded.* kept .*why=panics" under "--explain",
  herr "consteval guarded.* kept .*why=out of fuel" under "--explain"]
def main (args : List String) : IO Unit := do
  let ref ← IO.mkRef args.length
  for _ in [:4] do
    let n ← ref.get
    IO.println s!"{chars n} {fixed n.toUInt64} {branch n.toUInt64} {guarded n}"
    ref.set (n + 1)

import tests.compile.KeepLib
import Leaner.Annot.Expect

def mkP (n : Nat) : Array (Nat × Nat) := go n #[] where
  go (i : Nat) (a : Array (Nat × Nat)) : Array (Nat × Nat) :=
    match i with
    | 0 => a
    | i + 1 => go i (a.push (i, i * i + 1))

def localP (a : Array (Nat × Nat)) : Nat := go 0 0 where
  go (i : Nat) (acc : Nat) : Nat :=
    if h : i < a.size then go (i + 1) (acc + a[i].2 - a[i].1) else acc

@[expect run, flags "--runtime" "lean", libflags "-Z" "disable=stride", hpli,
  variant "--strict --explain -Z disable=clone" exit 1,
  variant "--strict --explain",
  variant "--strict --explain -Z clone-threshold=0",
  herr "^abi\\.convert\tmain\tKeepLib\\.dotW\tArray \\(Prod Nat Nat\\)\tno copy: -Z disable=clone; its worker keeps this type in Lean's layout" under "--strict --explain -Z disable=clone",
  herr "^abi\\.convert" under "--strict --explain -Z disable=clone" × 1,
  c "= \\1\\(" bind "KeepLib.hpli" "\"fn\":\"KeepLib\\.dotW\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\",\"params\":\\[\\{[^}]*\"ty\":\"[0-9a-f]+\"\\},\\{[^}]*\"ty\":\"object\"\\}" under "--strict --explain -Z disable=clone",
  noc "= \\1\\(" bind "KeepLib.hpli" "\"fn\":\"KeepLib\\.dotW\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\",\"params\":\\[\\{[^}]*\"ty\":\"[0-9a-f]+\"\\},\\{[^}]*\"ty\":\"object\"\\}" under "--strict --explain",
  noc "= \\1\\(" bind "KeepLib.hpli" "\"fn\":\"KeepLib\\.dotW\",\"kind\":\"worker\".*\"sym\":\"([^\"]*)\",\"params\":\\[\\{[^}]*\"ty\":\"[0-9a-f]+\"\\},\\{[^}]*\"ty\":\"object\"\\}" under "--strict --explain -Z clone-threshold=0",
  herr "^clone\tmain\tKeepLib\\.dotW\tcloned\t" under "--strict --explain",
  herr "^clone\tmain\tKeepLib\\.dotW\tcloned\t" under "--strict --explain -Z clone-threshold=0"]
def main : IO Unit := do
  let p := (mkP 1000).push (7, 1 <<< 70)
  let w := (Array.range 500).map (·.toUInt64 * 3)
  IO.println (KeepLib.dotW w p)
  IO.println (localP p)

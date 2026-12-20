import Leaner.Annot
import Leaner.Annot.Expect

@[noinline, expect decl] def incAll (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

@[noinline, expect decl] def addAll (k : UInt64) (l : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + k) :: addAll k xs

@[noinline] def shared (g : List UInt64 → List UInt64) (l : List UInt64) : IO Unit :=
  IO.println s!"{g l} {l}"

@[expect run, flags "-T" "certify",
  c "^x_[0-9]+ = hpl_ensure_spine\\(x_[0-9]+, " in "^incAll\\._hpl_f[0-9]+$",
  c "^x_[0-9]+ = hpl_ensure_spine\\(x_[0-9]+, " in "^addAll\\._hpl_f[0-9]+$",
  c " restrict x_0" in "^incAll$",
  herr "^unique\\tincAll(\\._hpl)?\\tparam\\t0\\tensured\\tthe call in incAll\\._hpl_f[0-9]+ " under "--explain",
  herr "^unique\\taddAll(\\._hpl)?\\tparam\\t1\\tensured\\tthe call in addAll\\._hpl_f[0-9]+ " under "--explain",
  herr "^unique\\t(incAll|addAll)(\\._hpl)?\\t.*\\tdropped\\t" under "--explain" × 0,
  mutant "" under "-T mutant-unique=ensure"]
def main (args : List String) : IO Unit := do
  let n := args.length
  let l : List UInt64 := [1, 2, n.toUInt64]
  let gs : Array (List UInt64 → List UInt64) := #[incAll, addAll (n.toUInt64 + 5), addAll 10]
  for i in [0:3] do
    let g := gs[(i + n) % 3]!
    IO.println s!"{g l} {l}"
  let r ← IO.mkRef (addAll (n.toUInt64 + 7))
  let g ← r.get
  IO.println s!"{g l} {l}"
  shared incAll l
  shared (addAll (n.toUInt64 + 6)) l

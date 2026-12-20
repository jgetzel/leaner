import Leaner.Annot.Expect

structure Pt where
  x : Float
  y : Float

@[noinline] def fillOf (n : Nat) (x : Float) : FloatArray :=
  (List.replicate n x).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

@[noinline] def fillComputed (n : Nat) (x : Float) : FloatArray :=
  (List.replicate n (x * 2.0 + 1.0)).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

@[noinline] def fillField (n : Nat) (p : Pt) : FloatArray :=
  (List.replicate n p.y).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

@[noinline] def fillRead (n : Nat) (a : Array Float) : FloatArray :=
  (List.replicate n a[1]!).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

@[noinline] def fillNat (n : Nat) (k : Nat) : FloatArray :=
  (List.replicate n k.toFloat).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

def sumOf (a : FloatArray) : Float := a.data.foldl (· + ·) 0

@[expect run, variant "-Z" "no-unbox",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillOf",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillComputed",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillField",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillRead",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillNat",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillOf" under "-Z no-unbox",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillComputed" under "-Z no-unbox",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillField" under "-Z no-unbox",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillRead" under "-Z no-unbox",
  c "= hpl_fa_fill\\(x_[0-9]+, x_[0-9]+\\);" in "fillNat" under "-Z no-unbox",
  exec args "5" out "5 2.500000 2.500000 5 1.000000 5 6.000000 5 4.000000 5 3.000000 5 7.000000"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 5
  let a := fillOf n 2.5
  let b := (List.replicate n 1.0).foldl FloatArray.push (FloatArray.emptyWithCapacity n)
  let c := fillComputed n 2.5
  let d := fillField n ⟨1.0, 4.0⟩
  let e := fillRead n #[1.0, 3.0]
  let f := fillNat n 7
  IO.println s!"{a.size} {a[0]!} {a[n - 1]!} {b.size} {b[n - 1]!} {c.size} {c[0]!} {d.size} {d[0]!} {e.size} {e[0]!} {f.size} {f[0]!}"

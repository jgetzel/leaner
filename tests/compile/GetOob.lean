import Leaner.Annot.Expect
structure Big where
  a : Float32
  b : Float32
  c : Float32
  d : Float32
  e : Float32
  k : UInt32

instance : Inhabited Big := ⟨{ a := 1.5, b := 2.5, c := 3.0, d := 4.0, e := 5.0, k := 9 }⟩

@[noinline, expect decl,
  c "^static __attribute__\\(\\(noinline, cold\\)\\) const hpl_s[0-9]*\\* hpl_a[0-9]*_get_oob\\(b_lean_obj_arg def\\) \\{"]
def sumAt (bs : Array Big) (ids : Array Nat) : UInt32 :=
  ids.foldl (fun s j => let b := bs[j]!; s * 31 + b.k + (b.a + b.b + b.e).toUInt32 + (b.c * b.d).toUInt32) 0

@[expect run, err "index out of bounds" × 4] def main (args : List String) : IO UInt32 := do
  let z := args.length
  let bs : Array Big := (Array.range 6).map fun i =>
    { a := i.toFloat32, b := 0.5, c := 2.0, d := i.toFloat32 + 1.0, e := 0.25, k := i.toUInt32 * 7 + 1 }
  IO.println s!"{sumAt bs #[z, z + 5, z + 2]} {sumAt bs #[z + 6, z + 1, 2^40 + z]} {sumAt bs #[2^70 + z, z + 3]} {sumAt #[] #[z]}"
  return 0

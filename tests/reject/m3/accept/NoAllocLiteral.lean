import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
@[noinline, no_alloc, expect decl] def f (i : UInt32) (x : Float32) : Float32 :=
  (if i &&& 2 != 0 then 220.0 else 0.0) - (if i &&& 1 != 0 then 220.0 else 0.0) + (if i &&& 4 != 0 then x * 1.5 else -0.25)
@[noinline, no_alloc, expect decl] def g (i : UInt8) : Float32 × USize × Int32 :=
  let n := i.toNat
  (Float32.ofNat n, USize.ofNat n, Int32.ofNat n)

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  hout " site g#[0-9]+ conv - box Prod_.* for=result" under "--report",
  hout "note\\[no_alloc\\.checked\\] g@0: " under "--report",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := do
  for i in [0:8] do IO.println (f i.toUInt32 (i.toFloat32))
  for i in [0:3] do IO.println (repr (g (i * 100).toUInt8))

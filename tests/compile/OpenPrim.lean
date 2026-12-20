import Leaner.Annot.Expect
structure Ent where
  x : Float32
  y : Float32
  kind : UInt32
  deriving Inhabited

def bump (e : Ent) : Ent := { e with x := e.x + 1.0 }
def drop (e : Ent) : Ent := { e with y := e.y - 1.0 }
def table : Array (Ent → Ent) := #[bump, drop, id]

@[expect decl,
  c "lean_array_fget_borrowed" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.step\\.spec_0\\._hpl_fast$",
  c "^case 0: \\{$" "_hpl__closed__[0-9a-f]+\\(\\);$" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.step\\.spec_0\\._hpl_fast$" × 1,
  c "_hpl__closed__[0-9a-f]+\\(\\);$" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.step\\.spec_0\\._hpl_fast$" × 1,
  noc "lean_array_fget_borrowed" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.step\\.spec_0\\._hpl_fast$" under "-Z disable=open",
  noc "^case 0: \\{$" "_hpl__closed__[0-9a-f]+\\(\\);$" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.step\\.spec_0\\._hpl_fast$" under "-Z disable=floatin",
  oracle "^oracle\tsummary\t.*\tfailures=0\t"]
def step (bs : Array (Ent → Ent)) (es : Array Ent) : Array Ent := es.map fun e => bs[e.kind.toNat]! e

@[expect emitted]
partial def spin (n : UInt64) : UInt64 := if n % 2 == 0 then n / 2 else spin (n + 1)

@[expect decl]
def withPanic (a b : Array UInt64) (i j : Nat) : UInt64 :=
  have : Inhabited UInt64 := ⟨b[j]!⟩
  a[i]! + 1

@[expect decl,
  c "^x_[0-9]* = l_spin\\(x_[0-9]*\\);$" "_size\\(" in "^withSpin\\._hpl$"]
def withSpin (a : Array UInt64) (i : Nat) (n : UInt64) : UInt64 :=
  have : Inhabited UInt64 := ⟨spin n⟩
  a[i]! * 3

@[expect run]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let es := (Array.range n).map fun i => ({ x := i.toFloat32, y := 0.0, kind := (i % 4).toUInt32 } : Ent)
  let es := (List.range 20).foldl (fun es _ => step table es) es
  IO.println s!"{es.foldl (fun s e => s + e.x + e.y) 0.0}"
  let a := (Array.range 8).map (·.toUInt64)
  IO.println s!"{withPanic a a 3 5} {withPanic a a 3 50} {withPanic a a 30 5}"
  IO.println s!"{withSpin a 2 7} {withSpin a 20 9}"

import Leaner.Annot.Expect

structure P where
  x : UInt64
  y : UInt64

@[inline] unsafe def myMapMUnsafe {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → m β) (as : Array α) : m (Array β) :=
  let sz := as.usize
  let rec @[specialize] go (i : USize) (bs : Array NonScalar) : m (Array PNonScalar.{v}) := do
    if i < sz then
      let v := bs.uget i lcProof
      let bs' := bs.uset i default lcProof
      let vNew ← f (unsafeCast v)
      go (i + 1) (bs'.uset i (unsafeCast vNew) lcProof)
    else
      pure (unsafeCast bs)
  unsafeCast <| go 0 (unsafeCast as)

@[implemented_by myMapMUnsafe]
def myMapM {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (f : α → m β) (as : Array α) : m (Array β) :=
  as.mapM f

@[noinline, expect decl, c "." in "^myMapMUnsafe\\.go\\._at_\\.bumpMine\\.spec_0\\._hpl_r"]
def bumpMine (a : Array UInt64) : Array UInt64 := Id.run (myMapM (fun v => pure (v + 1)) a)

@[noinline, expect decl, c "." in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.bumpLib\\.spec_0\\._hpl_r"]
def bumpLib (a : Array UInt64) : Array UInt64 := a.map (· + 1)

@[noinline, expect decl, c "." in "^myMapMUnsafe\\.go\\._at_\\.pairMine\\.spec_0\\._hpl_m"]
def pairMine (a : Array UInt64) : Array P := Id.run (myMapM (fun v => pure ⟨v, v * 3⟩) a)

@[noinline, expect decl, c "." in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.mapMUnsafe\\.map\\._at_\\.pairLib\\.spec_0\\._hpl_m"]
def pairLib (a : Array UInt64) : Array P := a.map fun v => ⟨v, v + 1⟩

@[noinline] def sumP (a : Array P) : UInt64 := a.foldl (fun s p => s + p.x * p.y) 0

@[expect run] def main : IO Unit := do
  let n := (← IO.getEnv "HPL_Z").map (·.length) |>.getD 5
  let a := (List.range n).toArray.map (·.toUInt64)
  IO.println s!"{(bumpMine a).foldl (· + ·) 0} {(bumpLib a).foldl (· + ·) 0} {sumP (pairMine a)} {sumP (pairLib a)}"

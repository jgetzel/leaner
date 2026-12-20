@[noinline] def mkArr (n : Nat) : Array UInt64 := Array.range n |>.map (·.toUInt64 * 5 + 3)

@[noinline] def thunks (n : Nat) : UInt64 :=
  let a := mkArr n
  let t1 : Thunk UInt64 := Thunk.mk fun _ => a.foldl (· + ·) 0
  let t2 : Thunk UInt64 := Thunk.mk fun _ => a.foldl (· * 3 + ·) 1
  let ts := #[t2, t2]
  t1.get + ts.foldl (fun s t => s + t.get) 0

@[noinline] def refs (n : Nat) : IO UInt64 := do
  let r ← IO.mkRef (0 : UInt64)
  for i in [0:n] do
    r.modify (· + i.toUInt64)
    if i % 7 == 0 then
      let old ← r.swap (i.toUInt64 * 2)
      r.modify (· + old / 2)
  r.get

@[noinline] def stRefs (n : Nat) : UInt64 := runST fun σ => do
  let r : ST.Ref σ (Array UInt64) ← ST.mkRef (mkArr 3)
  for i in [0:n] do r.modify fun a => a.modify (i % 3) (· + i.toUInt64)
  return (← r.get).foldl (· + ·) 0

@[noinline] def traced (n : UInt64) : UInt64 := dbgTrace s!"notask {n}" fun _ => n + 1

def main : IO Unit := do
  IO.println s!"{thunks 20} {← refs 100} {stRefs 100} {traced 4}"

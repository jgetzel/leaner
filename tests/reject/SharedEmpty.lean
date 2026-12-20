structure Q where
  a : UInt64
  b : Float
  c : UInt8
  d : Bool
@[noinline] def hvBest (a : Array UInt64) (k : UInt64) (b0 : Option Nat) : Option Nat := Id.run do
  let mut best := b0
  for v in a do
    if v == k then break
    match best with
    | some b => if v.toNat % 100 > b % 100 then best := some v.toNat
    | none => best := some v.toNat
  return best
@[noinline] partial def l1 (i : UInt64) (n : UInt64) (acc : (Option Nat)) (c : Bool) : (Option Nat) :=
  let v0 : UInt64 := (if c then (⟨2287, 0.03, 238, false⟩ : Q) else (⟨i, 1.5, 255, true⟩ : Q)).a
  let v1 : (Array UInt64) := #[1,2,3]
  if i < n then l1 (i + 1) n ((let sa := ((hvBest v1 (200105607097114 : UInt64) ((let sa := acc; let sb := (none : Option Nat); (#[sa, sb, sa])[(v0 % 4).toNat]?.getD sb)))); let sb := ((hvBest ((#[] : Array UInt64)) v0 (((((#[] : Array UInt64))[(i % 8).toNat]?).map (fun (lv : UInt64) => lv.toNat))))); (#[sa, sb, sa])[(4607182418800017408 % 4 : UInt64).toNat]?.getD sb)) c else acc
@[noinline] def use (a : Array UInt64) (x : UInt64) : UInt64 := a.size.toUInt64 + x
@[noinline] def emptyFold (x : UInt64) (acc : Array UInt64) : Array UInt64 := Id.run do
  let mut acc := acc
  for j in [0:(x % 12).toNat] do
    acc := acc.push ((#[((189269614588 : UInt64), (1.5 : Float)), (130235577177511, 3.0e-2), (j.toUInt64, 843.0)] : Array (UInt64 × Float)).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0)
    acc := acc.push (use #[5, 6] ((#[] : Array (UInt64 × Float)).foldl (fun (s : UInt64) (p : UInt64 × Float) => s + p.1) 0))
  return acc
def main : IO Unit := do
  for c in [true, false] do
    for n in [0, 1, 5] do
      IO.println s!"{c} {n}: {l1 0 n.toUInt64 (some 7) c} {l1 0 n.toUInt64 none c}"
  IO.println s!"emptyFold {emptyFold 9 #[]}"

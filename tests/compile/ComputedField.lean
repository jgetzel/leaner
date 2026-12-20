import Leaner.Annot.Expect
structure Ver where
  major : Nat
  minor : Nat
  deriving Hashable

inductive Tc where
  | release (v : Ver)
  | pr (n : Nat)
  | other (s : String)
with
  @[computed_field] str : Tc → String
    | .release v => s!"v{v.major}.{v.minor}"
    | .pr n => s!"pr{n}"
    | .other s => s

deriving instance Hashable for Tc

inductive Shape where
  | circle (r : Float) (n : Nat)
  | rect (w h : Float)
  | named (s : String)
with
  @[computed_field] code : Shape → UInt64
    | .circle _ n => n.toUInt64
    | .rect .. => 7
    | .named s => s.length.toUInt64
  @[computed_field] label : Shape → String
    | .circle _ n => s!"circle{n}"
    | .rect .. => "rect"
    | .named s => s

@[noinline, expect emitted] def mkTc (n : Nat) : Tc :=
  if n % 3 == 0 then .release ⟨n, n + 1⟩ else if n % 3 == 1 then .pr n else .other s!"o{n}"

@[noinline, expect emitted] def getTc (n : Nat) : IO (Option Tc) := pure (if n == 5 then none else some (mkTc n))

@[noinline, expect emitted] def hashTc (v : Tc) : UInt64 := hash v

@[noinline, expect emitted] def matchHash (n : Nat) : IO UInt64 := do
  match ← getTc n with
  | some t => return hashTc t
  | none => return 0

@[noinline, expect emitted] def optHash (n : Nat) : IO UInt64 := do
  return hash (← getTc n)

@[noinline, expect emitted] def bump : Tc → Tc
  | .pr n => .pr (n + 1)
  | .release v => .release { v with minor := v.minor + 1 }
  | t => t

@[noinline, expect emitted] def mkShape (i : Nat) : Shape :=
  if i % 3 == 0 then .circle i.toFloat i else if i % 3 == 1 then .rect 2.0 i.toFloat else .named s!"n{i}"

@[noinline, expect emitted] def area : Shape → Float
  | .circle r _ => 3.0 * r * r
  | .rect w h => w * h
  | .named _ => 0.0

@[noinline, expect emitted] def grow : Shape → Shape
  | .rect w h => .rect h (w + 1.0)
  | .circle r n => .circle (r + 0.5) (n + 1)
  | s => s

@[expect run]
def main : IO Unit := do
  for i in [0:7] do
    IO.println s!"{← matchHash i} {← optHash i} {(mkTc i).str} {(bump (mkTc i)).str} {hashTc (bump (mkTc i))}"
  let xs := (List.range 9).toArray.map mkShape
  IO.println (xs.foldl (fun a s => a + area s) 0.0)
  for s in xs.map grow do IO.println s!"{s.label} {s.code} {area s}"

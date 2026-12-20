import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def step (s : MProd (unique (Array Float)) Float) (x : Float) : MProd (unique (Array Float)) Float :=
  ⟨s.1.push x, s.2 + x⟩
@[noinline] def twice (a : Array Float) : IO Unit := do
  let s : MProd (Array Float) Float := ⟨a, 1.0⟩
  let r := step ⟨copy s.1, s.2⟩ 2.0
  IO.println s!"{s.1} {s.2} {r.1} {r.2}"
  let r2 := step ⟨copy a, 3.0⟩ 4.0
  IO.println s!"{a} {r2.1} {r2.2}"

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := do
  twice #[0.5]
  twice (#[0.5, 0.25].map (· * 2.0))

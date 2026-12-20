import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def step (s : MProd (unique (Array Float)) Float) (x : Float) : MProd (unique (Array Float)) Float :=
  ⟨s.1.push x, s.2 + x⟩
@[noinline, expect decl] partial def run (s : MProd (unique (Array Float)) Float) (i n : Nat) : MProd (unique (Array Float)) Float :=
  if i < n then run (step s i.toFloat) (i + 1) n else s

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0"]
def main : IO Unit := let r := run ⟨#[], 0.0⟩ 0 5; IO.println s!"{r.1} {r.2}"

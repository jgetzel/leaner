import Leaner.Annot.Expect
@[expect emitted] def pureSum (xs : List Nat) : Task Nat := Task.pure (xs.foldl (· + ·) 0)

@[expect emitted] def chain (n : Nat) : Task Nat := (Task.pure n).map (· * 2) |>.bind fun v => Task.spawn fun _ => v + 1

@[expect emitted] def waitAll (ts : List (Task Nat)) : List Nat := ts.map Task.get

@[expect run] def main : IO Unit := do
  IO.println s!"{(pureSum [1, 2, 3]).get} {(chain 20).get} {waitAll [chain 1, pureSum [4, 5]]}"
  let r ← IO.asTask (pure 7)
  IO.println s!"{match r.get with | .ok v => v | .error _ => 0}"

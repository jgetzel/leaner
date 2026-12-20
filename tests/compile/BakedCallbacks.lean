module

import Leaner.Annot.Expect

public section

structure CallbackCell where
  key : UInt64
  value : UInt64
  deriving Inhabited

abbrev CellTransform := Array CallbackCell → Array CallbackCell

@[noinline] def doubleValues (cells : Array CallbackCell) : Array CallbackCell :=
  cells.map fun c => { c with value := c.value * 2 }

@[noinline] def addPrefix (offsets cells : Array CallbackCell) : Array CallbackCell :=
  Array.zipWith (fun p c => ⟨p.key + c.key, p.value + c.value⟩) offsets cells

@[noinline] def cellTransforms : List CellTransform :=
  [doubleValues, addPrefix #[⟨3, 5⟩, ⟨7, 11⟩]]

@[noinline, nospecialize] def transformAt (ts : List CellTransform) (i : Nat)
    (cells : Array CallbackCell) : Array CallbackCell :=
  match ts[i]? with
  | some transform => transform cells
  | none => cells

@[expect flags "-Z" "typed" "--runtime" "lean",
  exec out "^1 4 3 8$", exec args "captured" out "^5 8 11 16$",
  c "^static const .* hpl_g_.*\\(void\\*\\)l_doubleValues(___boxed)?, 1, 0\\};$",
  c "^static const .* hpl_g_.*\\(void\\*\\)l_addPrefix(___boxed)?, 2, 1,",
  c "^static const .* hpl_once_.*\\(void\\*\\)[^, ]*doubleValues[^, ]*slot[^, ]*, 1, 0\\};$",
  c "^static const .* hpl_once_.*\\(void\\*\\)[^, ]*addPrefix[^, ]*baked[^, ]*, 2, 1,",
  c "lean_apply_1\\(" in "^transformAt(\\.|$)"]
def main (args : List String) : IO Unit := do
  let n := args.length.toUInt64
  let cells := transformAt cellTransforms args.length #[⟨n + 1, n + 2⟩, ⟨n + 3, n + 4⟩]
  let a := cells[0]!
  let b := cells[1]!
  IO.println s!"{a.key} {a.value} {b.key} {b.value}"

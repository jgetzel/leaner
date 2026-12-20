import Leaner.Annot.Expect
structure Pt where
  x : Float
  y : Float
inductive Path where
  | stop
  | step (p : Pt) (rest : Path)
def Path.len : Path → Nat
  | .stop => 0
  | .step _ r => r.len + 1
def Path.sum : Path → Float
  | .stop => 0
  | .step p r => p.x + p.y + r.sum
structure St where
  path : Path
  names : List String
  failed : Bool
  quiet : Bool
@[noinline] def step (st : St) (i : Nat) : IO St := do
  if i % 5 == 4 then IO.println s!"step {i}"
  return { st with path := .step ⟨i.toFloat, (2 * i).toFloat⟩ st.path, names := s!"n{i}" :: st.names }
@[noinline] def run (st : St) (k stop : Nat) : IO St := do
  let mut st := st
  let mut pos := 0
  for i in [0:k] do
    if i == stop then
      return { st with failed := true }
    st ← step st i
    pos := pos + st.path.len
  return { st with quiet := pos % 2 == 0 }
def render (st : St) : String := s!"{st.path.len} {st.path.sum} {st.names.length} {st.failed} {st.quiet}"
@[expect run]
def main (args : List String) : IO Unit := do
  let st : St := { path := .stop, names := [], failed := false, quiet := false }
  IO.println (render (← run st (args.length + 12) 100))
  IO.println (render (← run st (args.length + 12) 7))

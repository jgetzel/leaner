import Leaner.Annot.Expect
inductive T where
  | leaf
  | node (x : Nat) (k : T)

partial def walkT (xs : List Nat) : T → StateM (Array Nat) Unit := fun t => do
  for x in xs do
    if x % 2 == 0 then modify (·.push x)
  match t with
  | .node x k => do modify (·.push x); walkT xs k
  | .leaf => pure ()

@[expect decl] def mapsT (a : Array T) (xs : List Nat) : Array (Array Nat) := a.map fun t => ((walkT xs t).run #[]).2

structure Player where
  name : String
  inv : Array Nat
  deriving Inhabited

structure World where
  tick : Nat
  players : Array Player

def mkXs (k s : Nat) : Array Nat := (Array.range k).map (· + s)
def sumXs (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

@[expect decl] def nested (m k n : Nat) : Nat := Id.run do
  let mut w : World := { tick := 0, players := (Array.range m).map fun i => { name := toString i, inv := mkXs k i } }
  for t in [0:n] do
    let i := t % m
    let p := w.players[i]!
    w := { w with players := w.players.set! i { p with inv := p.inv.set! (t % k) t } }
  return w.players.foldl (fun s p => s + sumXs p.inv) 0

@[expect run,
  herr "^jpfields\\t.*mapMUnsafe\\.map\\._at_\\.mapsT\\.spec_0\\._hpl_fast\\tjp [0-9]*\\tparam 0 x_[0-9]*\\treleased by the jumps=0 of Prod PUnit \\(Array Nat\\)$" under "--explain" × 2,
  herr "^jpfields\\tnested\\tjp [0-9]*\\tparam 0 x_[0-9]*\\treleased by the jumps=0 of World$" under "--explain",
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t" under "--only nested"]
def main : IO Unit := do
  for (m, k, n) in [(3, 4, 10), (0, 4, 5), (2, 0, 3), (1, 1, 0), (4, 3, 2 ^ 64 % 7)] do
    IO.println s!"nested {m} {k} {n}: {nested m k n}"
  let t := T.node (2 ^ 70) (.node 4 .leaf)
  IO.println s!"{mapsT #[.leaf, .node 3 (.node 4 .leaf), t, t] [1, 2, 4]}"
  IO.println s!"{mapsT #[t, .leaf] [2 ^ 64, 2 ^ 65 + 1, 6]} {mapsT #[] [2]} {mapsT #[.leaf] []}"

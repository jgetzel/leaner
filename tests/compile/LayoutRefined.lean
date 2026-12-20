import Leaner.Annot.Expect
import Std.Data.HashMap

structure P where
  x : Float
  y : Float
  n : UInt32

def idOf (i : Nat) : UInt32 := (i.toUInt32 * 2654435761) >>> 7

def step (m : Std.HashMap UInt32 P) (ids : Array UInt32) : Std.HashMap UInt32 P := Id.run do
  let mut m := m
  for i in [0:ids.size] do
    let id := ids[i]!
    match m[id]? with
    | some p => m := m.insert id { p with x := p.x + p.y, n := p.n + 1 }
    | none => pure ()
  return m

def pickOr (ids : Array UInt32) (i : Nat) (d : α) (xs : List α) : α :=
  match xs[(ids[i]?.getD 0).toNat % (xs.length + 1)]? with
  | some x => x
  | none => d

@[expect run,
  record "clone" "List.foldl._at_.main.spec_*" "pickOr._redArg" "cloned" "calls pickOr._redArg._hpl_lib.k*",
  record "sum" "pickOr._redArg._hpl_lib.k*" "x_*" "by-value" "Option P",
  record "inline" "List.foldl._at_.main.spec_*" "pickOr._redArg._hpl_lib.k*" "inlined",
  herr "note: [^ ]*: x_[0-9]+: box Std\\.DHashMap\\.Raw UInt32 P for an argument of " under "--explain" × 0]
def main (args : List String) : IO Unit := do
  let k := (args[0]? >>= String.toNat?).getD 2000
  let ids := (Array.range k).map idOf
  let mut m : Std.HashMap UInt32 P := (Array.range k).foldl (fun m i => m.insert (idOf i) { x := i.toFloat, y := 0.5, n := 0 }) {}
  for _ in [0:20] do
    m := step m ids
  let ps : List P := (List.range 50).map fun i => { x := i.toFloat, y := 1.0, n := 0 }
  let q := (List.range k).foldl (fun s i => s + (pickOr ids i { x := 0.0, y := 0.0, n := 0 } ps).x) 0.0
  IO.println (pickOr ids k 0 (List.range 10))
  IO.println s!"{m.fold (fun s _ p => s + p.x) 0.0} {m.fold (fun s _ p => s + p.n.toNat) 0} {q}"

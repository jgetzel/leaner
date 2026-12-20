import Leaner.Annot.Expect

@[noinline] def bigFns (xs : List (Nat × (Nat → Nat))) (k : Nat) : List (Nat × (Nat → Nat)) := xs.filter (·.1 > k)
@[noinline] def bigNats (xs : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) := xs.filter (·.1 > k)
@[noinline] def tagFns (xs : List (Nat × (Nat → Nat))) (k : Nat) : List (Nat × (Nat → Nat)) := xs.map fun p => (p.1 + k, p.2)
@[noinline] def tagNats (xs : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) := xs.map fun p => (p.1 + k, p.2)
@[noinline] def twice {α : Type} (f : α → α) (x : α) : α := f (f x)
@[noinline] def pick {α : Type} (b : Bool) (x y : α) : List α := if b then [x, y, x] else [y]

def run (n : Nat) : String :=
  let fs : List (Nat × (Nat → Nat)) := (List.range (n + 8)).map fun i => (i, fun x => x * (i + n) + 1)
  let ns : List (Nat × Nat) := (List.range (n + 8)).map fun i => (i, i * i + n)
  let a := (bigFns fs 3).map fun p => p.2 p.1
  let b := (bigFns fs (n + 5)).map fun p => p.2 (p.1 + 1)
  let c := (bigNats ns 3).map fun p => p.2 + p.1
  let d := (tagFns fs n).map fun p => p.2 p.1
  let e := (tagNats ns n).map fun p => p.2 * p.1
  let g : Nat → Nat := fun x => x + n + 1
  let h := twice (fun (f : Nat → Nat) => fun x => f (f x)) g
  let ps := pick (n % 2 == 0) g h
  s!"{a} {b} {c} {d} {e} {h 1} {g 2} {ps.map (· 3)} {fs.length}"

@[expect run,
  c "^LEAN_EXPORT lean_object\\* l_List_filterTR_loop___at___00bigFns_spec__0___hpl__fuse__[0-9]+___hpl__lb__[0-9]+___hpl__entry\\(",
  c "^LEAN_EXPORT lean_object\\* l_List_filterTR_loop___at___00bigNats_spec__0___hpl__fuse__[0-9]+___hpl__lb__[0-9]+___hpl__entry\\("]
def main (args : List String) : IO Unit := do
  IO.println (run args.length)
  IO.println (run (args.length + 3))

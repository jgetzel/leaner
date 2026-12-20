structure Facts where
  a : Nat
  b : Nat
  c : Nat
  fired : Nat
  errs : Nat

structure Rule where
  name : String
  pred : Facts → Bool
  act : Facts → Facts

def mkRules (m : Nat) : List Rule :=
  (List.range m).map fun i =>
    { name := s!"r{i}"
      pred := fun f => (f.a + i) % (i + 2) == 0 || f.c % 7 == i % 7
      act := match i % 3 with
        | 0 => fun f => { f with a := (f.a * 3 + i + 1) % 1000003 }
        | 1 => fun f => { f with b := f.b + f.a % 1000 + i }
        | _ => fun f => { f with c := (f.c + f.b + i) % 10007 } }

abbrev E := ExceptT String (StateM Facts)

def step (rules : List Rule) : E Unit := do
  for r in rules do
    let f ← get
    if r.pred f then
      set { r.act f with fired := f.fired + 1 }
    if (← get).b > 200000 then throw s!"overflow {r.name}"

def drive (rules : List Rule) : Nat → E Unit
  | 0 => pure ()
  | n + 1 => do
    try step rules
    catch e => modify fun f => { f with a := f.a % 1000, b := 0, errs := f.errs + 1, c := f.c + e.length }
    drive rules n

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let (r, f) := ((drive (mkRules 12) n).run).run { a := 1, b := 0, c := 3, fired := 0, errs := 0 }
  match r with
  | .ok _ => IO.println s!"{f.a} {f.b} {f.c} {f.fired} {f.errs}"
  | .error e => IO.println s!"error {e}"
  return 0

structure Rule where
  name : String
  i : Nat
  k : Nat

def mkRules (m : Nat) : List Rule := (List.range m).map fun i => { name := s!"r{i}", i, k := i % 3 }

partial def loop (rules rs : List Rule) (n a b c fired errs : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if n == 0 then (a, b, c, fired, errs) else
  match rs with
  | [] => loop rules rules (n - 1) a b c fired errs
  | r :: rs =>
    let i := r.i
    let fire := (a + i) % (i + 2) == 0 || c % 7 == i % 7
    let a' := if fire && r.k == 0 then (a * 3 + i + 1) % 1000003 else a
    let b' := if fire && r.k == 1 then b + a % 1000 + i else b
    let c' := if fire && r.k >= 2 then (c + b + i) % 10007 else c
    let fired' := if fire then fired + 1 else fired
    if b' > 200000 then
      let e := s!"overflow {r.name}"
      loop rules rules (n - 1) (a' % 1000) 0 (c' + e.length) fired' (errs + 1)
    else loop rules rs n a' b' c' fired' errs

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let rules := mkRules 12
  let (a, b, c, fired, errs) := loop rules rules n 1 0 3 0 0
  IO.println s!"{a} {b} {c} {fired} {errs}"
  return 0

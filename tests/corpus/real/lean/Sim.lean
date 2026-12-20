def P : Nat := 1000000007

inductive H where
  | nil
  | node (t id : Nat) (kids : List H)

def H.merge : H → H → H
  | .nil, b => b
  | a, .nil => a
  | a@(.node t1 i1 c1), b@(.node t2 i2 c2) =>
    if t1 ≤ t2 then .node t1 i1 (b :: c1) else .node t2 i2 (a :: c2)

def H.mergePairs : List H → H
  | [] => .nil
  | [h] => h
  | a :: b :: rest => (a.merge b).merge (H.mergePairs rest)

structure S where
  heap : H
  now : Nat
  done : Nat
  sum : Nat
  rng : Nat

abbrev M := StateM S

def rand (m : Nat) : M Nat := do
  modify fun s => { s with rng := (s.rng * 1103515245 + 12345) % 2147483648 }
  return ((← get).rng / 65536) % m

def push (t id : Nat) : M Unit := modify fun s => { s with heap := H.merge (.node t id []) s.heap }

def pop : M (Option (Nat × Nat)) := do
  let s ← get
  match s.heap with
  | .nil => return none
  | .node t i cs =>
    set { s with heap := H.mergePairs cs }
    return some (t, i)

def handle (t id : Nat) : M Unit := do
  modify fun s => { s with now := t, done := s.done + 1, sum := (s.sum * 31 + t + id) % P }
  let k ← rand 4
  if k == 3 then return
  let d1 ← rand 50
  push (t + 1 + d1) ((id * 7 + k) % 1000)
  if k == 0 then
    let d2 ← rand 20
    push (t + 1 + d2) ((id + 3) % 1000)

def run : Nat → M Unit
  | 0 => pure ()
  | f + 1 => do
    match ← pop with
    | none => pure ()
    | some (t, i) => handle t i; run f

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 1000
  let init : S := { heap := .nil, now := 0, done := 0, sum := 0, rng := 42 }
  let (_, s) := (do
    for i in [0:1000] do push (i * 3) i
    run n).run init
  IO.println s!"{s.sum} {s.done} {s.now}"
  return 0

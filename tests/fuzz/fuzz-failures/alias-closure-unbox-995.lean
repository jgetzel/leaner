@[noinline] def incAll (l : (List UInt64)) : (List UInt64) :=
  match l with
  | [] => []
  | x :: xs => (x + 1) :: incAll xs

@[noinline] def a4 (l : (List UInt64)) : (Unit → List UInt64) × List UInt64 :=
  match l with
  | _ :: _ :: rest => (fun _ => rest, incAll l)
  | _ => (fun _ => [], incAll l)


def mk (n : Nat) : List UInt64 := (List.range n).map (·.toUInt64 * 10)

def main : IO Unit := do
  let (r, l) := a4 (mk 4); IO.println s!"a4 {r ()} {l}"

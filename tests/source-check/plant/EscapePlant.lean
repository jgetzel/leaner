unsafe def plantedUnsafe : Nat := 0

def plantedImpl (n : Nat) : Nat := n

@[implemented_by plantedImpl] def plantedBody (n : Nat) : Nat := n + 0

unsafe def plantedListed : Nat := 1

@[implemented_by plantedImpl] def plantedDanger (n : Nat) : Nat := n * 1

def plantedTerm (a b : Nat) : Bool := unsafe (ptrEq a b)

def plantedPlain (a : Nat) : Nat := unsafe a + 1

inductive PlantedTag | one | two

inductive PlantedCf
  | a (n : Nat)
  | b (s : String)
with
  @[computed_field] size : PlantedCf → Nat
    | .a n => n
    | .b s => s.length

inductive PlantedCfCast
  | a (n : Nat)
  | b (s : String)
with
  @[computed_field] size : PlantedCfCast → Nat
    | .a n => unsafe unsafeCast n
    | .b s => s.length

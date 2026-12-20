partial def plantedPartial : Nat → Nat
  | n => plantedPartial n

partial def listedPartial (n : Nat) : Nat := listedPartial (n + 1)

def resolve (n : Nat) : Nat := n

@[noinline] def closedShared (setFirst : Array Nat → Nat → Array Nat) : String :=
  s!"{(#[7, 8] : Array Nat)} {setFirst #[7, 8] 9} {(#[7, 8] : Array Nat)}"

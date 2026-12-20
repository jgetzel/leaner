namespace CloneLibMod

@[noinline] def join (xs : List String) : String := ", ".intercalate xs
@[noinline] def rev (xs : List Nat) : List Nat := xs.reverse
@[noinline] def shown (n : Nat) : String := toString n
@[noinline] def sorted (xs : List Nat) : List Nat := xs.mergeSort
@[noinline] def same (a b : List (Option Nat)) : Bool := a == b

end CloneLibMod

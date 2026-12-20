import Leaner.Annot.Expect
@[noinline] def tok (w : ST.Internal.Void IO.RealWorld) (n m : Nat) : ST.Internal.Void IO.RealWorld × Nat := (w, n + m)
@[expect fail "^tests/reject/Reject\\.lean:[0-9]+: papTok: "]
def papTok (w : ST.Internal.Void IO.RealWorld) (n : Nat) : Option (Nat → ST.Internal.Void IO.RealWorld × Nat) := some (tok w n)

import XUniqLib
@[noinline] def keep (xs : Array UInt64) : Array UInt64 × Array UInt64 := (bump xs 0, xs)
def main : IO Unit := IO.println (keep (Array.replicate 4 7))

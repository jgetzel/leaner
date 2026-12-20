import XUniqLib
@[noinline] def twice (xs : unique (Array UInt64)) : unique (Array UInt64) := bump (bump xs 0) 1
def main : IO Unit := IO.println (twice (Array.replicate 4 7))

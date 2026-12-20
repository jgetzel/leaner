partial def mixLoop (i limit acc : UInt64) : UInt64 :=
  if i < limit then mixLoop (i + 1) limit ((acc ^^^ (i * (7 : UInt64))) + (acc >>> 5)) else acc

@[noinline] def scaleSum (factor n : UInt64) : UInt64 :=
  let step := factor + 1
  mixLoop 0 n step

def main : IO Unit := IO.println (scaleSum 3 1000)

@[extern "ffic_lib_greet"] opaque greetC (n : @& String) : IO String

@[noinline] def greet (n : String) : IO String := do
  let s ← greetC n
  return s ++ "!"

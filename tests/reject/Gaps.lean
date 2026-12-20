@[noinline] def tailStr (s : String) (n : Nat) : Option String :=
  let b := s.toUTF8
  if b.size > n then String.fromUTF8? (b.extract (b.size - n) b.size) else some s

@[noinline] def big17 (a b c d e f g h i j k l m n o p q : UInt64) : UInt64 :=
  a + 2 * b + 3 * c + d + e + f + g + h + i + j + k + l + m + n + o + 5 * p + 7 * q
@[noinline] def papBig (a : UInt64) : Option (UInt64 → UInt64) := some (big17 a 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16)
@[noinline] def papBig3 (a : UInt64) : List (UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64) := [big17 a 1 2]
@[noinline] def ap17 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (x : Nat) : Nat := f x 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 x
@[noinline] def sum17 (a b c d e f g h i j k l m n o p q : Nat) : Nat :=
  a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + 100 * q

structure Group where
  name : String
  run : Nat → IO UInt32

@[noinline] def runGroup (g : Group) (a : Nat) : IO UInt32 := do
  if a == 0 then IO.println s!"{g.name}: nothing"
  g.run a

@[noinline] def each (f : Nat → IO Nat) (xs : List Nat) : IO (List Nat) := xs.mapM f
@[noinline] def loadRows (table : String) (k : Nat) (xs : List Nat) : IO (List Nat) :=
  each (fun v => do
    if v > 100 then throw (IO.userError s!"{table}: {v} is too big")
    pure (v + k)) xs

def main : IO Unit := do
  IO.println (repr (tailStr "hello wörld" 4))
  IO.println (repr (tailStr "hello wörld" 5))
  IO.println (repr (tailStr "hello wörld" 50))
  IO.println ((papBig 1).map (· 17))
  IO.println ((papBig3 5).map (· 3 4 5 6 7 8 9 10 11 12 13 14 15 16))
  IO.println (ap17 sum17 7)
  IO.println (ap17 (fun a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q => a * q) 9)
  let g : Group := { name := "g", run := fun a => do IO.println s!"run {a}"; pure (a.toUInt32 + 1) }
  IO.println (← runGroup g 0)
  IO.println (← runGroup g 41)
  IO.println (← loadRows "tasks" 10 [1, 2, 3])
  try IO.println (← loadRows "tasks" 10 [1, 200, 3]) catch e => IO.println s!"error: {e}"

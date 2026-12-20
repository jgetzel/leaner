def s0 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 0), isTty := pure false }
def s1 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 1), isTty := pure false }
def s2 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 2), isTty := pure false }
def s3 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 3), isTty := pure false }
def s4 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 4), isTty := pure false }
def s5 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 5), isTty := pure false }
def s6 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 6), isTty := pure false }
def s7 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 7), isTty := pure false }
def s8 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 8), isTty := pure false }
def s9 (r : IO.Ref Nat) : IO.FS.Stream := { flush := pure (), read := fun _ => pure .empty, write := fun _ => pure (), getLine := pure "", putStr := fun s => r.modify (· + s.length + 9), isTty := pure false }

@[noinline] def useAll (r : IO.Ref Nat) (k : Nat) : IO Unit := (#[s0 r, s1 r, s2 r, s3 r, s4 r, s5 r, s6 r, s7 r, s8 r, s9 r][k % 10]!).putStr "x"

def main : IO Unit := do
  let r ← IO.mkRef 0
  for k in [0:10] do useAll r k
  IO.println s!"sum {← r.get}"
  let old ← IO.setStdout (s3 r)
  IO.println "to s3"
  let _ ← IO.setStdout old
  let olde ← IO.setStderr (s4 r)
  IO.eprintln "to s4"
  let _ ← IO.setStderr olde
  let oldi ← IO.setStdin (s5 r)
  let l ← (← IO.getStdin).getLine
  let _ ← IO.setStdin oldi
  IO.println s!"sum {← r.get} line {l.length} stdin {(← (← IO.getStdin).getLine).length}"
  for _ in [0:3] do IO.println "Hello World"
  IO.eprintln "done"

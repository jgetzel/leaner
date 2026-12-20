structure PwLog where
  pages : Array UInt32
  log : Array (Nat × Nat)
  n : Nat
  gen : UInt32

def PwLog.empty (w : Nat) : PwLog := { pages := Array.replicate w 0, log := #[], n := 0, gen := 0 }

def PwLog.ins (l : PwLog) (d i : Nat) : PwLog :=
  match d with
  | 0 => { l with log := l.log.push (i, l.n) }
  | d + 1 =>
    let l := ({ l with n := l.n + 1 } : PwLog).ins d i
    { l with gen := l.gen + 1 }

def PwLog.write (l : PwLog) (i : Nat) (v : UInt32) : PwLog :=
  let l := l.ins 2 i
  { l with pages := l.pages.set! (i % l.pages.size) v }

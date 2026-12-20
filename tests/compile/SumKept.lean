import Leaner.Annot.Expect
structure Mark where
  n : Nat
  free : Array UInt32
  ok : Bool

structure Pg where
  flags : Array UInt8
  sizes : Array UInt64
  stmt : Mark
  writes : UInt64

structure St where
  pg : Pg
  saved : List Pg := []
  count : UInt64
  last : UInt64

structure Err where
  kind : UInt8
  msg : String

abbrev SM := EStateM Err St

def perr {α : Type} (m : String) : SM α := throw ⟨1, m⟩

def stmt (i : Nat) : Nat → SM Unit
  | 0 => perr "too deep"
  | depth + 1 => do
    let s ← get
    if i % 11 == 10 then
      set { s with saved := (s.pg :: s.saved).take 3 }
      return
    if i % 13 == 12 then
      match s.saved with
      | p :: r => set { s with pg := p, saved := r }; return
      | [] => perr "nothing saved"
    let n := s.pg.flags.size
    let j := i % n
    if i % 89 == 88 then perr s!"stmt {i}"
    let m := s.pg.stmt
    let m := { m with n := i, free := if m.free.size > 64 then #[] else m.free.push j.toUInt32 }
    set { s with pg := { s.pg with flags := s.pg.flags.set! j 1, sizes := s.pg.sizes.set! j i.toUInt64, writes := s.pg.writes + 1, stmt := m },
                 count := s.count + 1, last := i.toUInt64 }
    if i % 97 == 0 then stmt (i + 1) depth

@[noinline] def run (k : Nat) : SM Unit := do
  for i in [0:k] do
    try stmt i 3 catch e => if e.kind == 1 then pure () else throw e

@[expect run, noc "^static lean_object\\* l_stmt___hpl__t[A-Za-z_]*\\("]
def main (args : List String) : IO Unit := do
  let pages := (args.head? >>= String.toNat?).getD 1000
  let k := ((args.drop 1).head? >>= String.toNat?).getD 20000
  let m0 : Mark := ⟨pages, #[], true⟩
  let s0 : St := { pg := { flags := Array.replicate pages 0, sizes := Array.replicate pages 0, stmt := m0, writes := 0 }, count := 0, last := 0 }
  match (run k).run s0 with
  | .ok _ s => IO.println s!"{s.count} {s.last} {s.pg.writes} {s.saved.length} {s.pg.stmt.n} {s.pg.stmt.free.size} {s.pg.flags.foldl (fun a b => a + b.toNat) 0} {s.pg.sizes.foldl (· + ·) 0}"
  | .error e _ => IO.println s!"error {e.msg}"

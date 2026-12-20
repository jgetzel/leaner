import Leaner.Annot.Expect
inductive Op where
  | inc (n : Int32)
  | move (n : Int)
  | loop (body : Array Op)

structure Machine where
  tape : Array Int32
  pos : Nat
  sum1 : Int32
  sum2 : Int32

partial def eval (ops : Array Op) (m : Machine) : Machine := Id.run do
  let ⟨tape, pos, sum1, sum2⟩ := m
  let mut tape := tape
  let mut pos := pos
  let mut sum1 := sum1
  let mut sum2 := sum2
  for op in ops do
    match op with
    | .inc n =>
      tape := tape.modify pos (· + n)
      sum1 := sum1 + tape[pos]!
    | .move n =>
      pos := (pos + n).toNat
      if pos >= tape.size then tape := tape ++ Array.replicate tape.size 0
    | .loop body =>
      while tape[pos]! != 0 do
        let ⟨t, p, s1, s2⟩ := eval body ⟨tape, pos, sum1, sum2⟩
        tape := t
        pos := p
        sum1 := s1
        sum2 := s2 + 1
  return ⟨tape, pos, sum1, sum2⟩

def prog : Array Op :=
  #[.inc 5, .loop #[.move 1, .inc 3, .move (-1), .inc (-1)], .move 4, .move (-8), .inc 2, .move (-9223372036854775808), .move 3]

@[noinline] def run (n : Nat) : Machine := eval prog ⟨Array.replicate n 7, 0, 0, 0⟩

def fmt (m : Machine) : String := s!"{m.tape.size} {m.tape.foldl (· + ·) 0} {m.tape[1]!} {m.pos} {m.sum1} {m.sum2}"

@[noinline] def keep (n : Nat) : String := let t := Array.replicate n (7 : Int32); let m := eval prog ⟨t, 0, 0, 0⟩; s!"{t.size} {t[0]!} {fmt m}" -- keep

@[expect run, without "^.*-- keep$",
  exec,
  c "= hpl_a[0-9]+_append\\(" in "eval\\.spec_1\\._hpl$",
  c "= hpl_a[0-9]+_set\\(" in "eval\\.spec_1\\._hpl$",
  noc "= hpl_a[0-9]+_(append|set)_u\\(" in "eval\\.spec_1\\._hpl$",
  noc "= l_Int_toNat\\(" in "eval\\.spec_1\\._hpl$",
  c "= hpl_a[0-9]+_append_u\\(" in "eval\\.spec_1\\._hpl$" lib "without",
  c "= hpl_a[0-9]+_set_u\\(" in "eval\\.spec_1\\._hpl$" lib "without",
  noc "= hpl_a[0-9]+_(append|set)\\(" in "eval\\.spec_1\\._hpl$" lib "without",
  noc "= l_Int_toNat\\(" in "eval\\.spec_1\\._hpl$" lib "without"]
def main : IO Unit := do
  IO.println (fmt (run 1))
  IO.println (fmt (run 3))
  IO.println (keep 1) -- keep
  IO.println (keep 3) -- keep

import Leaner.Annot.Expect
inductive Op where
  | inc (n : Int32)
  | move (n : Int)
  | print
  | loop (body : Array Op)

structure Machine where
  tape : Array Int32
  pos : Nat
  sum1 : Int32
  sum2 : Int32

@[expect decl, c "[a-z_]\\(\\(\\*\\(lean_object\\*\\*\\)\\(\\(char\\*\\)_io \\+ 8\\)\\)\\)" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.forIn'Unsafe\\.loop\\._at_\\.eval\\.spec_1\\._hpl", c "___io\\(x_[0-9]*, \\(hpl_s[0-9]*\\*\\)_io\\);$" "^x_[0-9]* = \\*\\(hpl_s[0-9]*\\*\\)_io;$" in "^_private\\.Init\\.Data\\.Array\\.Basic\\.0\\.Array\\.forIn'Unsafe\\.loop\\._at_\\.eval\\.spec_1\\._hpl", noc "\\(\\*\\([a-z_0-9]*\\*\\)\\(\\(char\\*\\)_io \\+ " under "-Z disable=slot", variant "-Z disable=slot", variant "-Z disable=tuple"]
partial def eval (ops : Array Op) (m : Machine) : Machine := Id.run do
  let ⟨tape, pos, sum1, sum2⟩ := m
  let mut tape := tape
  let mut pos := pos
  let mut sum1 := sum1
  let mut sum2 := sum2
  for op in ops do
    match op with
    | .inc n => tape := tape.modify pos (· + n)
    | .move n =>
      pos := (pos + n).toNat
      if pos >= tape.size then tape := tape ++ Array.replicate tape.size 0
    | .loop body =>
      while tape[pos]! != 0 do
        let ⟨t, p, s1, s2⟩ := eval body ⟨tape, pos, sum1, sum2⟩
        tape := t
        pos := p
        sum1 := s1
        sum2 := s2
    | .print =>
      sum1 := (sum1 + tape[pos]!) % 255
      sum2 := (sum2 + sum1) % 255
  return ⟨tape, pos, sum1, sum2⟩

@[expect decl]
partial def twice (d : Nat) (m : Machine) : Machine :=
  if d == 0 then { m with sum1 := m.sum1 + 1, tape := m.tape.push m.sum2 } else
  let a := twice (d - 1) { m with pos := m.pos + 1, sum2 := m.sum2 + 3 }
  let b := twice (d - 1) { a with sum2 := m.sum2 + a.sum1, pos := m.pos }
  { b with sum1 := b.sum1 + m.sum1 * 2 + a.sum2, pos := a.pos + m.pos + b.pos }

@[expect decl]
partial def swp (d : Nat) (m : Machine) : Machine := Id.run do
  let mut m := m
  for i in [0:d] do
    m := { m with sum1 := m.sum2, sum2 := m.sum1 + 1 }
    if i % 2 == 0 then
      m := swp (d - 1) { m with sum1 := m.sum2 - 2, sum2 := m.sum1, pos := m.pos + i }
  return { m with sum1 := m.sum2 * 3, sum2 := m.sum1 }

@[expect decl]
partial def keep (d : Nat) (m : Machine) : Machine :=
  if d == 0 then { m with sum2 := m.sum2 + 7 } else
  let o := keep (d - 1) ⟨#[1, 2], d, m.sum2, m.sum1⟩
  let n := keep (d - 1) { m with sum1 := m.sum1 + o.sum2 }
  { n with pos := n.pos + m.pos + o.pos, sum2 := n.sum2 - m.sum2 + o.sum1, tape := n.tape ++ o.tape }

@[expect run]
def main : IO Unit := do
  let inner := #[.move 2, .inc 3, .loop #[.inc (-1), .move 1, .inc 2, .move (-1)], .move (-2)]
  let ops := #[.inc 9, .loop (#[.move 1, .inc 7, .print] ++ inner ++ #[.move (-1), .inc (-1)]), .move 40, .inc 5, .print, .move (-100), .print]
  let pr (m : Machine) : IO Unit := IO.println s!"{m.tape} {m.pos} {m.sum1} {m.sum2}"
  pr (eval ops ⟨#[0], 0, 0, 0⟩)
  pr (eval ops ⟨#[3, 0, 0, 5], 1, 250, 4⟩)
  pr (twice 5 ⟨#[4], 2, 10, 20⟩)
  pr (swp 6 ⟨#[4], 2, 10, 20⟩)
  pr (keep 5 ⟨#[4], 2, 10, 20⟩)

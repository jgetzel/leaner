import Leaner.Annot.Expect
inductive Op where
  | inc (n : Int32)
  | move (n : Int)
  | print
  | loop (body : List Op)

structure Machine where
  tape : Array Int32
  pos : Nat
  sum1 : Int32
  sum2 : Int32

@[expect decl,
  c "^hpl_s[0-9]* x_0 = _p0;$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple",
  c "\\(\\(1 \\? x_[0-9]* : x_[0-9]*\\), x_[0-9]*\\);$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple",
  c "^return \\(1 \\? x_0 : x_0\\);$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple",
  c "^x_[0-9]+ = hpl_a[0-9]+_get_bang\\(x_[0-9]+, x_[0-9]+, x_[0-9]+\\);$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple" ≥ 2,
  c "^static void [A-Za-z0-9_]*___io\\(hpl_s[0-9]*\\* x_0, .*\\) \\{$" "^hpl_s[0-9]* _r;$" "^_r = [A-Za-z0-9_]*___v\\(\\*x_0, " "^\\*x_0 = _r;$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple",
  c "^[A-Za-z0-9_]*___io\\(&x_0, [^)]*\\);$" in "^List\\.foldl\\._at_\\.step\\.spec_0" under "-Z disable=tuple",
  noc "___io\\(" under "-Z disable=inout",
  oracle "^oracle\tsummary\t.*\tfailures=0\t"]
partial def step (m : Machine) : Op → Machine
  | .inc n => { m with tape := m.tape.modify m.pos (· + n) }
  | .move n =>
    let pos := (m.pos + n).toNat
    { m with pos, tape := if pos >= m.tape.size then m.tape ++ Array.replicate m.tape.size 0 else m.tape }
  | .print =>
    let sum1 := (m.sum1 + m.tape[m.pos]!) % 255
    { m with sum1, sum2 := (m.sum2 + sum1) % 255 }
  | .loop body => if m.tape[m.pos]! == 0 then m else step (body.foldl step m) (.loop body)

@[noinline, expect decl] def far (m : Machine) (k : Int32) : Machine := { m with sum1 := m.sum1 + k, sum2 := m.sum2 - k }

@[noinline, expect decl] def run (ops : List Op) (m : Machine) (k : Int32) : Machine := far (ops.foldl step m) k

@[expect run]
def main : IO Unit := do
  let inner := [.move 2, .inc 3, .loop [.inc (-1), .move 1, .inc 2, .move (-1)], .move (-2)]
  let ops := [.inc 9, .loop ([.move 1, .inc 7, .print] ++ inner ++ [.move (-1), .inc (-1)]), .move 40, .inc 5, .print, .move (-100), .print]
  let m := run ops ⟨#[0], 0, 0, 0⟩ 3
  IO.println s!"{m.tape} {m.pos} {m.sum1} {m.sum2}"

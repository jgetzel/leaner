import Leaner.Annot.Expect
inductive Op where
  | push (n : Int)
  | load (k : Nat)
  | store (k : Nat)
  | add
  | jnz (t : Nat)
  | halt
deriving Inhabited

structure M where
  pc : Nat := 0
  stack : Array Int := #[]
  regs : Array Int
  steps : Nat := 0

def M.pop (m : M) : Int × M := (m.stack.back!, { m with stack := m.stack.pop })

def run (code : Array Op) (nregs : Nat) : M := Id.run do
  let mut m : M := { regs := Array.replicate nregs 0 }
  let mut fuel := 100000000
  while fuel > 0 do
    fuel := fuel - 1
    m := { m with steps := m.steps + 1 }
    match code[m.pc]! with
    | .push n => m := { m with stack := m.stack.push n, pc := m.pc + 1 }
    | .load k => m := { m with stack := m.stack.push m.regs[k]!, pc := m.pc + 1 }
    | .store k =>
      let (v, m') := m.pop
      m := { m' with regs := m'.regs.set! k v, pc := m'.pc + 1 }
    | .add =>
      let (b, m1) := m.pop
      let (a, m2) := m1.pop
      m := { m2 with stack := m2.stack.push (a + b), pc := m2.pc + 1 }
    | .jnz t =>
      let (v, m') := m.pop
      m := { m' with pc := if v != 0 then t else m'.pc + 1 }
    | .halt => break
  return m

@[expect run,
  c "= hpl_a[0-9]+_pop_u\\(" in "fn:_hpl__fast___hpl_u\\(",
  c "= hpl_a[0-9]+_push_u\\(" in "fn:_hpl__fast___hpl_u\\(",
  c "= hpl_a[0-9]+_set_bang_u\\(" in "fn:_hpl__fast___hpl_u\\(",
  noc "= hpl_a[0-9]+_(push|pop|set_bang)\\(" in "fn:_hpl__fast___hpl_u\\(",
  c "_hpl__fast___hpl_u\\(" in "^main(\\._hpl)?$"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 100000
  let code := #[Op.push n, .store 0, .load 0, .load 1, .add, .store 1, .load 0, .push (-1), .add, .store 0, .load 0, .jnz 2, .halt]
  let m := run code 2
  IO.println s!"{m.steps} {m.stack.size} {m.regs[1]!}"

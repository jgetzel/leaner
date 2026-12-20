import Leaner.Annot.Expect

structure P where
  a : Nat
  b : Nat

def step (p : P) : P := { a := p.b, b := p.a + p.b }

def unused (n : Nat) : Nat := n * n + 1

@[export dead_test_api] def api (n : Nat) : Nat := n + 2

def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def inc (n : Nat) : Nat := n + 1

@[expect run,
  exec,
  exec args "x",
  variant "-Z disable=dead",
  c "^static lean_object\\* l_unused\\(lean_object\\* x_[0-9]*\\) \\{$",
  noc "^LEAN_EXPORT .* l_unused\\(",
  c "^LEAN_EXPORT .* l_unused\\(.*\\) \\{$" under "-Z disable=dead",
  noobj " l_unused$" tool "nm",
  obj " T dead_test_api$" tool "nm",
  obj " T initialize_tests_compile_Dead$" tool "nm",
  samec "^static " with "LEAN_EXPORT " under "-Z disable=dead"]
def main (args : List String) : IO Unit := do
  let mut p : P := ⟨0, 1⟩
  for _ in [0:20 + args.length] do p := step p
  let g : Nat → Nat := if args.isEmpty then inc else (· * 2)
  IO.println s!"{p.a} {p.b} {twice g 5}"

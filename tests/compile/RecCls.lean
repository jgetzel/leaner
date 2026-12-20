import Leaner.Annot.Expect
inductive T where
  | eps
  | cls (neg : Bool) (ranges : List (Char × Char))
  | seq (a b : T)
  | star (a : T)

def T.size : T → Nat
  | .seq a b => 1 + a.size + b.size
  | .star a => 1 + a.size
  | _ => 1

def T.mk (n : Nat) : T :=
  match n with
  | 0 => .cls false [('a', 'z')]
  | n + 1 => .seq (T.mk n) (.star (.cls true [('0', '9'), ('x', 'x')]))

@[expect hout " site .* conv .*O\\(n\\)" under "--report" except "elim|Elim| site (T\\.mk|T\\.size|[^ ]*\\.main\\.spec_0|[^ ]*\\.main\\.spec_0\\._redArg)#" × 0,
  herr " site .* conv .*O\\(n\\)" under "--report" except "elim|Elim| site (T\\.mk|T\\.size|[^ ]*\\.main\\.spec_0|[^ ]*\\.main\\.spec_0\\._redArg)#" × 0]
def main : IO Unit := do
  let mut t := T.mk 3
  let mut s := 0
  for i in [0:5] do
    t := .seq t (T.mk i)
    s := s + t.size
  IO.println s

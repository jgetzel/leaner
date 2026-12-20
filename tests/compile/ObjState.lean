import Std.Data.HashMap
import Leaner.Annot.Expect
open Std

structure Machine where
  fns : HashMap String Nat
  out : Array String := #[]
  steps : Nat := 0

@[noinline, expect decl,
  c "(hpl_s[0-9]+) hpl_l_tick[^ (]*\\(\\1 x_0\\) \\{$" in "^tick\\._hpl$",
  c "= lean_nat_add\\(" in "^tick\\._hpl$",
  noc "(lean|hpl)_alloc_ctor|lean_ctor_(get|set)|hpl_s[0-9]+_(un)?box" in "^tick\\._hpl$"] def tick (m : Machine) : Machine := { m with steps := m.steps + 1 }
@[noinline, expect decl,
  c "^(x_[0-9]+) = lean_array_push\\(" "…" "= \\(hpl_s[0-9]+\\)\\{\\.f0 = x_[0-9]+, \\.f1 = \\1, \\.f2 = x_[0-9]+\\};$" in "^bump\\._hpl$",
  noc "(lean|hpl)_alloc_ctor|lean_ctor_(get|set)|hpl_s[0-9]+_(un)?box" in "^bump\\._hpl$"] def bump (m : Machine) (s : String) : Machine × Nat := ({ m with out := m.out.push s }, m.steps)

@[noinline] def drive (n : Nat) : Int := Id.run do
  let mut m : Machine := { fns := {} }
  let mut acc : Int := 0
  for i in [0:n] do
    m := tick m
    let (m', k) := bump m (toString i)
    m := m'
    acc := acc - (k : Int) + (i : Int)
  return acc + m.steps + m.out.size

@[expect run] def main : IO Unit := IO.println s!"{drive 1000} {drive 7}"

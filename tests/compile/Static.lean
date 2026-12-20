import Leaner.Annot.Expect
def tab32 : Array UInt32 := #[0xdeadbeef, 7, 0, 0xffffffff, 12345]
def tab64 : Array UInt64 := #[0xfffffffffffffffe, 1, 0x123456789abcdef0]
def tabU : Array USize := #[3, 1, 4, 1, 5]

@[noinline, expect decl,
  c "hpl_sg_l_tab" in "^at32$", noc "lean_array_get|lean_inc" in "^at32$"] def at32 (i : Nat) : UInt32 := tab32[i]!
@[noinline, expect decl,
  c "hpl_sg_l_tab" in "^at64$", noc "lean_array_get|lean_inc" in "^at64$"] def at64 (i : Nat) : UInt64 := tab64[i]!
@[noinline, expect decl,
  c "hpl_sg_l_tab" in "^atU$", noc "lean_array_get|lean_inc" in "^atU$"] def atU (i : Nat) : USize := tabU[i]!

@[noinline, expect decl] def sz (n : Nat) : Nat := tab32.size + tab64.size + n
@[noinline] def sum32 (a : Array UInt32) : UInt32 := a.foldl (· + ·) 0
@[noinline, expect decl] def viaCall (n : UInt32) : UInt32 := sum32 tab32 + n
@[noinline, expect decl] def written (i : Nat) : UInt32 := (tab32.set! 1 99)[i]! + tab32[1]!

@[expect run] def main : IO Unit := do
  for i in [0:7] do
    IO.println s!"{i} {at32 i} {at64 i} {atU i}"
  IO.println s!"{sz 1} {viaCall 1} {written 1} {written 0}"

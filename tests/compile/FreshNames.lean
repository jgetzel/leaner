import Leaner.Annot.Expect
def zipMul (as bs : Array Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < as.size then
    if h2 : i < bs.size then zipMul as bs (i + 1) (acc.push (as[i] * bs[i])) else acc
  else acc
termination_by as.size - i

def zipAdd (as bs : Array Nat) (i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < as.size then
    if h2 : i < bs.size then zipAdd as bs (i + 1) (acc.push (as[i] + bs[i])) else acc
  else acc
termination_by as.size - i

@[noinline] def dot (as bs : Array Nat) : Nat := (zipMul as bs 0 #[]).foldl (· + ·) 0
@[noinline] def sumAdd (as bs : Array Nat) : Nat := (zipAdd as bs 0 #[]).foldl (· + ·) 0

@[noinline] def zipMul._hpl_fuse_0 (n : Nat) : Nat := n * 7 + 1
@[noinline] def zipAdd._hpl_fuse_1._hpl_loop (as : Array Nat) (n : Nat) : Nat := as.size + n * 11

@[expect run,
  c "^/\\* hpl: zipMul._hpl_fuse_0 \\*/$" × 1,
  c "^/\\* hpl: zipMul._hpl_fuse_[0-9][0-9][0-9][0-9][0-9][0-9]+ \\*/$" × 1,
  c "^/\\* hpl: zipAdd._hpl_fuse_1._hpl_loop \\*/$" × 1,
  c "^/\\* hpl: zipAdd._hpl_fuse_[0-9][0-9][0-9][0-9][0-9][0-9]+._hpl_loop \\*/$" × 1]
def main : IO Unit := do
  for (a, b) in [((#[] : Array Nat), (#[1] : Array Nat)), (#[1, 2, 3], #[4, 5, 6, 7]), (Array.range 10, Array.range 8)] do
    IO.println s!"{dot a b} {sumAdd a b} {zipMul._hpl_fuse_0 a.size} {zipAdd._hpl_fuse_1._hpl_loop b a.size}"

import Leaner.Annot.Expect
import Leaner.Annot.NoAlloc

def step (x : Nat) : Nat := x * 3 + 1

@[cold, noinline, expect decl,
  herr "^inline\tboom\tstep\tkept\tthe caller is cold$" under "--decl boom --explain" × 2,
  herr "^inline\tfine\tstep\tinlined\tsize=[0-9]+$" under "--decl fine --explain" × 2]
def boom (x : Nat) : Nat := step (step x)

@[noinline, expect decl] def fine (x : Nat) : Nat := step (step x)
@[cold, noinline, expect decl, c "noinline, cold" in "^List\\.range\\.loop\\._hpl_lib(\\._hpl_fwd\\._hpl_fuse_[0-9]+)?(\\._hpl_f[0-9a-f]+)?$"]
def boomR (n : Nat) : Nat := (List.range n).foldl (· + ·) 0

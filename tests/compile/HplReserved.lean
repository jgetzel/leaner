import Leaner.Annot.Expect
@[noinline] def bump : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: bump xs

@[noinline] def keep (a : Array Nat) (k : Nat) : List Nat := (a.filter (· % 3 != k)).toList

@[noinline] def flipFront (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let mut a := a
  let mut i := 0
  while 2 * i < k do
    a := a.swapIfInBounds i (k - i)
    i := i + 1
  return a

@[noinline] def repPush (n : Nat) : FloatArray := (List.replicate n 0.5).foldl FloatArray.push (FloatArray.emptyWithCapacity n)

@[noinline] def strOf (a : Array Char) : String := String.ofList a.toList

@[noinline] def rotate (perm : Array Nat) (r : Nat) : Array Nat :=
  (perm.extract 1 (r + 1)).push perm[0]! ++ perm.extract (r + 1) perm.size

structure G1 where
  h : UInt64 → UInt64
  k : Nat

@[noinline] def mkG1 (a : UInt64) (s : String) : G1 := { h := fun x => x * a + s.length.toUInt64, k := s.length }
@[noinline] def runG1 (g : G1) (x : UInt64) : UInt64 := g.h (g.h x) + g.k.toUInt64

@[noinline] def countKept (a : Array Nat) : Nat := (a.filter (· % 2 == 0)).size

@[noinline] def _hpl_lb (n : Nat) : Nat := n + 1
@[noinline] def _hpl_size (n : Nat) : Nat := n + 2
@[noinline] def _hpl_lb_new (n : Nat) : Nat := n + 3
@[noinline] def _hpl_lb_done (n : Nat) : Nat := n + 5
@[noinline] def _hpl_lb_link (n : Nat) : List Nat := [n, n + 6]
@[noinline] def _hpl_lb_hole (n : Nat) : Nat := n + 8
@[noinline] def _hpl_uswap (n : Nat) : Nat := n + 9
@[noinline] def _hpl_is_exclusive (n : Nat) : Bool := n % 2 == 0
@[noinline] def _hpl_entry_copy (a : Array Nat) : Array Nat := a.push 11
@[noinline] def _hpl_spare_arr (n : Nat) : Nat := n + 12
@[noinline] def _hpl_spare_sarr (n : Nat) : Nat := n + 13
@[noinline] def _hpl_fa_fill (n : Nat) : Nat := n + 14
@[noinline] def _hpl_str_of_arr (n : Nat) : String := s!"str {n}"
@[noinline] def _hpl_clo_keep (n : Nat) : Nat := n + 16
@[noinline] def _hpl_copy_owned (n : Nat) : Nat := n + 17
@[noinline] def «_hpl_excl».«Array.push» (n : Nat) : Nat := n + 19
@[noinline] def «_hpl_cat».bE1E2 (n : Nat) : Nat := n + 21
@[noinline] def _hpl_lb._hpl_r (n : Nat) : Nat := n + 23

@[extern "lean_nat_add"] opaque _hpl_lb_snoc (a b : @& Nat) : Nat
@[extern "lean_nat_sub"] opaque _hpl_lb_fin (a b : @& Nat) : Nat
@[extern "lean_nat_mul"] opaque _hpl_copy_spine (a b : @& Nat) : Nat
@[extern "lean_nat_add"] opaque «_hpl_excl».«Array.set!» (a b : @& Nat) : Nat
@[extern "lean_nat_sub"] opaque «_hpl_cat».oE1E2 (a b : @& Nat) : Nat

@[expect run,
  noc "hplSrc",
  c "^/\\* hpl: _hpl_lb \\*/$" × 1,
  c "^/\\* hpl: _hpl_size \\*/$" × 1,
  c "^/\\* hpl: _hpl_lb_new \\*/$" × 1,
  c "^/\\* hpl: _hpl_entry_copy \\*/$" × 1,
  c "^/\\* hpl: _hpl_cat.bE1E2 \\*/$" × 1,
  c "^/\\* hpl: _hpl_lb._hpl_r \\*/$" × 1,
  c "hpl_lbf?_link\\(",
  c "hpl_arr_cat\\(",
  noc "hpl_ensure_spine\\(\\(lean_inc|hpl_ensure_spine\\(x_",
  oracle "^oracle\tsummary\t.*\tfailures=0\t" under "!-T cases=5"]
def main (_ : List String) : IO Unit := do
  let xs := (List.range 20).map (· * 3 % 7)
  let a := (List.range 30).toArray
  IO.println s!"{bump xs} {keep a 1} {flipFront a 9} {(repPush 4).toList} {strOf #['h', 'p', 'l']} {rotate a 4} {countKept a}"
  IO.println s!"{runG1 (mkG1 3 "ab") 5} {runG1 { h := fun x => x + 7, k := 2 } 9}"
  IO.println s!"{_hpl_lb 1} {_hpl_size 1} {_hpl_lb_new 1} {_hpl_lb_done 1} {_hpl_lb_link 1} {_hpl_lb_hole 1} {_hpl_uswap 1}"
  IO.println s!"{_hpl_is_exclusive 4} {_hpl_entry_copy #[1]} {_hpl_spare_arr 1} {_hpl_spare_sarr 1} {_hpl_fa_fill 1} {_hpl_str_of_arr 1}"
  IO.println s!"{_hpl_clo_keep 1} {_hpl_copy_owned 1} {«_hpl_excl».«Array.push» 1} {«_hpl_cat».bE1E2 1} {_hpl_lb._hpl_r 1}"
  IO.println s!"{_hpl_lb_snoc 30 4} {_hpl_lb_fin 30 4} {_hpl_copy_spine 30 4} {«_hpl_excl».«Array.set!» 30 4} {«_hpl_cat».oE1E2 30 4}"

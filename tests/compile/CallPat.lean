import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[expect decl] def firstOf : List (Nat → Option Nat) → Nat → Option Nat
  | [], _ => none
  | f :: fs, x => match f x with
    | some y => some y
    | none => firstOf fs x

@[noinline, expect decl] def useFirst (k : Nat) (m : UInt64) (x : Nat) : Option Nat :=
  let big := fun y => if y > k then some (y + 1) else none
  firstOf [big, fun y => if y.toUInt64 * m % 7 == 3 then some (y * 2) else none, big, fun y => if y % 5 == 0 then some k else none] x

@[expect decl] def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

@[noinline, expect decl] def useIter (s : String) (k n x : Nat) : Nat := iter (fun y => (y * k + s.length) % 1000003) n x

@[expect decl] def both (f : Nat → Nat) (p : Nat → Bool) : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => both f p xs (if p x then a + f x else a)

@[noinline, expect decl] def useBoth (k : Nat) (xs : List Nat) : Nat := both (· * k) (· % 3 != k % 3) xs 0

@[expect decl] def grow (fs : List (Nat → Nat)) : Nat → Nat → Nat
  | 0, x => fs.foldl (fun a f => f a % 1000003) x
  | n + 1, x => grow ((· + n) :: fs) n (x + 1)

@[noinline, expect decl] def useGrow (n x : Nat) : Nat := grow [(· * 2)] n x

@[noinline, expect decl] def useUnknown (fs : List (Nat → Option Nat)) (x : Nat) : Option Nat := firstOf ((fun y => if y == 4 then some 0 else none) :: fs) x

def workload (z : Nat) : IO Nat := do
  let mut acc := 0
  for i in [0, 1, 4, 10, 33, 1000, 10 ^ 30] do
    let a := useFirst (z + 9) (i.toUInt64 + 2) i
    let b := useIter (toString i) (i + 3) (i % 50) z
    let c := useBoth (i + 1) [1, 2, i, 7, 9, i * 3]
    let d := useGrow (i % 9) i
    let e := useUnknown [fun y => some (y + z), fun _ => none] i
    IO.println s!"{a} {b} {c} {d} {e}"
    acc := (acc + a.getD 1 + b + c + d + e.getD 2) % 1000000007
  return acc

@[expect flags "--runtime" "lean", run, herr "^callpat\tuseFirst\tx_[0-9]*\tfirstOf\tspecialised\tcopy=firstOf._hpl_cp_[0-9]*" under "--explain", herr "^callpat\tuseIter\tx_[0-9]*\titer\tspecialised\tcopy=iter._hpl_cp_[0-9]*" under "--explain", herr "^callpat\titer._hpl_cp_[0-9]*\tx_[0-9]*\titer\tspecialised\tcopy=iter._hpl_cp_[0-9]*" under "--explain", herr "^callpat\tuseBoth\tx_[0-9]*\tboth\tspecialised\tcopy=both._hpl_cp_[0-9]*" under "--explain", herr "^callpat\tuseGrow\tx_[0-9]*\tgrow\tspecialised\tcopy=grow._hpl_cp_[0-9]" under "--explain", herr "^callpat\tgrow._hpl_cp_[0-9]*\tx_[0-9]*\tgrow\tkept\tpattern deeper than the originating call's \\(2\\)" under "--explain", herr "^callpat\tuseUnknown\tx_[0-9]*\tfirstOf\tspecialised\tcopy=firstOf._hpl_cp_[0-9]*\tpattern=ctor1/2.0.0\\(o0=pap\\(useUnknown._lam_0/1\\), o1=_\\);-" under "--explain", herr "^callpat\t.*\tspecialised\tcopy=grow._hpl_cp_" under "--explain" ≤ 3, noc "lean_alloc_closure|lean_apply|lean_closure_object" in "^useFirst$", noc "lean_alloc_closure|lean_apply|lean_closure_object" in "^useIter$", noc "lean_alloc_closure|lean_apply|lean_closure_object" in "^useBoth$", noc "lean_alloc_closure|lean_apply|lean_closure_object" in "^iter._hpl_cp_[0-9]*$", noc "lean_alloc_closure|lean_apply|lean_closure_object" in "^both._hpl_cp_[0-9]*$", noc "_hpl__cp_" under "-Z disable=callpat", out "^leak 0$"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println s!"checksum {← workload z}"
  let b ← liveBlocks
  IO.println s!"checksum {← workload z}"
  let c ← liveBlocks
  IO.println s!"leak {(c : Int) - b}"
  return 0

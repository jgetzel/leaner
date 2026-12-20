import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[extern "hpl_addr"] opaque addr (a : @& Array Nat) : IO Nat

@[inline] def revL (p : Array α) [Inhabited α] : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  for i in [0:p.size] do
    q := q.push p[p.size - 1 - i]!
  return q

@[inline] def rotL (p : Array α) [Inhabited α] (k : Nat) : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  for i in [k:p.size] do q := q.push p[i]!
  for i in [0:k] do q := q.push p[i]!
  return q

@[inline] def flipL (p : Array α) [Inhabited α] (k : Nat) : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  for i in [0:k+1] do q := q.push p[k - i]!
  for i in [k+1:p.size] do q := q.push p[i]!
  return q

@[inline] def rot1L (p : Array α) [Inhabited α] (r : Nat) : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  for i in [1:r+1] do q := q.push p[i]!
  q := q.push p[0]!
  for i in [r+1:p.size] do q := q.push p[i]!
  return q

def revDown (p : Array α) [Inhabited α] (i : Nat) (acc : Array α) : Array α :=
  if i = 0 then acc else revDown p (i - 1) (acc.push p[i - 1]!)

@[inline] def revR (p : Array α) [Inhabited α] : Array α := revDown p p.size #[]

@[inline] def rorW (p : Array α) [Inhabited α] : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  q := q.push p[p.size - 1]!
  let mut i := 0
  while i < p.size - 1 do
    q := q.push p[i]!
    i := i + 1
  return q

@[inline] def shiftL (p : Array α) [Inhabited α] : Array α := Id.run do
  let mut q := Array.mkEmpty p.size
  for i in [0:p.size] do q := q.push p[i + 1]!
  return q

@[inline] def takeRevL (p : Array α) [Inhabited α] (k : Nat) : Array α := Id.run do
  let mut q := Array.mkEmpty k
  for i in [0:k] do q := q.push p[k - 1 - i]!
  return q

@[inline] def dupL (p : Array α) [Inhabited α] : Array α := Id.run do
  let h := p.size / 2
  let mut q := Array.mkEmpty p.size
  for i in [0:p.size - h] do q := q.push p[i]!
  for i in [0:h] do q := q.push p[i]!
  return q

@[noinline, expect emitted] def revN (p : Array Nat) : Array Nat := revL p
@[noinline, expect emitted] def revS (p : Array String) : Array String := revL p
@[noinline, expect emitted] def rotN (p : Array Nat) (k : Nat) : Array Nat := rotL p k
@[noinline, expect emitted] def rotS (p : Array String) (k : Nat) : Array String := rotL p k
@[noinline, expect emitted] def flipN (p : Array Nat) (k : Nat) : Array Nat := flipL p k
@[noinline, expect emitted] def flipS (p : Array String) (k : Nat) : Array String := flipL p k
@[noinline, expect emitted] def rot1N (p : Array Nat) (r : Nat) : Array Nat := rot1L p r
@[noinline, expect emitted] def rot1S (p : Array String) (r : Nat) : Array String := rot1L p r
@[noinline, expect emitted] def revRN (p : Array Nat) : Array Nat := revR p
@[noinline, expect emitted] def revRS (p : Array String) : Array String := revR p
@[noinline, expect emitted] def rorN (p : Array Nat) : Array Nat := rorW p
@[noinline, expect emitted] def rorS (p : Array String) : Array String := rorW p
@[noinline, expect emitted] def shiftN (p : Array Nat) : Array Nat := shiftL p
@[noinline, expect emitted] def shiftS (p : Array String) : Array String := shiftL p
@[noinline, expect emitted] def takeRevS (p : Array String) (k : Nat) : Array String := takeRevL p k
@[noinline, expect emitted] def dupS (p : Array String) : Array String := dupL p
@[noinline, expect emitted] def revKeep (p : Array String) : Array String × Nat := (revL p, p.size)

@[expect flags "--runtime" "lean", emitted] partial def flips (perm : Array Nat) (n : Nat) : Nat :=
  match perm[0]! with
  | 0 => n
  | k => flips (flipL perm k) (n + 1)

@[expect emitted] def spin (p : Array String) : Nat → Array String
  | 0 => p
  | m + 1 => if p.size == 0 then p else spin (rot1L p (m % p.size)) m

def upto (f : Nat → α) (n i : Nat) (a : Array α) : Array α := if i < n then upto f n (i + 1) (a.push (f i)) else a
termination_by n - i

@[noinline] def strs (n : Nat) : Array String := upto (fun i => s!"s{i}") n 0 #[]
@[noinline] def nats (n : Nat) : Array Nat := upto (fun i => if i % 3 == 2 then i + 2 ^ 70 else i) n 0 #[]

@[noinline, expect emitted] def dupFresh (n : Nat) : Array String := dupL (strs n)

@[noinline, expect emitted] def inPlace (n : Nat) : IO (List (String × Bool)) := do
  let mut out := []
  let p := nats (n + 0)
  let a ← addr p
  let q := revL p
  out := out ++ [("rev", a == (← addr q))]
  let p := nats (n + 1)
  let a ← addr p
  let q := rotL p 3
  out := out ++ [("rot", a == (← addr q))]
  let p := nats (n + 2)
  let a ← addr p
  let q := flipL p 4
  out := out ++ [("flip", a == (← addr q))]
  let p := nats (n + 3)
  let a ← addr p
  let q := rot1L p 4
  out := out ++ [("rot1", a == (← addr q))]
  let p := nats (n + 4)
  let a ← addr p
  let q := revR p
  out := out ++ [("revR", a == (← addr q))]
  let p := nats (n + 5)
  let a ← addr p
  let q := rorW p
  out := out ++ [("ror", a == (← addr q))]
  return out

@[noinline] def natsT (_t n : Nat) : Array Nat := nats n
@[noinline] def strsT (_t n : Nat) : Array String := strs n

def round (d : Nat) : IO Unit := do
  for n in [0, 1, 2, 3, 6, 7 + d] do
    let a := strs n
    let b := nats n
    IO.println s!"rev {n} {revN (natsT 1 n)} {revS (strsT 2 n)} {revS a} {revRN (natsT 3 n)} {revRS (strsT 4 n)} {revRS a} {revKeep a} {a}"
    IO.println s!"ror {n} {rorN (natsT 5 n)} {rorS (strsT 6 n)} {rorS a}"
    IO.println s!"shift {n} {shiftN (natsT 7 n)} {shiftS (strsT 8 n)}"
    IO.println s!"dup {n} {dupS (strsT 9 n)} {dupS a} {takeRevS (strsT 10 n) (n / 2)} {takeRevS a n}"
    IO.println s!"spin {n} {spin a (3 + d)} {spin (strsT 11 n) (5 + d)} {a} {flips b 0} {b}"
    for k in [0, 1, 2, 5, 6, 7, 9] do
      IO.println s!"rot {n} {k} {rotN (natsT 12 n) k} {rotS (strsT 13 n) k} {rotS a k} {flipN (natsT 14 n) k} {flipS (strsT 15 n) k} {flipS a k} {rot1N (natsT 16 n) k} {rot1S (strsT 17 n) k} {rot1S a k} {a}"
  IO.println s!"long {revS (strsT 18 (150 + d))} {rotS (strsT 19 (150 + d)) 70} {flipS (strsT 20 (150 + d)) 100} {dupFresh (150 + d)} {spin (strsT 22 (90 + d)) 40}"
  IO.println s!"flips {flips #[3, 0, 4, 1, 2] d} {flips #[4, 2, 5, 1, 0, 3] 0} {flips #[0] 7} {spin (strs 5) (12 + d)}"

@[expect flags "-Z" "enable=inplace-perm",
  run,
  out "^leak 0 0$",
  err "^inplace rev true$",
  err "^inplace rot true$",
  err "^inplace flip true$",
  err "^inplace rot1 true$",
  err "^inplace revR true$",
  exec args "model" stderr ".",
  exec exit 0,
  agree "model" under "-Z enable=inplace-perm" stages "inplace-perm",
  herr "^inplace-perm\trevN\t" under "--explain" × 1,
  herr "^inplace-perm\trevS\t" under "--explain" × 1,
  herr "^inplace-perm\trotN\t" under "--explain" × 1,
  herr "^inplace-perm\trotS\t" under "--explain" × 1,
  herr "^inplace-perm\tflipN\t" under "--explain" × 1,
  herr "^inplace-perm\tflipS\t" under "--explain" × 1,
  herr "^inplace-perm\trot1N\t" under "--explain" × 1,
  herr "^inplace-perm\trot1S\t" under "--explain" × 1,
  herr "^inplace-perm\trevRN\t" under "--explain" × 1,
  herr "^inplace-perm\trevRS\t" under "--explain" × 1,
  herr "^inplace-perm\ttakeRevS\t" under "--explain" × 1,
  herr "^inplace-perm\tdupS\t" under "--explain" × 1,
  herr "^inplace-perm\tdupFresh\t" under "--explain" × 1,
  herr "^inplace-perm\trevKeep\t" under "--explain" × 1,
  herr "^inplace-perm\tflips\t" under "--explain" × 1,
  herr "^inplace-perm\tspin\t" under "--explain" × 1,
  herr "^inplace-perm\tinPlace\t" under "--explain" × 5,
  herr "^inplace-perm\trorN\t" under "--explain" × 0,
  herr "^inplace-perm\trorS\t" under "--explain" × 0,
  herr "^revprefix-perm\tflipN\tx_[0-9]+\tHplRt\\.Array\\.revPrefix$" under "--explain",
  herr "^revprefix-perm\tflipS\tx_[0-9]+\tHplRt\\.Array\\.revPrefix$" under "--explain",
  herr "^revprefix-perm\tflips\tx_[0-9]+\tHplRt\\.Array\\.revPrefix$" under "--explain",
  herr "^inplace-perm\trot1N\t.*fast=hpl_arr_rotl$" under "--explain",
  herr "^inplace-perm\trot1S\t.*fast=hpl_arr_rotl$" under "--explain",
  herr "^inplace-perm\tspin\t.*fast=hpl_arr_rotl$" under "--explain",
  herr "^inplace-perm-refused\tshiftN\t.*\tnever in bounds$" under "--explain",
  herr "^inplace-perm-refused\tshiftS\t.*\tnever in bounds$" under "--explain",
  herr "^inplace-perm" under "!--explain" × 0,
  noc "hpl_arr_cat\\(x" under "!--explain",
  c "hpl_arr_cat\\(x",
  mutant "" under "-T mutant-perm=noguard",
  mutant "(LEAN_LIKELY\\(lean_is_exclusive\\(own\\)\\)|lean_is_exclusive\\(p\\))" in "fn:hpl_arr_(cat|rotl)\\(" with "1",
  mutant "if \\(cover\\) \\{" in "fn:hpl_arr_cat\\(" with "if (1) {"]
def main (args : List String) : IO UInt32 := do
  if args == ["model"] then round 0; return 0
  round args.length
  let a ← liveBlocks
  round args.length
  let b ← liveBlocks
  round args.length
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  for (s, same) in ← inPlace 9 do IO.eprintln s!"inplace {s} {same}"
  return 0

import Leaner.Annot.Expect
def fannkuch (n : Nat) : Int × Nat := Id.run do
  let mut perm1 := Array.range n
  let mut count := Array.replicate n 0
  let mut flips := 0
  let mut nperm := 0
  let mut checksum : Int := 0
  let mut r := n
  while r > 0 do
    while r != 1 do
      count := count.set! (r - 1) r
      r := r - 1
    let mut perm := perm1
    let mut f := 0
    let mut k := perm[0]!
    while k != 0 do
      let mut i := 0
      while 2 * i < k do
        perm := perm.swapIfInBounds i (k - i)
        i := i + 1
      k := perm[0]!
      f := f + 1
    if f > flips then flips := f
    checksum := if nperm % 2 == 0 then checksum + f else checksum - f
    let mut more := true
    while more do
      if r == n then return (checksum, flips)
      let p0 := perm1[0]!
      for i in [0:r] do
        perm1 := perm1.set! i perm1[i + 1]!
      perm1 := perm1.set! r p0
      count := count.set! r (count[r]! - 1)
      if count[r]! > 0 then more := false else r := r + 1
    nperm := nperm + 1
  return (checksum, flips)

def hId {α : Type} : Nat → α → α
  | 0, f => f
  | n + 1, f => hId n f

@[expect oracle "^oracle\trefused\t.*_lam_0\treason=parameter of unknown type \\(lcAny\\)",
  oracle "^oracle\trefused\t[^\t]*\t[^\t]*\thId" × 0]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 7
  let (checksum, flips) := fannkuch n
  IO.println s!"{(hId 1 (n, #[n])).2.size}"
  IO.println s!"{checksum}\nPfannkuchen({n}) = {flips}"

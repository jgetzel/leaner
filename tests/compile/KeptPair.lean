import Leaner.Annot.Expect
structure Plan where
  tw : Array UInt64
  k : UInt64

def stage (p : Plan) (i : Nat) : List UInt64 → List UInt64 → List UInt64 × List UInt64
  | x :: xs, y :: ys =>
    let w := p.tw[i % p.tw.size]!
    let r := stage p (i + 1) xs ys
    ((x + w * y) :: r.1, (x - w * y + p.k) :: r.2)
  | _, _ => ([], [])

@[nospecialize] def go (p : Plan) (f : List UInt64 → List UInt64) : Nat → List UInt64 → List UInt64
  | 0, xs => xs
  | n + 1, xs =>
    let ys := f xs
    let h := stage p 0 ys (ys.reverse)
    go p f n (h.1.zipWith (· ^^^ ·) h.2)

@[noinline, nospecialize] def mapAll (f : UInt64 → UInt64) (xs : List UInt64) : List UInt64 := xs.map f

@[noinline] def scaleAll (p : Plan) (xs : List UInt64) (i : Nat) : List UInt64 :=
  let fs : Array (UInt64 → UInt64) := #[fun x => x * p.tw[x.toNat % p.tw.size]! + p.k, fun x => x + p.tw[x.toNat % p.tw.size]!]
  mapAll fs[i % 2]! xs

@[expect run, exec args "2000 3",
  allocs +hpl "2000 3" -lean "2000 3" -lean "2000 3" ≤ 0,
  herr "note: stage.*inside a loop: O\\(n\\) per iteration" under "--explain" × 0,
  herr "unbox Plan .*\\(closure entry\\)" under "--explain" × 0]
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 64
  let r := (args[1]? >>= String.toNat?).getD 4
  let p : Plan := { tw := (Array.range 16).map (·.toUInt64 * 2654435761 + 1), k := 7 + args.length.toUInt64 }
  let xs := (List.range n).map (·.toUInt64 * 40503)
  let fs : Array (List UInt64 → List UInt64) := #[(·.rotateLeft 1), List.reverse]
  let ys := go p fs[args.length % 2]! r xs
  let zs := scaleAll p (scaleAll p ys args.length) (args.length + 1)
  IO.println s!"n={n} rounds={r} checksum={zs.foldl (fun (a : UInt64) x => (a <<< 5 ||| a >>> 59) ^^^ x) 0}"
  return 0

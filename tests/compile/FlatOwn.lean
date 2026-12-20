import Leaner.Annot.Expect
def bf0 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) ((x + y) % p)

def bf1 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) ((x * y) % p)

def bf2 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) ((x ^^^ y) % p)

def bf3 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) ((x - y) % p)

def bf4 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x + y) * 3) % p)

def bf5 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x * y) + 1) % p)

def bf6 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x ^^^ y) * 5) % p)

def bf7 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x + y) >>> 1) % p)

def bf8 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x * y) ^^^ 7) % p)

def bf9 (p : UInt64) (a : Array UInt64) (i half : Nat) (w : UInt64) : Array UInt64 :=
  let x := a[i]!
  let y := a[i + half]! * w % p
  (a.set! i ((x + y) % p)).set! (i + half) (((x - y) + 11) % p)

structure Bf where
  run : UInt64 → Array UInt64

@[noinline] def pick (k : Nat) (p : UInt64) (a : Array UInt64) (i half : Nat) : Bf :=
  match k % 10 with
  | 0 => ⟨bf0 p a i half⟩
  | 1 => ⟨bf1 p a i half⟩
  | 2 => ⟨bf2 p a i half⟩
  | 3 => ⟨bf3 p a i half⟩
  | 4 => ⟨bf4 p a i half⟩
  | 5 => ⟨bf5 p a i half⟩
  | 6 => ⟨bf6 p a i half⟩
  | 7 => ⟨bf7 p a i half⟩
  | 8 => ⟨bf8 p a i half⟩
  | _ => ⟨bf9 p a i half⟩

@[noinline, nospecialize] def apply (b : Bf) (w : UInt64) : Array UInt64 := b.run w

def transform (p root : UInt64) (kind : Nat) (a : Array UInt64) : Array UInt64 := Id.run do
  let n := a.size
  let mut a := a
  let mut half := n / 2
  let mut w := root
  while half > 0 do
    for i in [0:n] do
      if (i / half) % 2 == 0 then
        a := apply (pick (kind + i) p a i half) (w ^ (i % half) % p)
    half := half / 2
    w := w * w % p
  return a

def randArr (n : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut s := seed
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := s * 6364136223846793005 + 1442695040888963407
    a := a.push ((s >>> 33) % 998244353)
  return a

@[expect exec args "10" "3",
  herr "^closure\\tapply\\tx_[0-9]+\\t\\?\\tflat\\t" under "--explain",
  prof "\"event\":\"share-copy\",\"fn\":\"bf[^\"]*\".*\"count\":[1-9]" × 0]
def main (args : List String) : IO Unit := do
  let logn := (args[0]? >>= String.toNat?).getD 10
  let reps := (args[1]? >>= String.toNat?).getD 3
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    let c := transform 998244353 3 (r + args.length) (randArr (2 ^ logn) r.toUInt64)
    acc := c.foldl (fun x y => (x * 31 + y) % 1000000007) acc
  IO.println s!"ntt logn={logn} reps={reps} checksum={acc}"

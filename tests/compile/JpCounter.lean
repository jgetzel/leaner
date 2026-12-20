import Leaner.Annot.Expect
structure E where
  u : Nat
  v : Nat
  w : Nat
deriving Inhabited

@[expect decl] def sortE (es : Array E) : Array E :=
  es.qsort fun a b => a.w < b.w || (a.w == b.w && (a.u < b.u || (a.u == b.u && a.v < b.v)))

@[expect decl] def flipSum (ps : Array (Array Nat)) : Nat × Nat := Id.run do
  let mut total := 0
  let mut firsts := 0
  let mut j := 0
  while j < ps.size do
    let mut perm := ps[j]!
    let mut f := 0
    let mut k := perm[0]!
    while k != 0 && f < 50 do
      let mut i := 0
      while 2 * i < k do
        perm := perm.swapIfInBounds i (k - i)
        i := i + 1
      k := perm[0]!
      f := f + 1
    total := total + f
    firsts := firsts + perm[0]!
    j := j + 1
  return (total, firsts)

def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (perms n).flatMap fun p => (List.range (n + 1)).map fun i => p.take i ++ [n] ++ p.drop i

def gen (n seed m : Nat) : Array E := Id.run do
  let mut s := seed
  let mut es := Array.mkEmpty n
  for _ in [0:n] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let a := (s / 8589934592) % m
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let b := (s / 8589934592) % m
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    es := es.push ⟨a, b, (s / 1099511627776) % m⟩
  return es

def check (es : Array E) : Nat :=
  es.foldl (fun acc e => (acc * 1000003 + e.u * 31 + e.v * 7 + e.w) % 2305843009213693951) 0

def sorted (es : Array E) : Bool := Id.run do
  for i in [1:es.size] do
    let a := es[i-1]!
    let b := es[i]!
    if b.w < a.w || (b.w == a.w && (b.u < a.u || (b.u == a.u && b.v < a.v))) then return false
  return true

def line (tag : String) (es : Array E) : IO Unit := do
  let s := sortE es
  IO.println s!"{tag} n={es.size} sorted={sorted s} check={check s} kept={check es}"

@[expect run,
  flags "--explain",
  herr "^hoist\\t.*qsort\\.sort\\._at_\\.sortE\\.spec_0\\._redArg\\._hpl_pa\\._hpl_fast\\tcounter\\tx_[0-9]*\\tusize\\tjoin point [0-9]*: every jump passes" × 2,
  c "_uswap_u\\(x_[0-9]*, x_[0-9]*, x_[0-9]*\\)" in "qsort\\.sort\\._at_\\.sortE\\.spec_0\\._redArg\\._hpl_pa\\._hpl_fast(\\._hpl)?$",
  herr "^hoist\\t.*flipSum\\.spec_2\\._redArg\\._hpl_t\\._hpl_fast\\tcounter\\tx_[0-9]*\\tusize\\tjoin point [0-9]*: every jump passes" × 2,
  herr "\\tjoin point [0-9]*: every jump passes" under "-Z disable=jpctr" × 0,
  variant "-Z" "disable=jpctr"]
def main : IO Unit := do
  let ps := ((perms 5).map List.toArray).toArray
  IO.println s!"flips {flipSum ps}"
  let big := [2 ^ 61, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 70]
  let odd : Array (Array Nat) := (big.map fun v => #[2, v, 0, 1]).toArray ++ (big.map fun v => #[1, 0, v]).toArray ++ #[#[0], #[3, 0, 1], #[5, 4]]
  IO.println s!"flips odd {flipSum odd} kept {odd.foldl (fun a p => a + p.foldl (· + ·) 0) 0}"
  for (n, seed, m) in [(0, 1, 10), (1, 2, 10), (2, 3, 10), (2, 4, 1), (5, 5, 3), (100, 6, 10), (1000, 7, 50), (3000, 8, 100000)] do
    line s!"shared {seed}" (gen n seed m)
    IO.println s!"excl {seed} {check (sortE (gen n seed m))}"
  let big := 2 ^ 63
  for (pos, v) in [(0, big), (50, big - 1), (99, big + 5), (50, 2 ^ 70), (0, 2 ^ 64)] do
    let es := (gen 100 pos 20).set! pos ⟨v, 3, v⟩
    line s!"big {pos} {v}" es
    IO.println s!"bigexcl {pos} {check (sortE ((gen 100 pos 20).set! pos ⟨1, v, 7⟩))}"

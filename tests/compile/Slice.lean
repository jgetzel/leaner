import Leaner.Annot.Expect
@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[extern "hpl_addr"] opaque addr (a : @& Array Nat) : IO Nat


@[noinline, expect decl] def ext (a : Array String) (i j : Nat) : Array String := a.extract i j
@[noinline, expect decl] def rev (a : Array String) : Array String := a.reverse
@[noinline, expect decl] def app (a b : Array String) : Array String := a ++ b
@[noinline, expect decl] def revShared (a : Array String) : Array String × Array String := (a.reverse, a)
@[noinline, expect decl] def appShared (a b : Array String) : Array String × Array String := (a ++ b, a)
@[noinline, expect decl] def appSelf (a : Array String) : Array String := a ++ a
@[noinline, expect decl] def appLoop (a : Array String) (n : Nat) : Array String := Id.run do
  let mut r := #[]
  for _ in [0:n] do r := r ++ a
  return r

@[noinline, expect decl] def pflip (p : Array Nat) (k : Nat) : Array Nat := (p.extract 0 k).reverse ++ p.extract k p.size
@[noinline, expect decl] def pflipS (p : Array String) (k : Nat) : Array String := (p.extract 0 k).reverse ++ p.extract k
@[noinline, expect decl] def pflipKeep (p : Array Nat) (k : Nat) : Array Nat × Nat :=
  let q := (p.extract 0 k).reverse ++ p.extract k p.size
  (q, p[0]!)
@[noinline, expect decl] def pflipBoth (p : Array Nat) (k : Nat) : Array Nat × Array Nat := (pflip p k, p)

@[expect decl] partial def flips (perm : Array Nat) (n : Nat) : Nat :=
  match perm[0]! with
  | 0 => n
  | k => flips ((perm.extract 0 (k + 1)).reverse ++ perm.extract (k + 1) perm.size) (n + 1)

@[noinline, expect decl] def rotate (perm : Array Nat) (r : Nat) : Array Nat :=
  (perm.extract 1 (r + 1)).push perm[0]! ++ perm.extract (r + 1) perm.size

@[noinline, expect decl] def insertAt (p : Array String) (k : Nat) (x : String) : Array String := (p.extract 0 k).push x ++ p.extract k p.size
@[noinline, expect decl] def swapHalves (p : Array Nat) (k : Nat) : Array Nat := p.extract k p.size ++ p.extract 0 k
@[noinline, expect decl] def dup (p : Array Nat) (k : Nat) : Array Nat := p.extract 0 k ++ p.extract 0 k
@[noinline, expect decl] def cat2 (a b : Array String) (i j : Nat) : Array String := a.extract i j ++ b.extract j ++ a.extract 0 i
@[noinline, expect decl] def revTree (p : Array Nat) (k : Nat) : Array Nat := ((p.extract 0 k).push p[k]! ++ p.extract (k + 1) p.size).reverse
@[noinline, expect decl] def revTree2 (p : Array Nat) (k : Nat) : Array Nat := (p.extract 0 k ++ p.extract k p.size).reverse ++ p.extract 0 1
@[noinline, expect decl] def rotAll (p : Array String) : Array String := if h : 0 < p.size then (p.extract 1 p.size).push p[0] else p
@[noinline, expect decl] def rotateS (p : Array String) (r : Nat) : Array String := (p.extract 1 (r + 1)).push p[0]! ++ p.extract (r + 1) p.size
@[noinline, expect decl] def rotateBoth (p : Array Nat) (r : Nat) : Array Nat × Array Nat := (rotate p r, p)
@[expect decl] partial def spins (perm : Array Nat) (n : Nat) : Array Nat :=
  if n == 0 then perm else
    let k := n % perm.size + 1
    spins ((perm.extract 1 k).push perm[0]! ++ perm.extract k perm.size) (n - 1)

def upto (f : Nat → α) (n i : Nat) (a : Array α) : Array α := if i < n then upto f n (i + 1) (a.push (f i)) else a
termination_by n - i

@[noinline] def strs (n : Nat) : Array String := upto (fun i => s!"s{i}") n 0 #[]
@[noinline] def nats (n : Nat) : Array Nat := upto (fun i => if i % 3 == 2 then i + 2 ^ 70 else i) n 0 #[]

@[noinline, expect decl] def flipInPlace (n k : Nat) : IO (Bool × Nat × Bool) := do
  let p := nats n
  let a ← addr p
  let q := (p.extract 0 k).reverse ++ p.extract k p.size
  let same := a == (← addr q)
  let p2 := nats (n + 1)
  let b0 ← liveBlocks
  let q2 := (p2.extract 0 k).reverse ++ p2.extract k p2.size
  let b1 ← liveBlocks
  let a2 ← addr p2
  return (same, b1 - b0, a2 != (← addr q2) && q2.size == q.size + 1 && p2[0]! == q2[k - 1]!)

@[noinline, expect decl] def inPlace (n r : Nat) : IO (Bool × Nat × Bool) := do
  let p := nats n
  let a ← addr p
  let q := (p.extract 1 (r + 1)).push p[0]! ++ p.extract (r + 1) p.size
  let same := a == (← addr q)
  let p2 := nats (n + 1)
  let b0 ← liveBlocks
  let q2 := (p2.extract 1 (r + 1)).push p2[0]! ++ p2.extract (r + 1) p2.size
  let b1 ← liveBlocks
  let a2 ← addr p2
  return (same, b1 - b0, a2 != (← addr q2) && q2.size == q.size + 1 && p2[0]! == q2[3]!)

def round (d : Nat) : IO Unit := do
  let idx := [0, 1, 2, 5, 6, 7, 2 ^ 64, 2 ^ 70 + d]
  for n in [0, 1, 2, 6] do
    let a := strs (n + d)
    for i in idx do
      for j in idx do IO.println s!"ext {n} {i} {j} {ext a i j}"
    IO.println s!"rev {rev a} {revShared a} {rev (strs (n + d))}"
    IO.println s!"app {app a (strs 2)} {app (strs (2 + d)) a} {appShared a a} {appSelf a} {appSelf (strs (n + d))} {(appLoop a 5).size} {a}"
    for k in idx do
      let p := nats (n + d)
      IO.println s!"flip {n} {k} {pflip (nats (n + d)) k} {pflipS (strs (n + d)) k} {pflipS a k} {pflipKeep p k} {pflipBoth p k} {p}"
      IO.println s!"cat {n} {k} {rotate (nats (n + d)) k} {rotateBoth p k} {rotateS a k} {rotateS (strs (n + d)) k} {insertAt a k "x"} {insertAt (strs (n + d)) k "y"} {swapHalves (nats (n + d)) k} {dup (nats (n + d)) k} {dup p k} {revTree (nats (n + d)) k} {revTree2 (nats (n + d)) k} {revTree2 p k} {cat2 a (strs 3) k 1} {cat2 (strs (n + d)) a 1 k}"
    IO.println s!"rotAll {rotAll a} {rotAll (strs (n + d))}"
  IO.println s!"long {swapHalves (nats (150 + d)) 70} {rotate (nats 150) 100} {dup (nats 150) 75}"
  IO.println s!"flips {flips #[3, 0, 4, 1, 2] d} {flips #[4, 2, 5, 1, 0, 3] 0} {flips #[0] 7} {rotate #[0, 1, 2, 3, 4] 3} {rotate (nats 7) 9}"
  IO.println s!"spins {spins #[3, 0, 4, 1, 2] (5 + d)} {spins (nats 6) 9} {spins #[] (3 + d)} {spins #[7] 2}"

@[expect run, flags "--runtime" "lean",
  out "^leak 0 0$",
  err "^inplace rotate true shared-blocks 1 true$",
  err "^inplace flip true shared-blocks 1 true$",
  exec args "model" stderr ".",
  exec exit 0,
  agree "model",
  noc "= l_Array_(extract|reverse|append)___redArg\\(",
  herr "^revprefix\t" under "--explain" × 18,
  herr "^revprefix\tcat2\t[^\t]*\tone allocation\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tdup\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tflipInPlace\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tflipInPlace\t[^\t]*\tone allocation\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tflips\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tinPlace\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tinPlace\t[^\t]*\tone allocation\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tinsertAt\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tpflip\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tpflipKeep\t[^\t]*\tone allocation\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\tpflipS\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\trevTree2\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\trevTree\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\trotAll\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\trotate\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\trotateS\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tspins\t[^\t]*\tin place when exclusive\tleaves=3(\t|$)" under "--explain" × 1,
  herr "^revprefix\tswapHalves\t[^\t]*\tin place when exclusive\tleaves=2(\t|$)" under "--explain" × 1,
  herr "^revprefix\t[^\t]*\t.*\tfast=hpl_arr_" under "--explain" × 4,
  herr "^revprefix\tinPlace\t.*\tfast=hpl_arr_rotl$" under "--explain" × 1,
  herr "^revprefix\trotate\t.*\tfast=hpl_arr_rotl$" under "--explain" × 1,
  herr "^revprefix\trotateS\t.*\tfast=hpl_arr_rotl$" under "--explain" × 1,
  herr "^revprefix\tspins\t.*\tfast=hpl_arr_rotl$" under "--explain" × 1,
  herr "^revprefix-perm\t" under "--explain" × 4,
  herr "^revprefix-perm\tflipInPlace\t[^\t]*\tHplRt\\.Array\\.revPrefix(\t|$)" under "--explain" × 1,
  herr "^revprefix-perm\tflips\t[^\t]*\tHplRt\\.Array\\.revPrefix(\t|$)" under "--explain" × 1,
  herr "^revprefix-perm\tpflip\t[^\t]*\tHplRt\\.Array\\.revPrefix(\t|$)" under "--explain" × 1,
  herr "^revprefix-perm\tpflipS\t[^\t]*\tHplRt\\.Array\\.revPrefix(\t|$)" under "--explain" × 1,
  c "HplRt_Array_revLoop" in "^flips\\._hpl_fast$",
  noc "hpl_arr_cat|hpl_arr_revpre|lean_alloc" in "^flips\\._hpl_fast$",
  c "hpl_arr_cat\\(x" in "^rotate\\._hpl_fast$" × 1,
  noc "hpl_arr_extract|hpl_arr_append|lean_array_push|lean_alloc" in "^rotate\\._hpl_fast$",
  c "^lean_object\\* hpl_f = hpl_arr_rotl\\(x_[0-9]*, x_[0-9]*\\);$" in "^rotate\\._hpl_fast$",
  c "^if \\(hpl_f\\) \\{$" in "^rotate\\._hpl_fast$",
  c "hpl_arr_cat\\(x",
  noc "hpl_arr_cat\\((x|NULL)" under "-Z disable=revprefix",
  hout "^tests/compile/Slice\\.lean:[0-9:]* site rotate\\._hpl_fast#[0-9]* uniq - _hpl_cat\\.[a-zA-Z0-9]* c=hpl_arr_rotl leaves=3( .*)?$" under "--report --decl rotateBoth --decl spins",
  hout "^tests/compile/Slice\\.lean:[0-9:]* site rotateBoth[._a-z]*#[0-9]* call - rotate origin-fn=rotateBoth$" under "--report --decl rotateBoth --decl spins" × 1,
  hout "site rotateBoth[._a-z]*#[0-9]* uniq " under "--report --decl rotateBoth --decl spins" × 0,
  hout "site spins\\._hpl_fast#[0-9]* uniq .* c=hpl_arr_rotl leaves=3( .*)?$" under "--report --decl rotateBoth --decl spins" × 1,
  prof "\"event\":\"unique\",\"fn\":\"spins\\._hpl_fast\",\"kind\":\"uniq\",.*\"count\":[1-9]" under "--decl rotateBoth --decl spins",
  prof "\"event\":\"share-copy\",\"fn\":\"spins\\._hpl_fast\",\"kind\":\"uniq\",.*\"count\":[1-9]" under "--decl rotateBoth --decl spins",
  prof "\"event\":\"share-copy\",\"fn\":\"rotate\\._hpl_fast\",\"kind\":\"uniq\",.*\"count\":[1-9]" under "--decl rotateBoth --decl spins",
  prof "\"event\":\"unique\",\"fn\":\"spins\\._hpl_fast\",\"kind\":\"uniq\"," under "--decl rotateBoth --decl spins" except "\"count\":[1-9]" × 0,
  prof "\"event\":\"share-copy\",\"fn\":\"spins\\._hpl_fast\",\"kind\":\"uniq\"," under "--decl rotateBoth --decl spins" except "\"count\":[1-9]" × 0]
def main (args : List String) : IO UInt32 := do
  if args == ["model"] then round 0; return 0
  round args.length
  let a ← liveBlocks
  round args.length
  let b ← liveBlocks
  round args.length
  let c ← liveBlocks
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  let (same, blocks, ok) ← inPlace 7 3
  IO.eprintln s!"inplace rotate {same} shared-blocks {blocks} {ok}"
  let (same, blocks, ok) ← flipInPlace 7 4
  IO.eprintln s!"inplace flip {same} shared-blocks {blocks} {ok}"
  return 0

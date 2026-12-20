import Leaner.Annot.Expect
inductive T where
  | leaf (v : Nat)
  | node (l r : T)

def build (lo n : Nat) : T :=
  if h : n ≤ 1 then .leaf lo else .node (build lo (n / 2)) (build (lo + n / 2) (n - n / 2))
termination_by n
decreasing_by all_goals omega

def spine : Nat → T
  | 0 => .leaf 0
  | n + 1 => .node (.leaf (n + 1)) (spine n)

@[noinline, expect decl] def size : T → Nat
  | .leaf _ => 1
  | .node l r => size l + size r

@[noinline, expect decl] def nodes : T → Nat
  | .leaf _ => 1
  | .node l r => size l + nodes l + 1 + nodes r

@[noinline, expect decl] def big : T → Nat
  | .leaf v => 18446744073709551616 + v
  | .node l r => big l + big r

@[noinline, expect decl] def cross : T → Nat
  | .leaf v => 4611686018427387904 + v
  | .node l r => cross l + cross r

@[noinline, expect decl] def pcount (xs : Array Nat) : T → Nat
  | .leaf v => xs[v]! + 1
  | .node l r => pcount xs l + 2305843009213693952 + pcount xs r

@[noinline, expect decl] def guarded (k : Nat) : T → Nat
  | .leaf v => (List.range (v % 5)).foldl (fun n j => if j + v > k then n + 1 else n) 0
  | .node l r =>
    (if k % 2 == 0 then guarded (k + 1) l else 0) + (if k % 3 != 0 then guarded (k + 2) r else 0) + (if k % 5 == 1 then 0 else guarded k r)

@[noinline, expect decl] def afold (xs : Array Nat) : T → Nat
  | .leaf v => xs.foldl (fun n x => if x % (v + 2) == 0 then n + x else n) 0
  | .node l r => afold xs l + afold xs r

@[noinline, expect decl] def acmp (xs : Array Nat) : T → Nat
  | .leaf v => xs.foldl (fun n x => if n > 50 then n else n + x + v) 0
  | .node l r => acmp xs l + acmp xs r

@[noinline, expect decl] def apanic (xs ys : Array Nat) : T → Nat
  | .leaf v => xs.foldl (fun n x => n + ys[x + v]! + 1) 0
  | .node l r => apanic xs ys l + 4611686018427387904 + apanic xs ys r

@[noinline, expect decl] def cmp : T → Nat
  | .leaf v => v % 7
  | .node l r =>
    let a := cmp l
    if a > 3 then a + cmp r else cmp r + 1

@[noinline, expect decl] def one (k : Nat) : T → Nat
  | .leaf v => v
  | .node l r =>
    let a := one k l
    let b := one (k + 1) r
    if k % 2 == 0 then a + b else b

def R : Bool → Type
  | true => Nat
  | false => String

@[noinline, expect decl] def dep : (b : Bool) → Nat → R b
  | true, 0 => id (α := Nat) 1
  | true, n + 1 => id (α := Nat) (id (α := Nat) (dep true n) + id (α := Nat) (dep true (n / 2)))
  | false, n => id (α := String) (toString n)

@[noinline, expect decl] def prod : T → Nat
  | .leaf v => v % 3 + 1
  | .node l r => prod l * prod r

@[noinline, expect decl] def w64 : T → UInt64
  | .leaf v => v.toUInt64 * 0x9E3779B97F4A7C15
  | .node l r => w64 l + w64 r

@[noinline, expect decl] def w8 : T → UInt8
  | .leaf v => v.toUInt8 + 7
  | .node l r => w8 l * w8 r

@[noinline, expect decl] def xall : T → Nat
  | .leaf v => v * 2654435761 + 18446744073709551616
  | .node l r => xall l ^^^ xall r

@[noinline, expect decl] def oall : T → Nat
  | .leaf v => v * 40503
  | .node l r => oall l ||| oall r

@[noinline, expect decl] def a8 : T → UInt8
  | .leaf v => v.toUInt8 ||| 0x11
  | .node l r => a8 l &&& a8 r

@[noinline, expect decl] def az : T → USize
  | .leaf v => v.toUSize ||| 0xFF0000000001
  | .node l r => az l &&& az r

@[noinline, expect decl] def x16 : T → UInt16
  | .leaf v => v.toUInt16 * 40503
  | .node l r => x16 l ^^^ x16 r

@[noinline, expect decl] def o32 : T → UInt32
  | .leaf v => v.toUInt32 * 2654435761
  | .node l r => o32 l ||| o32 r

@[expect run,
  herr "^acc\\txall\\txall\\._hpl_acc\\tcalls=2\\tNat\\.xor$" under "--explain",
  herr "^acc\\toall\\toall\\._hpl_acc\\tcalls=2\\tNat\\.lor$" under "--explain",
  herr "^acc\\ta8\\ta8\\._hpl_acc\\tcalls=2\\tUInt8\\.land$" under "--explain",
  herr "^acc\\taz\\taz\\._hpl_acc\\tcalls=2\\tUSize\\.land$" under "--explain",
  herr "^acc\\tx16\\tx16\\._hpl_acc\\tcalls=2\\tUInt16\\.xor$" under "--explain",
  herr "^acc\\to32\\to32\\._hpl_acc\\tcalls=2\\tUInt32\\.lor$" under "--explain",
  herr "^acc\\tprod\\tprod\\._hpl_acc\\tcalls=2\\tNat\\.mul$" under "--explain",
  herr "^acc\\tw64\\tw64\\._hpl_acc\\tcalls=2\\tUInt64\\.add$" under "--explain",
  herr "^acc\\tw8\\tw8\\._hpl_acc\\tcalls=2\\tUInt8\\.mul$" under "--explain",
  c "goto _start;" in "^w64\\._hpl_acc$",
  c "goto _start;" in "^prod\\._hpl_acc$",
  herr "^acc\\tsize\\tsize\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tnodes\\tnodes\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tbig\\tbig\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tcross\\tcross\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tpcount\\tpcount\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tguarded\\tguarded\\._hpl_acc\\tcalls=3\\tNat\\.add$" under "--explain",
  herr "^acc\\tone\\tone\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tafold\\tafold\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tacmp\\tacmp\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tapanic\\tapanic\\._hpl_acc\\tcalls=2\\tNat\\.add$" under "--explain",
  herr "^acc\\tcmp\\tkept\\ta call of itself is used other than added into the result$" under "--explain",
  herr "^acc\\tafold\\._hpl_acc\\t\\S+\\tsum-arg=4$" under "--explain" × 1,
  herr "^acc\\tapanic\\._hpl_acc\\t\\S+\\tsum-arg=5$" under "--explain" × 1,
  herr "^acc\\tguarded\\._hpl_acc\\t\\S+\\tsum-arg=4$" under "--explain" × 1,
  herr "^acc\\tacmp\\._hpl_acc\\t.*\\tsum-arg=" under "--explain" × 0,
  c "goto _start;" in "^afold\\._hpl_acc\\._hpl_fast$",
  noc "00afold_spec__0(___hpl__fast)?\\(" in "^afold\\._hpl_acc\\._hpl_fast$",
  c "l_size___hpl__acc\\(x_" in "^size\\._hpl_acc$" × 1,
  c "goto _start;" in "^size\\._hpl_acc$",
  noc "l_size\\(" in "^size\\._hpl_acc$",
  noc "___hpl__acc" under "-Z disable=acc-late",
  oracle "^oracle\\tsummary\\t.*\\tstages=[^\\t]*,acc-late,[^\\t]*\\t.*\\tfailures=0\\t"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 3000
  let t := build 0 n
  let s := spine 2000
  IO.println s!"size {size t} {size s}"
  IO.println s!"nodes {nodes t} {nodes (build 0 7)}"
  IO.println s!"big {big t} {big (build 0 1)}"
  IO.println s!"cross {cross t} {cross (build 0 1)} {cross (build 0 2)} {cross (build 0 3)}"
  IO.println s!"pcount {pcount #[5, 6, 7] (build 0 6)} {pcount (Array.range 100) t}"
  IO.println s!"guarded {guarded 0 t} {guarded 7 t} {guarded 4 (build 0 9)}"
  IO.println s!"cmp {cmp t} {cmp s}"
  IO.println s!"one {one 0 t} {one 1 t}"
  IO.println s!"afold {afold (Array.range 50) t} {afold #[4611686018427387904, 3, 4] t} {afold #[] (build 0 5)}"
  IO.println s!"acmp {acmp (Array.range 20) t} {acmp #[] t}"
  IO.println s!"dep {id (α := Nat) (dep true 12)} {id (α := String) (dep false 7)}"
  IO.println s!"prod {prod (build 0 60)} {prod s}"
  IO.println s!"words {w64 t} {w64 s} {w8 t} {w8 (build 0 9)}"
  IO.println s!"bits {xall t} {xall s} {oall t} {oall s} {a8 t} {a8 (build 0 9)} {az t} {az s} {x16 t} {o32 t} {o32 s}"
  IO.println s!"apanic {apanic #[0, 1, 2] #[5, 6, 7] (build 0 6)} {apanic #[0, 1] (Array.range 3000) t}"

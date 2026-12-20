import Leaner.Annot.Expect
def myMap {α β} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs
def myFilter {α} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs
def myFilterMap {α β} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs => match f x with
    | some y => y :: myFilterMap f xs
    | none => myFilterMap f xs
def mySum : List Nat → Nat
  | [] => 0
  | x :: xs => x + mySum xs
def myLength {α} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1
def myFoldl {α β} (f : β → α → β) (b : β) : List α → β
  | [] => b
  | x :: xs => myFoldl f (f b x) xs
def myAll (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && myAll p xs
def upto (lo hi : Nat) : List Nat := if lo < hi then lo :: upto (lo + 1) hi else []
def rep (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => x :: rep x n
def iter (f : Nat → Nat) (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => x :: iter f (f x) n
def downTo (t n : Nat) (acc : List Nat) : List Nat :=
  if h : n = 0 then acc else downTo t (n - 1) ((n - 1) * t :: acc)
termination_by n
decreasing_by omega
def downAt (t : Array Nat) (n : Nat) (acc : List Nat) : List Nat :=
  if h : n = 0 then acc else downAt t (n - 1) (t[n - 1]! :: acc)
termination_by n
decreasing_by omega
def downBy2 (n : Nat) (acc : List Nat) : List Nat :=
  if h : n = 0 then acc else downBy2 (n - 2) (n :: acc)
termination_by n
decreasing_by omega
def downShift (t n : Nat) (acc : List Nat) : List Nat :=
  if h : n = 0 then acc else downShift (t + 1) (n - 1) ((n - 1) * t :: acc)
termination_by n
decreasing_by omega
def sumAt (t : Array Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => t[x]! + sumAt t xs
def sumAfter (t : Array Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => let r := sumAfter t xs; r * 3 + t[x]!

@[noinline, expect decl,
  c "^/\\* hpl: " under "-Z enable=wf-strict",
  c "^/\\* hpl: " under "-Z enable=wf-strict -Z no-unbox"] def mapMap (xs : List Nat) (k : Nat) : Nat := mySum (myMap (· + 1) (myMap (· * 3 + k) xs))
@[noinline, expect decl] def mapFilter (xs : List Nat) (k : Nat) : Nat := mySum (myFilter (· % 2 == 0) (myMap (· * 3 + k) xs))
@[noinline, expect decl] def filterMap (xs : List Nat) (k : Nat) : Nat := mySum (myFilterMap (fun x => if (x + k) % 3 == 0 then none else some (x * 2)) xs)
@[noinline, expect decl] def filterLen (xs : List Nat) (k : Nat) : Nat := myLength (myFilter (fun x => (x + k) % 2 == 0) xs)
@[noinline, expect decl] def mapFoldl (xs : List Nat) (k : Nat) : Nat := (myMap (· * 3 + k) xs).foldl (fun g q => g * 7 + q) 1
@[noinline, expect decl] def range (k t : Nat) : Nat := myFoldl (fun s i => s + i * t) 0 (upto 0 k)
@[noinline, expect decl] def replicate (k t : Nat) : Nat := myFoldl (fun s x => s * 3 + x + 1) 0 (rep t k)
@[noinline, expect decl] def unfold (k t : Nat) : Nat := myFoldl (· + ·) 0 (iter (fun x => (x * 5 + t) % 1009) 1 k)
@[noinline, expect decl] def libSum (xs : List Nat) (k : Nat) : Nat := (xs.map (· * 3 + k)).sum
@[noinline, expect decl] def libUSum (xs : List Nat) (k : Nat) : Nat := mySum (xs.map (· * 3 + k))
@[noinline, expect decl] def libMax (xs : List Nat) (k : Nat) : Option Nat := (xs.map (· * 7 % (k + 11))).max?
@[noinline, expect decl] def bigSum (xs : List Nat) : Nat := mySum (myMap (· * 18446744073709551629) xs)
@[noinline, expect decl] def panicProd (xs : List Nat) (t : Array Nat) : Nat := mySum (myMap (fun i => t[i]!) xs)
@[noinline, expect decl] def panicStep (xs : List Nat) (t : Array Nat) : Nat := sumAt t (myMap (· + 1) xs)
@[noinline, expect decl] def panicAfter (xs : List Nat) (t : Array Nat) : Nat := sumAfter t (myMap (fun i => t[i]! + 1) xs)
@[noinline, expect decl] def down (k t : Nat) : Nat := (downTo t k []).foldl (· + ·) 0
@[noinline, expect decl] def downSum (k t : Nat) : Nat := mySum (downTo t k [])
@[noinline, expect decl] def downAll (k t : Nat) : Bool := myAll (· != 5 * t) (downTo t k [])
@[noinline, expect decl] def downPanic (k : Nat) (t : Array Nat) : Nat := (downTo 1 k []).foldl (fun s i => s * 3 + t[i]!) 0
@[noinline, expect decl] def downAtK (k : Nat) (t : Array Nat) : Nat := (downAt t k []).foldl (· + ·) 0
@[noinline, expect decl] def downBy2K (k : Nat) : Nat := (downBy2 k []).foldl (· + ·) 0
@[noinline, expect decl] def downShiftK (k t : Nat) : Nat := (downShift t k []).foldl (· + ·) 0
@[noinline, expect decl] def downOnto (k t : Nat) : Nat := (downTo t k [7, 8]).foldl (· * 3 + ·) 0
@[noinline, expect decl] def bothPanic (xs : List Nat) (t : Array Nat) : Nat := sumAt t (myMap (fun i => t[i]!) xs)
@[noinline, expect decl] def exitPanic (xs : List Nat) (t : Array Nat) : Bool := myAll (· != 5) (myMap (fun i => t[i]!) xs)
@[noinline, expect decl] def usedTwice (xs : List Nat) (k : Nat) : Nat × Nat := let ys := myMap (· + k) xs; (mySum ys, myLength ys)

@[expect run,
  herr "^fuse\\tmapMap\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tmapMap\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tmapFilter\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tmapFilter\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tfilterMap\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tfilterMap\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tfilterLen\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tfilterLen\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tmapFoldl\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tmapFoldl\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\trange\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\trange\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\treplicate\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\treplicate\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tunfold\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tunfold\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tlibSum\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tlibSum\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tlibUSum\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tlibUSum\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tlibMax\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tlibMax\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tbigSum\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tbigSum\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tpanicProd\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tpanicProd\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tpanicStep\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tpanicStep\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tpanicAfter\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tpanicAfter\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tdown\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tdown\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tdownSum\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tdownSum\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tdownAll\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tdownAll\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tdownPanic\\t.*\\tfused\\t" under "--explain",
  herr "^fuse\\tdownPanic\\t.*\\tkept\\t" under "--explain" × 0,
  herr "^fuse\\tbothPanic\\t.*\\tkept\\tthe consumer's step may have an effect \\(Array.get!Internal\\), and so may the producer" under "--explain",
  herr "^fuse\\texitPanic\\t.*\\tkept\\tthe consumer's step returns \\(early exit\\) and the producer may panic or not terminate" under "--explain",
  herr "^fuse\\tusedTwice\\t.*\\tkept\\tthe list is used otherwise than as the consumer's input" under "--explain",
  herr "^fuse\\tdownAtK\\t.*\\tkept\\trule R: the backward counter's step may have an effect, which would run in the other order" under "--explain",
  herr "^fuse\\tdownBy2K\\t.*\\tkept\\trule R: the counter is not stepped down by 1" under "--explain",
  herr "^fuse\\tdownShiftK\\t.*\\tkept\\trule R: the backward counter changes another parameter" under "--explain",
  herr "^fuse\\tdownOnto\\t.*\\tkept\\trule R: the backward counter starts from a list that is not empty" under "--explain",
  oracle "^oracle\\tsummary\\t.*\\tcases=280\\t.*\\tfailures=0\\t" under "--only mapMap --only mapFilter --only filterMap --only filterLen --only libMax --only panicProd --only panicStep --only panicAfter --only bothPanic --only down --only downSum --only downAll --only downPanic --only downAtK -T cases=20"]
def main : IO Unit := do
  let t : Array Nat := #[5, 1, 4, 1, 5, 9, 2, 6]
  for xs in [[], [3], [1, 2, 3, 4, 5, 6, 7], List.range 50, [7, 2, 9, 4, 4, 0]] do
    for k in [0, 1, 5] do
      IO.println s!"{mapMap xs k} {mapFilter xs k} {filterMap xs k} {filterLen xs k} {mapFoldl xs k} {libSum xs k} {libUSum xs k} {libMax xs k} {usedTwice xs k}"
      IO.println s!"{range xs.length k} {replicate xs.length k} {unfold xs.length k}"
    IO.println s!"{bigSum xs} {panicProd xs t} {panicStep xs t} {panicAfter xs t} {bothPanic xs t} {exitPanic xs t}"
    for k in [0, 1, xs.length] do
      IO.println s!"down {down k 3} {downSum k 2} {downAll k 1} {downAll k 0} {downPanic k t} {downAtK k t} {downBy2K k} {downShiftK k 2} {downOnto k 3}"

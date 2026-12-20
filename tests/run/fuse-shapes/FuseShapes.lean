import Std.Data.Iterators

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

def myMapTR {α β} (f : α → β) (xs : List α) : List β := go xs []
where go : List α → List β → List β
  | [], acc => acc.reverse
  | x :: xs, acc => go xs (f x :: acc)

def myFilterTR {α} (p : α → Bool) (xs : List α) : List α := go xs []
where go : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => go xs (if p x then x :: acc else acc)

def upto (lo hi : Nat) : List Nat :=
  if lo < hi then lo :: upto (lo + 1) hi else []
termination_by hi - lo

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

def myZip {α β} : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: myZip xs ys
  | _, _ => []

def myFlatMap {α β} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ myFlatMap f xs

def half? (x : Nat) : Option Nat := if x % 2 == 0 then some (x / 2) else none
def third? (x : Nat) : Option Nat := if x % 3 == 0 then some (x / 3) else none

def chkE (x : Nat) : Except String Nat := if x % 5 == 0 then .error "five" else .ok (x + 1)
def stepE (x t : Nat) : Except String Nat := do
  let a ← chkE (x + t)
  let b ← chkE (a * 2)
  pure (a + b)

def runLRange (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := (List.range k).foldl (fun s i => s + i * t) 0
def runLReplicate (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := (List.replicate k t).foldl (fun s x => s + x + 1) 0
def runLZipIdx (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (xs.zip (List.range xs.length)).foldl (fun s (x, i) => s + x * i + t) 0
def runARange (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := (Array.range k).foldl (fun s i => s + i * t) 0
def runAOfFn (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := (Array.ofFn (n := k) fun i => i.val * 2 + t).foldl (· + ·) 0
def runLFlatMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs.flatMap fun x => [x, x + t]).foldl (· + ·) 0
def runLLength (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs.filter fun x => (x + t) % 2 == 0).length
def runLReverse (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  ((xs.map (· * 3 + t)).reverse).foldl (fun s x => s * 3 % 1000003 + x) 0
def runLString (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (String.ofList (xs.map fun x => Char.ofNat (97 + (x + t) % 26))).length
def runAExtract (_ : List Nat) (arr : Array Nat) (k t : Nat) : Nat := (arr.extract 1 (k - 1)).foldl (fun s x => s + x * t) 0

def runAMapFilter (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := ((arr.map (· * 3 + t)).filter (· % 2 == 0)).foldl (· + ·) 0
def runLMapFilter (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := ((xs.map (· * 3 + t)).filter (· % 2 == 0)).foldl (· + ·) 0
def runLMapMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := ((xs.map (· * 3 + t)).map (· + 1)).foldl (· + ·) 0
def runAFoldPush (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := (arr.foldl (fun acc x => acc.push (x * 3 + t)) #[]).foldl (· + ·) 0
def runAZipWith (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := (Array.zipWith (· + ·) arr (arr.map (· * t))).foldl (· + ·) 0
def runAAny (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := if (arr.map (· * 3 + t)).any (· == 1000000) then 1 else 0

def runLFilterMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (xs.filterMap fun x => if (x + t) % 3 == 0 then none else some (x * 2)).foldl (· + ·) 0
def runLZip2 (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  ((xs.map (· + t)).zip (xs.map (· * 2))).foldl (fun s (a, b) => s + a * b) 0
def runLTakeWhile (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := ((xs.map (· * 3 + t)).takeWhile (· < 1000000)).foldl (· + ·) 0
def runLZipIdx2 (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := xs.zipIdx.foldl (fun s (x, i) => s + x * i + t) 0
def runLForIn (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs.map (· * 3 + t) do s := s + x
  return s
def runLForBreak (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs.map (· * 3 + t) do
    if x > 1000000 then break
    s := s + x
  return s
def runLMapM (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  let (ys, s) := Id.run ((xs.mapM (m := StateM Nat) fun x => do let s ← get; set (s + x); pure (x + t)).run 0)
  ys.foldl (· + ·) s
def runLForM (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (Id.run (((xs.map (· * 3 + t)).forM (m := StateM Nat) fun x => modify (· + x)).run 0)).2
def runMixedAL (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := ((arr.toList.map (· * 3 + t)).toArray).foldl (· + ·) 0
def runMixedLA (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := ((xs.toArray.map (· * 3 + t)).toList).foldl (· + ·) 0
def runLSum (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs.map (· * 3 + t)).sum
def runLFoldr (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs.map (· * 3 + t)).foldr (fun x s => s * 3 % 1000003 + x) 0
def runLAny (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := if (xs.map (· * 3 + t)).any (· == 1000000) then 1 else 0
def runLAppend (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs ++ xs.map (· + t)).foldl (· + ·) 0
def runLPartition (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  let (a, b) := xs.partition fun x => (x + t) % 2 == 0
  a.foldl (· + ·) 0 + 2 * b.foldl (· + ·) 0

def runUMapMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := mySum (myMap (· + 1) (myMap (· * 3 + t) xs))
def runUMapFilter (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := mySum (myFilter (· % 2 == 0) (myMap (· * 3 + t) xs))
def runUMapTR (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := myFoldl (· + ·) 0 (myFilterTR (· % 2 == 0) (myMapTR (· * 3 + t) xs))
def runURange (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := myFoldl (fun s i => s + i * t) 0 (upto 0 k)
def runUReplicate (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := myFoldl (fun s x => s + x + 1) 0 (rep t k)
def runUDown (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := (downTo t k []).foldl (· + ·) 0
def runUUnfold (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := myFoldl (· + ·) 0 (iter (fun x => (x * 5 + t) % 1009) 1 k)
def runUFilterMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  mySum (myFilterMap (fun x => if (x + t) % 3 == 0 then none else some (x * 2)) xs)
def runUZip2 (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  myFoldl (fun s (a, b) => s + a * b) 0 (myZip (myMap (· + t) xs) (myMap (· * 2) xs))
def runUFlatMap (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := mySum (myFlatMap (fun x => upto (x + t) (x + t + 3)) xs)
def runULength (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := myLength (myFilter (fun x => (x + t) % 2 == 0) xs)
def runUPush (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := Id.run do
  let mut o := #[]
  for x in arr do o := o.push (x * 3 + t)
  let mut s := 0
  for y in o do s := s + y
  return s
def runUCount (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := Id.run do
  let mut o := #[]
  for i in [0:k] do o := o.push (i * t)
  let mut s := 0
  for y in o do s := s + y
  return s

def runOptChain (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  xs.foldl (fun s x => match ((half? (x + t)).bind third?).map (· + 1) with | some v => s + v | none => s) 0
def runExceptChain (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  xs.foldl (fun s x => match stepE x t with | .ok v => s + v | .error _ => s + 1) 0

structure Stat3 where
  sum : Nat
  cnt : Nat
  mx : Nat

inductive Shape where
  | sq (s : Nat)
  | rect (w h : Nat)

def classify (x : Nat) : Shape := if x % 3 == 0 then .sq x else .rect x (x % 5 + 1)
def area : Shape → Nat
  | .sq s => s * s
  | .rect w h => w * h

def qr (x d : Nat) : Nat × Nat := (x / d, x % d)

def dsum (x : Nat) : Nat × Nat :=
  if x < 10 then (x, 1) else
    let (s, c) := dsum (x / 10)
    (s + x % 10, c + 1)

def sumCount : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    let (s, c) := sumCount xs
    (s + x, c + 1)

def halve? (x : Nat) : Nat → Option Nat
  | 0 => some x
  | n + 1 => if x % 7 == 6 then none else halve? (x / 2 + 1) n

def compose (f g : Nat → Nat) : Nat → Nat := fun x => f (g x)

def stepM (x : Nat) : ExceptT String (StateM Nat) Unit := do
  let s ← get
  if x == 1000000 then throw "big"
  set (s + x)

def walkM : List Nat → StateM Nat Unit
  | [] => pure ()
  | x :: xs => do modify (· + x); walkM xs

def runVPairRes (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := xs.foldl (fun s x => let (q, r) := qr (x + t) 7; s + q * r) 0
def runVPairRec (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := xs.foldl (fun s x => let (d, c) := dsum (x * 37 + t); s + d * c) 0
def runVSplit (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := let (s, c) := sumCount xs; s * 2 + c + t
def runVOptRec (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  xs.foldl (fun s x => match halve? (x + t) 3 with | some v => s + v | none => s + 1) 0
def runVState2 (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := let (a, b) := xs.foldl (fun (a, b) x => (a + x, b + a % 7)) (0, t); a + b
def runVForMut (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := t
  let mut c := 1
  for x in xs do
    c := (c * 3 + x) % 1009
    b := b + a % 7
    a := a + x
  return a + b + c
def runVStruct (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  let r := xs.foldl (fun (a : Stat3) x => { sum := a.sum + x, cnt := a.cnt + 1, mx := if x + t > a.mx then x + t else a.mx }) ⟨0, 0, 0⟩
  r.sum + r.cnt + r.mx
def runVStack (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  match Id.run (((xs.forM stepM).run).run t) with
  | (.ok _, s) => s
  | (.error _, s) => s + 1
def runVStateRec (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (Id.run ((walkM xs).run t)).2
def runVBoxAcc (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (myFoldl (fun (s : UInt64) (x : Nat) => s + x.toUInt64 * 3) t.toUInt64 xs).toNat
def runVBoxFloat (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (myFoldl (fun (s : Float) (x : Nat) => s + x.toFloat) t.toFloat xs).toUInt64.toNat
def runVBoxElem (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  ((xs.map fun (x : Nat) => x.toUInt64 * 3 + t.toUInt64).foldl (· + ·) 0).toNat
def runVClosure (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := xs.foldl (fun s x => s + compose (· + t) (· * x) 3) 0
def runVPairList (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (xs.map fun x => (x, x + t)).foldl (fun s (a, b) => s + a * b) 0
def runVSum (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := xs.foldl (fun s x => s + area (classify (x + t))) 0
def runVOptState (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  (xs.foldl (fun best x => match best with
    | none => some (x + t)
    | some b => if x + t > b then some (x + t) else some b) none).getD 0

def number (acc : Nat) : List Nat → Nat × List Nat
  | [] => (acc, [])
  | s@(x :: rest) => if x % 4 != 0 then number ((acc * 3 + x) % 1009) rest else (acc, s)

partial def parseAll (t : Nat) (s : List Nat) (sum : Nat) : Nat :=
  let (n, rest) := number t s
  match rest with
  | [] => sum + n
  | _ :: r => parseAll t r (sum + n)

def sumE (t : Nat) : List Nat → Except String Nat
  | [] => .ok t
  | x :: xs => do
    let r ← sumE t xs
    if x == 1000000 then throw "big" else pure (r + x)

def fstep : Nat → Float → Float → Float × Float
  | 0, a, b => (a, b)
  | n + 1, a, b => fstep n (a + b * 0.5) (b - a * 0.25)

def runLMax (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := ((xs.map (· * 3 + t)).max?).getD 0
def runASum (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := (arr.map (· * 3 + t)).sum
def runLContains (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := if (xs.map (· * 3 + t)).contains 1000000 then 1 else 0
def runLZipWith (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (List.zipWith (· * ·) xs (xs.map (· + t))).foldl (· + ·) 0
def runLTake (xs : List Nat) (_ : Array Nat) (k t : Nat) : Nat := ((xs.map (· * 3 + t)).take (k / 2)).foldl (· + ·) 0
def runAEnum (_ : List Nat) (arr : Array Nat) (_ t : Nat) : Nat := arr.zipIdx.foldl (fun s (x, i) => s + x * i + t) 0
def runASlice (_ : List Nat) (arr : Array Nat) (k t : Nat) : Nat := Id.run do
  let mut s := 0
  for x in arr[1:k-1] do s := s + x * t
  return s
def runLIter (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  ((xs.iter.map (· * 3 + t)).filter (· % 2 == 0)).fold (init := 0) (· + ·)
def runUMapLFold (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := (myMap (· * 3 + t) xs).foldl (· + ·) 0
def runLMapUSum (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := mySum (xs.map (· * 3 + t))
def runLMapUniq (_ : List Nat) (_ : Array Nat) (k t : Nat) : Nat := mySum ((upto t (t + k)).map (· * 3 + t))
def runVState2U (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := let (a, b) := myFoldl (fun (a, b) x => (a + x, b + a % 7)) (0, t) xs; a + b
def runVParse (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := parseAll t xs 0
def runVExceptRec (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := match sumE t xs with | .ok v => v | .error _ => 0
def runVFloatPair (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  xs.foldl (fun s x => let (a, b) := fstep 3 x.toFloat t.toFloat; s + (a + b).toUInt64.toNat % 1000) 0
def runVBoxOpt (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat :=
  ((xs.foldl (fun (best : Option UInt64) (x : Nat) => match best with
    | none => some (x.toUInt64 + t.toUInt64)
    | some b => if x.toUInt64 + t.toUInt64 > b then some (x.toUInt64 + t.toUInt64) else some b) none).getD 0).toNat

structure LPt where
  a : Nat
  b : Nat
def mixPts (ps : Array LPt) (x : Nat) : StateM UInt64 (Array LPt) := do
  let mut ps := ps
  for _ in [0:2] do
    let r ← modifyGet fun (s : UInt64) => let s := s * 6364136223846793005 + 1442695040888963407; (s >>> 33, s)
    ps := ps.swapIfInBounds (r.toNat % ps.size) (x % ps.size)
  return ps
def mixAll (ps : Array LPt) (s : UInt64) : List Nat → Nat
  | [] => ((ps.extract 1 ps.size).map (fun p => p.a * 3 + p.b)).foldl (· + ·) (s % 1000).toNat
  | x :: xs => let (ps, s) := (mixPts ps x).run s; mixAll ps s xs
def runVStateLean (xs : List Nat) (_ : Array Nat) (_ t : Nat) : Nat := mixAll #[⟨1, 2⟩, ⟨3, 4⟩, ⟨5, 6⟩, ⟨7, t⟩] t.toUInt64 xs

def pick : String → Option (List Nat → Array Nat → Nat → Nat → Nat)
  | "lrange" => some runLRange | "lreplicate" => some runLReplicate | "lzipidx" => some runLZipIdx | "arange" => some runARange
  | "aoffn" => some runAOfFn | "lflatmap" => some runLFlatMap | "llength" => some runLLength | "lreverse" => some runLReverse
  | "lstring" => some runLString | "aextract" => some runAExtract
  | "amapfilter" => some runAMapFilter | "lmapfilter" => some runLMapFilter | "lmapmap" => some runLMapMap
  | "afoldpush" => some runAFoldPush | "azipwith" => some runAZipWith | "aany" => some runAAny
  | "lfiltermap" => some runLFilterMap | "lzip2" => some runLZip2 | "ltakewhile" => some runLTakeWhile | "lenum" => some runLZipIdx2
  | "lforin" => some runLForIn | "lforbreak" => some runLForBreak | "lmapm" => some runLMapM | "lform" => some runLForM
  | "mixedal" => some runMixedAL | "mixedla" => some runMixedLA | "lsum" => some runLSum | "lfoldr" => some runLFoldr
  | "lany" => some runLAny | "lappend" => some runLAppend | "lpartition" => some runLPartition
  | "umapmap" => some runUMapMap | "umapfilter" => some runUMapFilter | "umaptr" => some runUMapTR | "urange" => some runURange
  | "ureplicate" => some runUReplicate | "uunfold" => some runUUnfold | "ufiltermap" => some runUFilterMap | "uzip2" => some runUZip2
  | "uflatmap" => some runUFlatMap | "ulength" => some runULength | "upush" => some runUPush | "ucount" => some runUCount | "udown" => some runUDown
  | "optchain" => some runOptChain | "exceptchain" => some runExceptChain
  | "vpairres" => some runVPairRes | "vpairrec" => some runVPairRec | "vsplit" => some runVSplit | "voptrec" => some runVOptRec
  | "vstate2" => some runVState2 | "vformut" => some runVForMut | "vstruct" => some runVStruct | "vstack" => some runVStack
  | "vstaterec" => some runVStateRec | "vboxacc" => some runVBoxAcc | "vboxfloat" => some runVBoxFloat | "vboxelem" => some runVBoxElem
  | "vclosure" => some runVClosure | "vpairlist" => some runVPairList | "vsum" => some runVSum | "voptstate" => some runVOptState
  | "lmax" => some runLMax | "asum" => some runASum | "lcontains" => some runLContains | "lzipwith" => some runLZipWith
  | "ltake" => some runLTake | "aenum" => some runAEnum | "aslice" => some runASlice | "liter" => some runLIter
  | "umaplfold" => some runUMapLFold | "lmapusum" => some runLMapUSum | "vstate2u" => some runVState2U | "vparse" => some runVParse
  | "lmapuniq" => some runLMapUniq
  | "vexceptrec" => some runVExceptRec | "vfloatpair" => some runVFloatPair | "vboxopt" => some runVBoxOpt
  | "vstatelean" => some runVStateLean
  | _ => none

def main (args : List String) : IO Unit := do
  let [mode, k, r] := args | throw (IO.userError "usage: FuseShapes MODE K R")
  let (k, r) := (k.toNat!, r.toNat!)
  let xs := (List.range k).map fun i => (i * 7 + 3) % 101
  let arr := xs.toArray
  let some f := pick mode | throw (IO.userError s!"unknown mode {mode}")
  let mut acc := 0
  for t in [0:r] do acc := (acc + f xs arr k t) % 1000000007
  IO.println acc

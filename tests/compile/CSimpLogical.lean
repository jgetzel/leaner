import Leaner.Annot.Expect
@[expect decl] def sumTake (xs : List Nat) (k t : Nat) : Nat := ((xs.map (· * 3 + t)).take k).foldl (· + ·) 0
@[expect decl] def sumTakeWhile (xs : List Nat) (t b : Nat) : Nat := ((xs.map (· * 3 + t)).takeWhile (· < b)).foldl (· + ·) 0
@[expect decl] def sumZipIdx (xs : List Nat) (t : Nat) : Nat := xs.zipIdx.foldl (fun s (x, i) => s + x * i + t) 0
@[expect decl] def sumDropLast (xs : List Nat) (t : Nat) : Nat := (xs.map (· + t)).dropLast.foldl (· + ·) 0
@[expect decl] def sumErase (xs : List Nat) (a : Nat) : Nat := ((xs.map (· + 1)).erase a).foldl (· + ·) 0
@[expect decl] def sumEraseIdx (xs : List Nat) (i : Nat) : Nat := ((xs.map (· + 1)).eraseIdx i).foldl (· + ·) 0
@[expect decl] def sumEraseP (xs : List Nat) (a : Nat) : Nat := ((xs.map (· + 1)).eraseP (· == a)).foldl (· + ·) 0
@[expect decl] def sumInsertIdx (xs : List Nat) (i : Nat) : Nat := ((xs.map (· + 1)).insertIdx i 7).foldl (· + ·) 0
@[expect decl] def sumIntersperse (xs : List Nat) : Nat := ((xs.map (· + 1)).intersperse 2).foldl (· + ·) 0
@[expect decl] def sumReplace (xs : List Nat) (a : Nat) : Nat := ((xs.map (· + 1)).replace a 0).foldl (· + ·) 0
@[expect decl] def sumSet (xs : List Nat) (i : Nat) : Nat := ((xs.map (· + 1)).set i 0).foldl (· + ·) 0
@[expect decl] def sumAppend (xs ys : List Nat) : Nat := (List.append (xs.map (· + 1)) ys).foldl (· + ·) 0

@[expect decl] def firstK (xs : List Nat) (k : Nat) : List Nat := xs.take k

@[expect decl] def panicPred (arr : Array Nat) (xs : List Nat) : Nat := (xs.takeWhile (fun i => arr[i]! < 100)).foldl (· + ·) 0

@[expect decl] def panicProd (arr : Array Nat) (xs : List Nat) : Nat := ((xs.map (fun i => arr[i]!)).takeWhile (· < 3)).foldl (· + ·) 0

@[expect run,
  herr "^csimp\\tsumTake\\tlogical\\t" under "--explain",
  herr "^csimp\\tsumTakeWhile\\tlogical\\t" under "--explain",
  herr "^csimp\\tsumZipIdx\\tlogical\\t" under "--explain",
  herr "^csimp\\tsumDropLast\\tlogical\\t" under "--explain",
  herr "^csimp\\tsumAppend\\tlogical\\t" under "--explain",
  herr "^csimp\\tpanicPred\\tlogical\\t" under "--explain",
  herr "^csimp\\tpanicProd\\tlogical\\t" under "--explain",
  herr "^csimp\\tfirstK\\tkept\\t\\`firstK\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumErase\\tkept\\t\\`sumErase\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumEraseIdx\\tkept\\t\\`sumEraseIdx\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumEraseP\\tkept\\t\\`sumEraseP\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumInsertIdx\\tkept\\t\\`sumInsertIdx\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumIntersperse\\tkept\\t\\`sumIntersperse\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumReplace\\tkept\\t\\`sumReplace\\` still calls .* after Fuse$" under "--explain",
  herr "^csimp\\tsumSet\\tkept\\t\\`sumSet\\` still calls .* after Fuse$" under "--explain",
  c "List_takeTR_go" in "^(.*firstK(\\._hpl)?)$",
  noc "List_take___redArg" in "^(.*firstK(\\._hpl)?)$",
  herr "^csimp\\t" under "--explain -Z disable=csimplogical" × 0,
  noc "_hpl_csimp" under "--explain -Z disable=csimplogical"]
def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 1000000
  let xs := List.range n
  IO.println s!"take {sumTake xs (n - 5) 1} {sumTake xs 3 1} {sumTake xs (n + 9) 0}"
  IO.println s!"takeWhile {sumTakeWhile xs 1 (3 * n)} {sumTakeWhile xs 1 20} {sumTakeWhile xs 0 0}"
  IO.println s!"zipIdx {sumZipIdx xs 1}"
  IO.println s!"dropLast {sumDropLast xs 1}"
  IO.println s!"erase {sumErase xs (n / 2)} {sumErase xs (n + 7)}"
  IO.println s!"eraseIdx {sumEraseIdx xs (n / 3)}"
  IO.println s!"eraseP {sumEraseP xs (n / 2)}"
  IO.println s!"insertIdx {sumInsertIdx xs (n / 2)}"
  IO.println s!"intersperse {sumIntersperse xs}"
  IO.println s!"replace {sumReplace xs (n / 2)}"
  IO.println s!"set {sumSet xs (n / 2)}"
  IO.println s!"append {sumAppend xs xs}"
  IO.println s!"firstK {firstK xs 5} {(firstK xs n).length} {(firstK xs (n / 2)).length}"
  let arr := #[1, 2, 3]
  IO.println s!"panicPred {panicPred arr [0, 1, 5, 2, 7, 1]}"
  IO.println s!"panicProd {panicProd arr [0, 1, 2, 9, 0]}"

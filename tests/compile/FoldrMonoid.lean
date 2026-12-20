import Leaner.Annot.Expect

@[noinline] def sumR (xs : List Nat) (k : Nat) : Nat := xs.foldr (fun x s => s + (x * k + 1)) 0
@[noinline] def mulR (xs : List Nat) (k : Nat) : Nat := xs.foldr (fun x s => s * (x % k + 2)) 3
@[noinline] def xorR (xs : List Nat) (k : Nat) : Nat := xs.foldr (fun x s => s ^^^ (x * k + 18446744073709551616)) 5
@[noinline] def orR (xs : List Nat) : Nat := xs.foldr (fun x s => (x * 40503) ||| s) 0
@[noinline] def and8 (xs : List Nat) : UInt8 := xs.foldr (fun x s => s &&& (x.toUInt8 ||| 0x81)) 0xF7
@[noinline] def andZ (xs : List Nat) : USize := xs.foldr (fun x s => s &&& (x.toUSize ||| 0xFF0000000100)) 0xFFFFFFFFFFFF
@[noinline] def xor64 (xs : List Nat) : UInt64 := xs.foldr (fun x s => s ^^^ (x.toUInt64 * 0x9E3779B97F4A7C15)) 1
@[noinline] def or16 (xs : List Nat) : UInt16 := xs.foldr (fun x s => s ||| (x.toUInt16 * 257)) 0

@[expect run,
  herr "^fuse\\t.*\\tforward\\t.* step Nat\\.add with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step Nat\\.mul with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step Nat\\.xor with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step Nat\\.lor with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step UInt8\\.land with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step USize\\.land with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step UInt64\\.xor with a unit" under "--explain",
  herr "^fuse\\t.*\\tforward\\t.* step UInt16\\.lor with a unit" under "--explain"]
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 3000
  let xs := List.range n
  let ys := List.range 40
  IO.println s!"sum {sumR xs 3} {sumR [] 3} {sumR ys 4611686018427387904}"
  IO.println s!"mul {mulR ys 7} {mulR [] 7} {mulR [5] 3}"
  IO.println s!"xor {xorR xs 3} {xorR [] 1} {xorR ys 4611686018427387904}"
  IO.println s!"or {orR xs} {orR []}"
  IO.println s!"and {and8 xs} {and8 []} {and8 [2, 4]} {andZ xs} {andZ []} {andZ [1]}"
  IO.println s!"words {xor64 xs} {xor64 []} {or16 ys} {or16 []}"

module

import tests.compile.LinConvLib
import Leaner.Annot.Expect

def mulWords (xs ys : Array UInt64) : Array UInt64 :=
  if xs.isEmpty || ys.isEmpty then
    #[]
  else
    (List.range xs.size).foldl
      (fun acc i =>
        let x := xs[i]!
        (List.range ys.size).foldl
          (fun acc j => xorAt acc (i + j) x ys[j]!)
          acc)
      (Array.replicate (xs.size + ys.size) (0 : UInt64))

def rowSums (pq : Array UInt64) (acc : UInt64) : UInt64 := Id.run do
  let mut rs := acc
  for i in [0:pq.size / 8] do
    rs := (rowOf pq 8 i 0).foldl (fun a x => (a <<< 3 ||| a >>> 61) ^^^ x) rs
  return rs

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def randWords (n : Nat) (seed : UInt64) : Array UInt64 := Id.run do
  let mut s := seed
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := lcg s
    a := a.push (s ^^^ (s >>> 29))
  return a

@[expect run, exec args "512 2",
  allocs +hpl "512 2" -lean "512 2" ≤ 0,
  herr "^clone\t[^\t]+\txorAt\tcloned" under "--explain",
  herr "^clone\t[^\t]+\trowOf(\\._redArg)?\tcloned" under "--explain",
  herr "^clone\t[^\t]+\trowOf(\\._redArg)?\\._lam_0\tcloned" under "--explain",
  herr "^callpat\t[^\t]+\t[^\t]+\tArray\\.ofFn\\.go\\._redArg\\._hpl_lib\tspecialised\tcopy=[^\t]+_hpl_cp_[0-9]+\tpattern=[^\t]*pap\\(rowOf(\\._redArg)?\\._lam_0\\._hpl_lib\\.k[0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]/" under "--explain",
  herr "^callpat\t[^\t]*rowSums[^\t]*\t[^\t]+\tArray\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\tspecialised\tcopy=Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_cp_[0-9]+\tpattern=constant:" under "--explain",
  c "return hpl_l_Array_ofFn_go___redArg___hpl__lib[_a-zA-Z0-9]*___hpl__fast[_a-zA-Z0-9]*\\(" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_cp_[0-9]+(\\._hpl_f[0-9a-f]+)?$",
  c "lean_uint64_xor" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_cp_[0-9]+\\._hpl_fast(\\._hpl_f[0-9a-f]+)?$",
  c "lean_uint64_xor" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_cp_[0-9]+\\._hpl_slow$",
  noc "lean_apply" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+\\._hpl_fuse_[0-9]+\\._hpl_cp_[0-9]+(\\._hpl_(fast|slow))?(\\._hpl_f[0-9a-f]+)?$",
  c "." in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+(\\._hpl_fuse_[0-9]+)?$" under "-Z disable=version,nest",
  noc "lean_apply" in "^Array\\.ofFn\\.go\\._redArg\\._hpl_lib\\._hpl_cp_[0-9]+(\\._hpl_fuse_[0-9]+)?$" under "-Z disable=version,nest",
  herr "keeps" under "--explain" × 0]
public def main (args : List String) : IO UInt32 := do
  let w := (args[0]? >>= String.toNat?).getD 32
  let reps := (args[1]? >>= String.toNat?).getD 4
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    let pq := mulWords (randWords w (r.toUInt64 * 2 + 1)) (randWords w (r.toUInt64 * 2 + 2))
    acc := pq.toList.foldl (fun a x => (a <<< 1 ||| a >>> 63) ^^^ x) acc
    acc := rowSums pq acc
  IO.println s!"words={w} reps={reps} checksum={acc}"
  return 0

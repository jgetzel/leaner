module

import Leaner.Annot.Expect

public section

class Bounds (p : Nat) : Prop where
  pos : 0 < p

instance : Bounds 7 := ⟨by decide⟩

structure Z (p : Nat) where
  v : UInt64

structure Box (p : Nat) where
  xs : List (Z p)

@[noinline] def build (p n : Nat) : Box p := { xs := (List.range n).map fun i => ⟨i.toUInt64 * 3 + 1⟩ }
@[noinline] def sumL {p : Nat} (xs : List (Z p)) : UInt64 := xs.foldl (fun a z => a * 31 + z.v) 0
def addC {p : Nat} : List (Z p) → List (Z p) → List (Z p)
  | [], r => r
  | l, [] => l
  | a :: l, b :: r => ⟨a.v + b.v⟩ :: addC l r
@[expose] def lin {p : Nat} [Bounds p] (left right : List (Z p)) : List (Z p) := match left with
  | [] => []
  | h :: t => addC (right.map fun c => ⟨h.v * c.v + p.toUInt64⟩) (⟨0⟩ :: lin t right)
@[noinline] def linB {p : Nat} [Bounds p] (b d : Box p) : List (Z p) := lin b.xs d.xs
@[noinline] def mulB {p : Nat} (b d : Box p) : List (Z p) := List.zipWith (fun x y => ⟨x.v * y.v + p.toUInt64⟩) b.xs d.xs
@[noinline] def zipF {p : Nat} (f : Z p → Z p → Z p) (b d : Box p) : List (Z p) := List.zipWith f b.xs d.xs
structure Op (p : Nat) where
  op : Z p → Z p → Z p
  name : String
@[noinline] def zipO {p : Nat} (o : Op p) (b d : Box p) : List (Z p) := List.zipWith o.op b.xs d.xs

@[expect run, flags "--runtime" "lean",
  record "clone" "lin._redArg" "List.mapTR.loop._redArg" "cloned" "*",
  record "clone" "List.mapTR.loop._redArg._hpl_lib.k*" "List.mapTR.loop._redArg" "cloned" "*",
  record "clone" "mulB" "_private.Init.Data.List.Impl.0.List.zipWithTR.go" "cloned" "*",
  record "clone" "zipF._redArg" "_private.Init.Data.List.Impl.0.List.zipWithTR.go" "cloned" "*",
  record "clone" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg._hpl_lib.k*" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg" "cloned" "*",
  record "clone" "zipO._redArg" "*zipWithTR.go" "kept" "passes Lean*s layout; *takes a closure *",
  record "kept-lib" "List.mapTR.loop._redArg" × 0,
  record "kept-lib" "*zipWithTR.go._redArg" × 0,
  record "clone" "List.mapTR.loop._redArg._hpl_lib.k*" "List.reverse._redArg" "cloned" "calls List.reverse._redArg._hpl_lib" × 1,
  record "clone" "List.reverse._redArg._hpl_lib" "List.reverseAux._redArg" "cloned" "calls List.reverseAux._redArg._hpl_lib" × 1,
  record "libcall" "_private.Init.Data.List.Impl.0.List.zipWithTR.go._redArg._hpl_lib.k*" "Array.toList" "sent" "2" "Array.toListImpl._hpl_lib.k*" × 3,
  record "fuse" "lin._redArg" "*" "List.mapTR.loop._redArg._hpl_lib.k*._hpl_cp_*" "_hpl_lb" "fused" "List.mapTR.loop._redArg._hpl_lib.k*._hpl_cp_*._hpl_lb_*" × 1,
  record "fuse" "mulB" "*" "*zipWithTR.go._redArg._hpl_lib.k*._hpl_cp_*" "_hpl_lb" "fused" "*zipWithTR.go._redArg._hpl_lib.k*._hpl_cp_*._hpl_lb_*" × 1,
  record "fuse" "zipF._redArg._hpl_cp_*" "*" "*zipWithTR.go._redArg._hpl_lib.k*._hpl_cp_*" "_hpl_lb" "fused" "*zipWithTR.go._redArg._hpl_lib.k*._hpl_cp_*._hpl_lb_*" × 1,
  c "lean_uint64_mul\\(" in "^List\\.mapTR\\.loop\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_[0-9]+\\._hpl_lb_",
  c "lean_uint64_sub\\(" in "zipWithTR\\.go\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_[0-9]+\\._hpl_lb_",
  noc "lean_apply_|l_List_reverse|l_Array_toList" in "(mapTR\\.loop|zipWithTR\\.go)\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_[0-9]+\\._hpl_lb_",
  herr "(box (List UInt64|Array \\(UInt64\\)) for an argument of `|O\\(n\\) for=)(List\\.reverse\\._redArg|Array\\.toList)" under "--explain" × 0]
def main (args : List String) : IO UInt32 := do
  let k := args.length.toUInt64
  for n in [0, 1, 2, 9] do
    let b := build 7 (20 + args.length)
    let l := linB b (build 7 n)
    let z := mulB b (build 7 n)
    let f := zipF (fun x y => ⟨x.v - y.v * (k + 3)⟩) (build 7 n) b
    let o := zipO ⟨fun x y => ⟨x.v * 5 + y.v + k⟩, "o"⟩ b (build 7 n)
    IO.println s!"{n}: lin {sumL l} {l.length} {l.head?.map (·.v)} mul {sumL z} {z.length} zipF {sumL f} {f.length} zipO {sumL o} {o.length}"
  let e := linB (build 7 0) (build 7 5)
  IO.println s!"empty: {e.length} {(mulB (build 7 0) (build 7 3)).length}"
  return 0

import Leaner.Annot.Expect
inductive T where
  | leaf (n : Nat)
  | node (kvs : List (Nat × T))

partial def sortKeys : T → T
  | .node kvs =>
    let sorted := (kvs.map fun (k, v) => (k, sortKeys v)).toArray.qsort (fun a b => a.1 < b.1)
    .node sorted.toList
  | j => j

partial def count : T → Nat
  | .node kvs => 1 + kvs.foldl (fun n (_, x) => n + count x) 0
  | _ => 1

@[extern "hpl_convloop_ext"] opaque extRev : Array UInt64 → Array UInt64

partial def bump (a : Array UInt64) (k : Nat) : UInt64 :=
  if k == 0 then (extRev (a.push 1)).foldl (· + ·) 0 else bump (a.push k.toUInt64) (k - 1)

def bumps : Nat → Array UInt64 → UInt64 → UInt64
  | 0, _, s => s
  | n + 1, a, s => bumps n (a.push s) (s + bump a 2)

def build : Nat → T
  | 0 => .leaf 0
  | n+1 => .node [(n, build n), (n + 3, .leaf n), (n + 1, .leaf 1)]

@[expect hout " conv-loop (sortKeys|count)" under "--report --only conv-loop" × 0,
  hout "^tests/compile/ConvLoop\\.lean:[0-9:]+ conv-loop bump\\._hpl_fast site=bump\\._hpl_fast#[0-9]+ dir=box type=Array_\\(UInt64\\) reason=lean-abi-call cost=whole via=bumps\\._hpl_slow$" under "--report --only conv-loop",
  hout "^tests/compile/ConvLoop\\.lean:[0-9:]+ conv-loop bump\\._hpl_fast site=bump\\._hpl_fast#[0-9]+ dir=unbox type=Array_\\(UInt64\\) reason=lean-abi-call cost=whole via=bumps\\._hpl_slow$" under "--report --only conv-loop",
  hout "." under "--report --only conv-loop" except "conv-loop" × 0]
def main (args : List String) : IO Unit :=
  IO.println (count (sortKeys (build (5 + args.length))))

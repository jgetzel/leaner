module

import tests.compile.ConstConvLib
import Leaner.Annot.Expect

def divAux (q : P) (fuel : Nat) (quot rem : P) : P × P :=
  match fuel with
  | 0 => (quot, rem)
  | fuel + 1 =>
    if q.deg == 0 then (P.zero, rem)
    else if rem.deg < q.deg then (quot, rem)
    else divAux q fuel (quot.add q) (rem.add q)

def outer (q : P) : Nat → P → P → P
  | 0, _, r => r
  | n + 1, quot, r =>
    let (a, b) := divAux q 4 quot r
    outer q n a (b.add q)

@[expect run,
  herr "^abi\\.convert.*keeps this type in Lean.s layout" under "--explain" × 0,
  hout "hpl-call" under "--report --only conv-loop" × 0]
public def main (args : List String) : IO Unit := do
  let q : P := ⟨#[3, 5, 7]⟩
  IO.println (outer q (3 + args.length) ⟨#[]⟩ ⟨#[1, 2, 3, 4, 5, 6]⟩).words.size

import Leaner.Annot.Expect
def cap : List (Nat × UInt64) := (List.range 24).map fun k => (k, k.toUInt64 * 7 + 3)

partial def eval (cap env : List (Nat × UInt64)) (p : Nat) : UInt64 :=
  let get (k : Nat) := (env.lookup k).getD 0
  if p == 0 then get 0
  else get 1 + get 100 * get 5 + get 20 + eval cap ((100, (get 100) - 1) :: cap) (p - 1)

def run (reps depth : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for r in [0:reps] do
    acc := (acc ^^^ eval cap ((100, (depth + r % 5).toUInt64) :: cap) (depth + r % 5)) * 1099511628211
  return acc

@[expect run, exec args "2000",
  allocs +hpl "2000" -lean "2000" ≤ 0,
  herr "note: .*unbox Prod Nat UInt64|note: List\\.lookup.*box Prod Nat UInt64" under "--explain" × 0,
  c "^(x_[0-9]+) = lean_ctor_get\\(x_[0-9]+, 0\\);" "…" "^(x_[0-9]+) = lean_ctor_get\\(\\1, 1\\);" "…" "= lean_unbox_uint64\\(\\2\\);" in "^List\\.lookup\\._at_\\.eval\\.spec_0\\._redArg\\._hpl_r\\._hpl_(slow|fast)$" × 2,
  noc "(lean|hpl)_alloc_ctor|hpl_s[0-9]+_(un)?box|lean_box_uint64|lean_inc|[a-z]+_dec\\(" in "^List\\.lookup\\._at_\\.eval\\.spec_0\\._redArg\\._hpl_r(\\.|$)",
  c "^(x_[0-9]+) = (lean|hpl)_alloc_ctor\\(1, 2, 0\\);" "lean_ctor_set\\(\\1, 0, x_[0-9]+\\);" "lean_ctor_set\\(\\1, 1, x_0\\);" in "^eval\\._hpl_acc\\._hpl_(slow|fast)$" × 2]
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 100
  IO.println (run n 30)

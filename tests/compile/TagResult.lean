import tests.compile.TagResultLib
import Leaner.Annot.Expect

open TagResult

@[noinline] def classify (store : Shelf UInt32) (key fuel : Nat) (yes no : α) : α :=
  match lookup store key fuel with
  | .data _ => yes
  | _ => no

@[noinline] def inspectReply (store : Shelf UInt32) (key fuel : Nat) : Nat :=
  match lookup store key fuel with
  | .empty => 0
  | .data p => p.number + p.bytes.size + (p.bytes.getD 1 0).toNat
  | .expired => 1

@[expect run, flags "--hpli" "{dir}/hpli",
  record "clone" "classify._redArg._hpl_r" "TagResult.lookup._hpl_lib" "cloned" "tag result *",
  c "= \\1\\(" in "^inspectReply\\._hpl$" bind "TagResultLib.hpli" "\"fn\":\"TagResult\\.lookup\",\"kind\":\"refined\",\"sym\":\"(hpl_l_TagResult_lookup__[0-9a-f]+)\",\"alias\":true" × 1,
  c "uint64_t .*lookup.*__tag.*\\(.*\\) *\\{$",
  c "= .*lookup.*__tag.*\\(" in "^classify\\._redArg\\._hpl_r$" × 1,
  noc "= .*lookup.*__tag.*\\(" in "^inspectReply\\._hpl$",
  exec args "9"]
def main (args : List String) : IO Unit := do
  let n := (args.headD "2").toNat!
  let a : Array Packet := #[⟨#[5, 17], n⟩, ⟨#[8, 19, 23], 2 * n⟩]
  let shelf : Shelf UInt32 := .ready #[0, 1] a
  for (key, fuel) in [(1, n), (2, n), (0, 0), (0, n)] do
    IO.println ((classify shelf key fuel (#[7] : Array UInt32) #[3]).getD 0 0, inspectReply shelf key fuel)

import tests.compile.CloneLibMod
import Leaner.Annot.Expect

@[noinline] def join2 (xs : List String) : String := "; ".intercalate xs

@[expect run, flags "--runtime" "lean" "--hpli" "{dir}/hpli",
  libflags "-Z" "clone-threshold=40",
  c "^LEAN_EXPORT .* \\1\\(.*\\) *\\{$" lib "CloneLibMod" bind "CloneLibMod.hpli" "\"fn\":\"String\\.intercalate\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" × 1,
  noc "= l_String_intercalate\\(" lib "CloneLibMod",
  c "^LEAN_EXPORT .* \\1\\(.*\\) *\\{$" lib "CloneLibMod" bind "CloneLibMod.hpli" "\"fn\":\"Nat\\.reprFast\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" × 1,
  noc "= l_Nat_reprFast\\(" lib "CloneLibMod",
  c "^LEAN_EXPORT .* \\1\\(.*\\) *\\{$" lib "CloneLibMod" bind "CloneLibMod.hpli" "\"fn\":\"List\\.MergeSort\\.Internal\\.mergeSortTR₂\\._redArg\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" × 1,
  noc "= l_List_MergeSort_Internal_mergeSortTR_u2082___redArg\\(" lib "CloneLibMod",
  c "^LEAN_EXPORT .* \\1\\(.*\\) *\\{$" lib "CloneLibMod" bind "CloneLibMod.hpli" "\"fn\":\"Nat\\.digitChar\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" × 1,
  herr "^kept-lib\tString.intercalate\t" of "tests/compile/CloneLibMod.lean" under "--runtime lean --explain" × 0,
  c "^LEAN_EXPORT .* \\1\\(.*\\) *\\{$" of "tests/compile/CloneLibMod.lean" bind "CloneLibMod.hpli" "\"fn\":\"String\\.intercalate\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" under "--runtime lean --explain -Z clone-threshold=40" × 1,
  herr "^kept-lib\tNat\\.digitChar\timporter\tcalled: the linked Lean entry needs no specialization or unbounded conversion$" of "tests/compile/CloneLibMod.lean" under "--runtime lean --explain" × 1,
  variant "-Z" "disable=clone",
  c "= \\1\\(x_[0-9]+, x_[0-9]+\\);$" in "^join2$" bind "CloneLibMod.hpli" "\"fn\":\"String\\.intercalate\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"" under "-Z disable=clone",
  noc "___hpl__lib[A-Za-z0-9_]*___hpl_in_tests_compile_CloneLibUse" under "-Z disable=clone",
  record "clone" "*" "Nat.digitChar" "kept" "called: it has an interface record and * nodes (copied up to 40,*",
  c "= \\1\\(" bind "CloneLibMod.hpli" "\"fn\":\"Nat\\.digitChar\",\"kind\":\"copy\",.*\"sym\":\"([a-zA-Z0-9_]+)\"",
  noc "hpl_l_Nat_digitChar___hpl__lib___hpl_in_tests_compile_CloneLibUse",
  c "= l_Nat_digitChar\\(" under "! --runtime lean",
  noc "hpl_l_Nat_digitChar___hpl__lib___hpl_in_tests_compile_CloneLibUse" under "! --runtime lean",
  c "= hpl_l_Nat_digitChar___hpl__lib___hpl_in_tests_compile_CloneLibUse\\(" under "! --runtime lean -Z clone-threshold=40"]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  IO.println (CloneLibMod.join ["a", "bc", "", "d"])
  IO.println (join2 ["x", "y"])
  IO.println s!"{CloneLibMod.rev (List.range (10 + z))} {(CloneLibMod.rev (List.range (100000 + z))).length}"
  IO.println s!"{CloneLibMod.shown (12345 + z)} {CloneLibMod.shown (2^70 + z)}"
  IO.println s!"{CloneLibMod.sorted [5 + z, 3, 9, 1, 3]} {CloneLibMod.same [some (1 + z), none] [some 1, none]} {CloneLibMod.same [some z] [none]}"
  return 0

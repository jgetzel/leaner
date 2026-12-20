import tests.compile.ClosedIOLib
import Leaner.Annot.Expect

@[expect run, leanlib "ClosedIOLib",
  explain "clone" "tick" "cloned" "*",
  record "clone" "twice._hpl_lib" "tick" "cloned" "*",
  explain "clone" "Seeds.empty._redArg" "cloned" "*",
  record "kept-lib" "*" "closed_term" "*" × 0,
  c "^static inline __attribute__\\(\\(always_inline\\)\\) lean_object\\* hpl_l_Seeds_empty___redArg___hpl__lib[_a-zA-Z0-9]*\\(void\\) \\{$",
  noc "^static [a-z0-9_]*[* ]*hpl_l_(tick|twice)___hpl__lib[_a-zA-Z0-9]*___once\\(void\\)"]
def main (args : List String) : IO Unit := do
  let z := args.length
  IO.println s!"{← twice z} {← twice (5 + z)} {← tick}"
  IO.println s!"{(grow #[1] (3 + z)).xs} {(grow #[2] (2 + z)).xs} {(grow #[1] z).ys} {(Seeds.empty #[] 7).xs.size}"

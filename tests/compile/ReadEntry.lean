import tests.compile.ReadEntryLib
import Leaner.Annot.Expect

@[expect run, flags "--runtime" "lean" "-Z" "disable=clone",
  c "array_get_size" in "fn:^LEAN_EXPORT [^;]* l_extent\\(" lib "ReadEntryLib" × 2,
  c "array_get_size" in "fn:^LEAN_EXPORT [^;]* l_chooseSize\\(" lib "ReadEntryLib" × 2,
  noc "_unbox|hpl_l_(extent|chooseSize)" in "fn:^LEAN_EXPORT [^;]* l_(extent|chooseSize)\\(" lib "ReadEntryLib",
  c "\"fn\":\"(extent|chooseSize)\",\"kind\":\"worker\"" lib "ReadEntryLib.hpli" × 2,
  noc "\"wrapper\":\"(extent|chooseSize)\"" lib "ReadEntryLib.hpli",
  c "= l_extent\\(",
  c "= l_chooseSize\\(" × 2,
  out "^\\(5, \\(1, 2\\)\\)$"]
def main (args : List String) : IO Unit := do
  let a : Bundle := ⟨⟨Array.replicate (args.length + 2) 3, #[1.5], #[5, 6, 7]⟩, #[8]⟩
  IO.println (extent a, chooseSize a a true, chooseSize a a false)

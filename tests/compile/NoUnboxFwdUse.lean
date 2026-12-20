import tests.compile.NoUnboxFwdLib
import Leaner.Annot.Expect

@[expect run, leanlib "NoUnboxFwdLib", flags "-Z" "no-unbox",
  c "leaner: List\\.range\\.loop\\._hpl_lib\\._hpl_fwd\\._hpl_fuse_",
  c "^/\\* hpl: " under "-Z enable=wf-strict"]
def main (args : List String) : IO Unit := do
  let z := args.length
  let ix : Ix := { cols := #[0, 1, 2], colls := #[0, 0, 0] }
  IO.println s!"{eqPrefix #[(1, 0, 0), (2, 0, 0), (4, 1, 0)] (1+z) ix}"

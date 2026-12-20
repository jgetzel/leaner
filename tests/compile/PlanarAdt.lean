import tests.compile.PlanarAdtLib
import tests.compile.PlanarAdtMk
import Leaner.Annot.Expect

@[expect run, leanlib "PlanarAdtMk", flags "-Z" "disable=clone" "--hpli" "{dir}/hpli",
  variant "--strict",
  c "^soa\tArray \\(Prod UInt32 UInt32\\)\tplanes\tPlanarAdtLib" lib "PlanarAdtLib.notes",
  c "\"mono\":\"H\",\"layout\":.*\"adt\":\"HK\".*\"struct\":\"Prod UInt32 UInt32\".*\"planar\":true.*\"arr\":\\{\"rec\":\"H\"\\}" lib "PlanarAdtLib.hpli",
  herr "^soa\tArray \\(Prod UInt32 UInt32\\)\tplanes\tadopted$" under "--explain",
  herr "^abi\\.(mismatch|convert)" under "--explain" × 0,
  c "\"wrapper\":\"PlanarAdtLib\\.(describe|render)\",\"cost\":\"O\\(n\\)\"" lib "PlanarAdtLib.hpli" × 2,
  c " = hpl_t[0-9]+_unboxm\\(x_[0-9]+\\);" in "^main$" × 2,
  c "^(x_[0-9]+) = l_PlanarAdtMk_mk\\(" "^(x_[0-9]+) = hpl_l___hpl__from__lean_[^(]+\\(\\2\\);" "^(x_[0-9]+) = hpl_t[0-9]+_unboxm\\(\\3\\);" "…" " = \\1\\(\\4, " bind "PlanarAdtLib.hpli" "\"fn\":\"PlanarAdtLib\\.render\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_PlanarAdtLib_render__[0-9a-f]+)\",\"alias\":true" × 1,
  c "^(x_[0-9]+) = l_PlanarAdtMk_leaf\\(" "^(x_[0-9]+) = hpl_l___hpl__from__lean_[^(]+\\(\\2\\);" "^(x_[0-9]+) = hpl_t[0-9]+_unboxm\\(\\3\\);" " = \\1\\(\\4\\);" bind "PlanarAdtLib.hpli" "\"fn\":\"PlanarAdtLib\\.describe\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_PlanarAdtLib_describe__[0-9a-f]+)\",\"alias\":true" × 1,
  noc "= l_PlanarAdtLib_(describe|render)\\("]
def main (args : List String) : IO Unit := do
  let k := PlanarAdtMk.mk (3 + args.length)
  IO.println (PlanarAdtLib.render k 2)
  IO.println (PlanarAdtLib.describe (PlanarAdtMk.leaf (3 + args.length)))

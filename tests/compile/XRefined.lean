import Leaner.Annot.Expect

@[expect cmd "tests/fuzz/fuzz.sh" "--files" "tests/fuzz/fuzz-failures/split-hfn-804.lean",
  c "= \\1\\(" lib ".lake/fuzz-file/split-hfn-804/hpl-all.c"
    bind ".lake/fuzz-file/split-hfn-804/hpl-all.d/FuzzLib.hpli" "\"fn\":\"hRun\",\"kind\":\"refined\",\"sym\":\"(hpl_l_hRun__[0-9a-f]+)\",\"alias\":true,\"shapes\":\\[\"HFn\",\"UInt64\",\"UInt64\"\\]" × 1,
  c "= \\1\\(" lib ".lake/fuzz-file/split-hfn-804/hpl-all.c"
    bind ".lake/fuzz-file/split-hfn-804/hpl-all.d/FuzzLib.hpli" "\"fn\":\"apBump\",\"kind\":\"refined\",\"sym\":\"(hpl_l_apBump__[0-9a-f]+)\",\"alias\":true,\"shapes\":\\[\"AP\",\"Nat\",\"UInt64\"\\]" × 1,
  c "= \\1\\(" lib ".lake/fuzz-file/split-hfn-804/hpl-all.c"
    bind ".lake/fuzz-file/split-hfn-804/hpl-all.d/FuzzLib.hpli" "\"fn\":\"m3Bump\",\"kind\":\"refined\",\"sym\":\"(hpl_l_m3Bump__[0-9a-f]+)\",\"alias\":true,\"shapes\":\\[\"M3\",\"Nat\",\"UInt64\"\\]" × 1,
  noc "acomps: hRun\\." lib ".lake/fuzz-file/split-hfn-804/hpl-all.d/FuzzLib.c"]
def carrier : Nat := 0

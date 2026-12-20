import Leaner.Annot.Expect

@[expect cmd "tests/fuzz/fuzz.sh" "--files" "tests/fuzz/fuzz-failures/split-clofield-2574.lean",
  c "= \\1\\(" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.c"
    bind ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.hpli" "\"fn\":\"pRun\",\"kind\":\"refined\",\"sym\":\"(hpl_l_pRun__[0-9a-f]+)\",\"alias\":true" × 2,
  c "= \\1\\(" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.c"
    bind ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.hpli" "\"fn\":\"bRun\",\"kind\":\"refined\",\"sym\":\"(hpl_l_bRun__[0-9a-f]+)\",\"alias\":true" × 2,
  c "^LEAN_EXPORT hpl_s[0-9]+ hpl_l_pRun__[0-9a-f]+\\(lean_object\\* x_0_f0, lean_object\\* x_0_f1, .*\\) \\{$" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.c",
  c "^LEAN_EXPORT hpl_s[0-9]+ hpl_l_bRun__[0-9a-f]+\\(lean_object\\* x_0_f0, uint8_t x_0_f1, .*\\) \\{$" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.c",
  noc "hpl_ensure_exclusive\\(x_0(\\.f0|_f0)\\)" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.c",
  c "= \\1\\(" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.c"
    bind ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.hpli" "\"fn\":\"inspect\\._redArg\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_inspect___redArg___hpl__r__[0-9a-f]+)\"" × 2,
  noc "hpl_has_comp\\(x_[01], 0\\)" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.c",
  c "^if \\(hpl_has_comp\\(x_0, 1\\)\\) \\{$" "^(_e[0-9]+) = hpl_ensure_exclusive\\(lean_ctor_get\\(x_0, 1\\)\\);$" "^lean_ctor_set\\(x_0, 1, \\1\\);$"
    in "^inspect\\._redArg\\._hpl_r$" lib ".lake/fuzz-file/split-clofield-2574/hpl-all.d/FuzzLib.c"]
def carrier : Nat := 0

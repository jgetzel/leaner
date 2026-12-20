import Leaner.Annot.Expect

@[expect cmd "tests/fuzz/fuzz.sh" "--files" "tests/fuzz/fuzz-failures/split-refined-key.lean",
  c "= \\1\\(" lib ".lake/fuzz-file/split-refined-key/hpl-all.c"
    bind ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.hpli" "\"fn\":\"hRun\\._redArg\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_hRun___redArg___hpl__r__[0-9a-f]+)\"" × 1,
  noc "acomps: hRun\\." lib ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.c",
  c "= \\1\\(" lib ".lake/fuzz-file/split-refined-key/hpl-all.c"
    bind ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.hpli" "\"fn\":\"apBump\\._redArg\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_apBump___redArg___hpl__r_1___[0-9a-f]+)\".*\"shapes\":\\[\"AP\",\"Nat\",\\[\"Array\",\"UInt64\"\\],\"UInt64\"\\]" × 1,
  c "= \\1\\(" lib ".lake/fuzz-file/split-refined-key/hpl-all.c"
    bind ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.hpli" "\"fn\":\"apBump\\._redArg\\._hpl_r\",\"kind\":\"worker\".*\"sym\":\"(hpl_l_apBump___redArg___hpl__r__[0-9a-f]+)\"" × 1,
  c "= \\1\\(" lib ".lake/fuzz-file/split-refined-key/hpl-all.c"
    bind ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.hpli" "\"fn\":\"m3Bump\\._redArg\",\"kind\":\"refined\".*\"sym\":\"(hpl_l_m3Bump___redArg___hpl__r__[0-9a-f]+)\".*\"shapes\":\\[\"M3\",\"Nat\",\\[\"Array\",\"UInt64\"\\],\"UInt64\"\\]" × 1,
  c "^LEAN_EXPORT uint64_t hpl_l_apBump___redArg___hpl__r_1___[0-9a-f]+\\(lean_object\\* x_0_f0, lean_object\\* x_0_f1, lean_object\\* x_1, lean_object\\* x_2\\) \\{$"
    "^hpl_s[0-9]+ x_0;$" "^lean_object\\* (_e[0-9]+);$" "^x_0\\.f0 = x_0_f0;$" "^x_0\\.f1 = x_0_f1;$" "^\\1 = hpl_ensure_exclusive\\(x_0\\.f0\\);$" "^x_0\\.f0 = \\1;$"
    lib ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.c",
  c "^LEAN_EXPORT uint64_t hpl_l_m3Bump___redArg___hpl__r__[0-9a-f]+\\(hpl_s[0-9]+ x_0, lean_object\\* x_1, lean_object\\* x_2\\) \\{$"
    "^lean_object\\* (_e[0-9]+);$" "^\\1 = hpl_ensure_exclusive\\(x_0\\.f0\\);$" "^x_0\\.f0 = \\1;$"
    lib ".lake/fuzz-file/split-refined-key/hpl-all.d/FuzzLib.c"]
def carrier : Nat := 0

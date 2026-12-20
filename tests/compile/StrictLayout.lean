import Leaner.Annot.Expect
@[extern "hpl_strict_ext"] opaque extRev : Array UInt64 → Array UInt64

@[expect flags "--runtime" "lean" "--decl" "extLoop",
  hout "\"fn\":\"extLoop\\._hpl_(slow|fast)\",\"msg\":\"box Array \\(UInt64\\) for an argument of `extRev`, inside a loop: O\\(n\\) per iteration\",.*\"record\":\"note\"" under "--report --json --only note",
  herr "^tests/compile/StrictLayout\\.lean: note: extLoop\\._hpl_(slow|fast): x_[0-9]+: box Array \\(UInt64\\) for an argument of `extRev`, inside a loop: O\\(n\\) per iteration$" under "--report --json --only note",
  herr "^leaner: error\\[layout.lost\\] extLoop\\._hpl_(slow|fast): x_[0-9]*: box Array \\(UInt64\\) for an argument of .extRev., inside a loop: O\\(n\\) per iteration$" under "--strict-layout" fails]
partial def extLoop (a : Array UInt64) (n : Nat) : Array UInt64 :=
  if n == 0 then a else extLoop ((extRev a).push 1) (n - 1)

import tests.compile.InitFoldLib
import Leaner.Annot.Expect

def viaLib : Nat := scaled 3
def viaConst : Nat := libTot + 3
def viaImplC : Nat := viaImpl 7
def viaLibD : Nat := scaledD 3
def viaConstD : Nat := libTotD + 3

@[noinline] def use (k : Nat) : Nat := viaLib + k
@[noinline] def sub (k : Nat) : Nat := scaled 5 + k
@[noinline] def useConst (k : Nat) : Nat := viaConst + k
@[noinline] def useImpl (k : Nat) : Nat := viaImplC + k
@[noinline] def useD (k : Nat) : Nat := viaLibD + k
@[noinline] def subD (k : Nat) : Nat := scaledD 5 + k
@[noinline] def useConstD (k : Nat) : Nat := viaConstD + k
@[noinline] def subE (k : Nat) : Nat := scaledE 5 + k
@[noinline] def subTot (k : Nat) : Nat := libTot + 3 + k
@[noinline] def subImpl (k : Nat) : Nat := viaImpl 7 + k
@[noinline] def subTotE (k : Nat) : Nat := libTotE + 3 + k

@[expect run, flags "--hpli" "{dir}/hpli",
  herr " consteval (via|use|sub)[A-Za-z]*(\\._hpl_closed_[0-9a-f]+)? baked " under "--explain" × 0,
  herr "^tests/compile/InitFold\\.lean:[0-9]+ consteval viaLib kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9]+ consteval viaConst kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9]+ consteval viaImplC kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9]+ consteval viaLibD kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9]+ consteval viaConstD kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9?]+ consteval sub\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9?]+ consteval subD\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9?]+ consteval subTot\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9?]+ consteval subImpl\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain",
  herr "^tests/compile/InitFold\\.lean:[0-9?]+ consteval subTotE\\._hpl_closed_[0-9a-f]+ kept .*filled by an \\[init\\] declaration" under "--explain"]
def main (args : List String) : IO Unit := do
  IO.println (use args.length)
  IO.println (sub args.length)
  IO.println (useConst args.length)
  IO.println (useImpl args.length)
  IO.println (useD args.length)
  IO.println (subD args.length)
  IO.println (useConstD args.length)
  IO.println (subE args.length)
  IO.println (subTot args.length)
  IO.println (subImpl args.length)
  IO.println (subTotE args.length)

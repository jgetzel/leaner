import tests.compile.ConvLib
import Leaner.Annot.Expect

@[noinline, nospecialize] def lenAfter (a : Array UInt64) (f : Array UInt64 → Array UInt64) : Nat :=
  (f a).size + countWords a

@[expect run, leanlib "ConvLib",
  hout "^tests/compile/Conv\\.lean:[0-9:]+ site lenAfter\\._hpl#[0-9]+ lean-call - apply args=1" under "--report",
  hout "site lenAfter\\._hpl#[0-9]+ conv - .* (for=closure-call|from=apply) " under "--report" × 0,
  hout "^tests/compile/Conv\\.lean:4 site lenAfter#[0-9]+ conv - unbox Array_\\(UInt64\\) O\\(n\\) from=param var=x[0-9]+ origin=unbox$" under "--report",
  hout "^tests/compile/Conv\\.lean:4 note lenAfter x_[0-9]+ unbox Array \\(UInt64\\) \\(x_0, O\\(n\\) copy of a Lean array\\) \\(wrapper for Lean.s callers\\) site=lenAfter#[0-9]+$" under "--report",
  hout "site lenAfter\\._hpl#[0-9]+ conv - box Array_\\(UInt64\\) O\\(n\\) for=countWords var=x[0-9]+ origin=box origin-fn=lenAfter$" under "--report -Z disable=clone",
  hout "note lenAfter x_[0-9]+ box Array \\(UInt64\\) for an argument of .countWords. site=lenAfter\\._hpl#[0-9]+$" under "--report -Z disable=clone",
  hout "^tests/compile/Conv\\.lean:4 fn lenAfter\\._hpl .* conv=1 heap-allocs=1$" under "--report -Z disable=clone",
  prof "\"event\":\"conv\",\"fn\":\"lenAfter\\._hpl\",\"kind\":\"conv\".*\"pos\":\"tests/compile/Conv\\.lean:5:15\",.*\"site\":\"lenAfter\\._hpl#[0-9]+\",\"count\":305,\"bytes\":7320" under "-Z disable=clone" × 1,
  prof "\"kind\":\"outside-hpl\".*\"site\":\"outside-hpl\",\"count\":[1-9][0-9]*," × 1,
  prof "\"site\":\"outside-hpl@start\",\"kind\":\"outside-hpl-after\".*\"count\":[1-9][0-9]*," × 1,
  prof sum "\"kind\":\"outside-hpl-after\"" except "\"site\":\"outside-hpl@start\"" ≥ 1,
  prof sum "\"kind\":\"outside-hpl-after\"" except "\"site\":\"outside-hpl@start\"" ≤ 6,
  prof sum "\"kind\":\"outside-hpl-after\"" under "-Z disable=clone" except "\"site\":\"outside-hpl@start\"" ≤ 6]
def main (args : List String) : IO Unit := do
  let a := (Array.range (100 + args.length)).map (·.toUInt64)
  let fs : Array (Array UInt64 → Array UInt64) := #[Array.reverse, Array.pop]
  let f := fs[args.length % 2]!
  IO.println (lenAfter a f + lenAfter (a.push 1) f + lenAfter (a.push 2) f)

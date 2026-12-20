import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def m1Mutant (c : String) : String :=
  let key := "(lean_closure_fun("
  match c.splitOn key with
  | [] => c
  | first :: rest =>
    let step (acc : String) (p : String) : String :=
      let v := p.toList.takeWhile fun ch => ch.isLower || ch.isDigit || ch == '_'
      let r1 := String.ofList (p.toList.drop v.length)
      let hit : Option String := do
        guard (!v.isEmpty)
        let r2 ← (r1.dropPrefix? ") == hpl_ft_").map (·.toString)
        let t := r2.toList.takeWhile wordCh
        guard (!t.isEmpty)
        let r3 ← ((String.ofList (r2.toList.drop t.length)).dropPrefix? "[lean_closure_num_fixed(").map (·.toString)
        let v2 := r3.toList.takeWhile fun ch => ch.isLower || ch.isDigit || ch == '_'
        guard (!v2.isEmpty)
        let r4 ← ((String.ofList (r3.toList.drop v2.length)).dropPrefix? ") & 15])").map (·.toString)
        pure r4
      match hit with
      | some r4 => acc ++ "(1)" ++ r4
      | none => acc ++ key ++ p
    rest.foldl step first

def mulFlatEntry : String := "(void*)hpl_l_UInt64_mul___hpl__slot___hpl__f0"

def m3Mutant (c : String) : String :=
  let key := mulFlatEntry
  "\n".intercalate ((c.splitOn "\n").map fun l =>
    match l.splitOn key with
    | a :: b :: rest =>
      let sfx := b.toList.takeWhile wordCh
      let r := String.ofList (b.toList.drop sfx.length)
      if r.startsWith ", " then a ++ "(void*)hpl_l_UInt64_add___hpl__slot___hpl__f0" ++ String.ofList sfx ++ r ++ (if rest.isEmpty then "" else key ++ key.intercalate rest)
      else l
    | _ => l)

def allocNum (e : String) : Option Int :=
  (e.splitOn "\n").findSome? fun l => (l.dropPrefix? "allocs ").bind fun r => (r.toString.toNat?).map (Int.ofNat ·)

def check (top : FilePath) : IO String := do
  let x ← workDir top
  lean x true "lib.ref.c" "tests/run/FlatCloLib.lean"
  hplTo x "tests/run/FlatCloLib.lean" "lib.hpl.c" #["--runtime", "lean"]
  lean x false "main.ref.c" "tests/run/FlatClo.lean"
  let (nc, _, notes) ← R.parts <$> exec hplExe #["tests/run/FlatClo.lean", "-o", (x / "main.hpl.c").toString, "--runtime", "lean", "--explain"] #[("LEAN_PATH", some x.toString)]
  unless nc == 0 do fail "hpl FlatClo fails"
  IO.FS.writeFile (x / "main.notes") notes
  leanc "allocs.o" #["-O2", "-c", "tests/Harness/allocs.c", "-o", (x / "allocs.o").toString]
  compile x #["-O2"] #["lib.ref.c", "lib.hpl.c", "main.ref.c", "main.hpl.c"]
  let o (n : String) := (x / n).toString
  let mut refOut := ""
  for m in ["ref", "hpl"] do
    for l in ["ref", "hpl"] do
      linkRun x s!"link {m}-{l}" #[o s!"main.{m}.o", o s!"lib.{l}.o", o "allocs.o", "-Wl,--wrap=lean_alloc_small_object_core"] s!"{m}-{l}"
      let (c, so, _) ← R.parts <$> exec (x / s!"{m}-{l}").toString #["50", "7", "3"]
      unless c == 0 do fail s!"main by {m}, library by {l}: failed"
      if m == "ref" && l == "ref" then refOut := so
      unless so == refOut do fail s!"main by {m}, library by {l}: output differs"
  let nl := notes.splitOn "\n"
  let stepSites := nl.filterMap fun l =>
    match tabs l with
    | ["closure", f, v, "?", kind, detail] =>
      if has f ".step." && v.startsWith "x_" then some ((f, v), kind, detail) else none
    | _ => none
  let flatOverLimit := stepSites.any fun (site, kind, detail) =>
    kind == "kept" && has detail " candidates (at most " &&
      stepSites.any fun (other, k, _) => other == site && k == "flat"
  unless flatOverLimit do fail s!"no flat call at a step site above the guard limit ({x}/main.notes)"
  let na (n : Nat) (mode : Nat) : IO Int := do
    let (_, _, e) ← R.parts <$> exec (x / "hpl-hpl").toString #["200", toString n, "3", toString mode]
    match allocNum e with
    | some k => pure k
    | none => fail s!"no allocs line for {n} {mode}"
  let a := (← na 30 0) - (← na 3 0)
  let b := (← na 30 1) - (← na 3 1)
  unless (b - a ≤ 8) && (a - b ≤ 8) do fail s!"{a} allocations in 27 steps without the library's closures, {b} with them (want the same: flat calls)"
  let c := (← na 30 2) - (← na 3 2)
  unless (c - a ≤ 8) && (a - c ≤ 8) do fail s!"{a} allocations in 27 steps without Lean's dictionaries, {c} with them (want the same: flat calls)"
  let mh ← IO.FS.readFile (x / "main.hpl.c")
  let mulFlat := (lns mh).any fun l =>
    l.startsWith "static const hpl_cdesc hpl_l_insts___hpl__data" &&
      (l.splitOn mulFlatEntry).tail.any fun p =>
        (String.ofList (p.toList.dropWhile wordCh)).startsWith ", (void*)hpl_l_UInt64_mul___hpl__slot"
  unless has mh "hpl_l_insts___hpl__data()" && mulFlat do fail s!"insts is not read from hpl's copy, or UInt64.mul's closure has no flat entry ({x}/main.hpl.c)"
  let sumGuard := nl.any fun l =>
    let f := tabs l
    (f.zipIdx.any fun (s, k) => has s "sumCfg" && k + 3 < f.length && f[k+1]!.startsWith "x_" && f[k+2]! == "instInhabitedCfg.default._lam_0" && f[k+3]!.startsWith "guarded")
  if sumGuard then fail s!"the Inhabited default of Cfg is a guard candidate at sumCfg's application ({x}/main.notes)"
  unless (mh.splitOn "\n").any (fun l => has l "(lean_object*, hpl_s" && has l "*))(((hpl_cdesc*)lean_closure_get(" && has l "->flat))(" && has l ", &_e") do fail "no flat call passes Big by pointer (EmitC.flatIo)"
  let m1 := m1Mutant mh
  let m2 := replaceFirstPerLine mh "(void*)hpl_l_behaviours___lam__0___hpl__f1, " "(void*)hpl_l_behaviours___lam__3___hpl__f1, "
  let m3 := m3Mutant mh
  unless m1 != mh && m2 != mh && m3 != mh do fail "a mutant did not apply"
  IO.FS.writeFile (x / "m1.c") m1
  IO.FS.writeFile (x / "m2.c") m2
  IO.FS.writeFile (x / "m3.c") m3
  hplTo x "tests/run/FlatClo.lean" "sp.c" #["--runtime", "lean", "--split", "3"]
  compile x #["-O2"] #["sp.c", "sp.part1.c", "sp.part2.c", "sp.part3.c"]
  linkRun x "link sp" #[o "sp.o", o "sp.part1.o", o "sp.part2.o", o "sp.part3.o", o "lib.hpl.o"] "sp"
  let (sc, sout, _) ← R.parts <$> exec (x / "sp").toString #["50", "7", "3"]
  unless sc == 0 && sout == refOut do fail "--split 3: output differs"
  for m in ["m1", "m2", "m3"] do
    compile x #["-O2"] #[s!"{m}.c"]
    linkRun x s!"link {m}" #[o s!"{m}.o", o "lib.ref.o"] m
    let (mc, mo, _) ← R.parts <$> exec (x / m).toString #["50", "7", "3"]
    if mc == 0 && mo == refOut then fail s!"mutant {m} passes"
  return s!"4 builds and --split 3 equal, step site above the guard limit uses a flat call, {a} allocations in 27 steps with and without the library's closures, {c} with Lean's dictionaries, 3 mutants fail"

@[expect script "{dir}", msg "^ok: FlatClo: "]
def main (args : List String) : IO UInt32 := finish "FlatClo" (check args.head!)

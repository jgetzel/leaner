import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FileIOHandle: "]
def main (args : List String) : IO UInt32 := finish "FileIOHandle" do
  let d ← fresh args.head!
  let rt := #["--runtime", "leaner", "-Z", "allow-rt", "--root", "hpl_rt_live_blocks"]
  let live ← cc "tests/Harness/live.c" #[] (some (d / "live.o"))
  let livehpl ← cc "tests/Harness/live.c" #["-DHPL_RUNTIME_HPL"] (some (d / "livehpl.o"))
  let scratch := d / "scratch"
  let (hlh, hll) ← build d "hl-lean" "tests/run/HandleLeak.lean" #["--runtime", "lean"] (extra := #[live])
  let (hlh2, hlp) ← build d "hl-hpl" "tests/run/HandleLeak.lean" rt #[livehpl]
  discard <| pure hlh
  let hls ← splitBld d "hl" "tests/run/HandleLeak.lean" rt #[livehpl]
  let mut hr := #[]
  for (v, b) in [("hl-lean", hll), ("hl-hpl", hlp), ("hl-split", hls)] do
    rmrf scratch
    hr := hr.push (← runRaw d v b [scratch.toString])
  sameRaw hr[0]! hr[1]! "tests/run/HandleLeak.lean's bytes under --runtime leaner"
  sameRaw hr[0]! hr[2]! "tests/run/HandleLeak.lean's bytes with --split 3"
  must (hr[1]!.code == 0 && hasLn hr[1]!.text "leak 0 0") s!"handles leave live blocks under --runtime leaner\n{hr[1]!.text}"
  let hm := d / "hm"
  IO.FS.createDirAll (hm / "tests" / "run")
  let env : Array (String × Option String) := #[("LEAN_PATH", some s!"{hm}:{(← IO.getEnv "LEAN_PATH").getD ""}")]
  discard <| ok (← exec "lean" #["-o", (hm / "tests/run/HandleLib.olean").toString, "-c", (hm / "lib.ref.c").toString, "tests/run/HandleLib.lean"] env) "lean HandleLib"
  let hib := #["--hpli", (hm / "hpli").toString, "--runtime", "leaner", "-Z", "allow-rt"]
  let libh ← hplOk hm "lib.hpl" "tests/run/HandleLib.lean" hib env
  let libref ← cc (hm / "lib.ref.c")
  let libo ← cc libh.c
  let mut globs := [← IO.FS.readFile libh.c]
  for m in ["A", "B"] do
    discard <| ok (← exec "lean" #["-c", (hm / s!"m{m}.ref.c").toString, s!"tests/run/HandleMulti{m}.lean"] env) s!"lean HandleMulti{m}"
    let mh ← hplOk hm s!"m{m}.hpl" s!"tests/run/HandleMulti{m}.lean" hib env
    let lk := (← readOpt (mh.c.withExtension "link")).map (words ∘ lat) |>.getD #[]
    linkOk #[libref, ← cc (hm / s!"m{m}.ref.c")] (hm / s!"m{m}.ref")
    let l ← link #[libo, ← cc mh.c] (hm / s!"m{m}.hpl") lk
    must (l.code == 0) s!"two modules that reach the handles (HandleMulti{m}) do not link under --runtime leaner\n{l.err}"
    let inp := hm / "in.txt"
    IO.FS.writeFile inp "stdin line\nsecond\n"
    let mut rr := #[]
    for v in ["ref", "hpl"] do
      rmrf (hm / s!"f{m}")
      rmrf (hm / s!"f{m}.m")
      rr := rr.push (← runRaw hm s!"m{m}.{v}" (hm / s!"m{m}.{v}") [(hm / s!"f{m}").toString] #[] inp.toString)
    must (hasLn rr[0]!.text "lib bytes" && hasLn rr[0]!.text "stdin line") s!"HandleMulti{m} under Lean does not print what the test reads\n{rr[0]!.text}"
    sameRaw rr[0]! rr[1]! s!"HandleMulti{m}'s stdout, stderr or exit code between Lean and --runtime leaner"
    globs := globs ++ [← IO.FS.readFile mh.c]
  let weak := "__attribute__((weak)) lean_external_class hpl_rt_h_class = "
  must (hasLine globs[0]! (·.startsWith weak) && hasLine globs[2]! (·.startsWith weak)) "the handles' glue is not in both modules' C (the two-module case tests nothing)"
  let hplc ← IO.FS.readFile hlh2.c
  let stdinGlue (c : String) := hasLine c (·.startsWith "__attribute__((weak)) lean_obj_res hpl_rt_get_stdin(void)")
  let stdinUse (c : String) := hasLine c (fun l => has l "hpl_rt_get_stdin" && !l.startsWith "#define " && !l.startsWith "__attribute__((weak)) lean_obj_res hpl_rt_get_stdin(void)")
  must (globs.all (fun c => stdinGlue c || !stdinUse c) && (globs.filter stdinGlue).length ≥ 2 && has hplc "hpl_rt_h_class" && !(has hplc "hpl_rt_get_stdin(void) {")) "the stdin glue is not in the C of each module that reads stdin (or is in one that does not)"
  let (_, shl) ← build d "sh-lean" "tests/run/StreamHandle.lean" #["--runtime", "lean"] (extra := #[live])
  let (_, shh) ← build d "sh-hpl" "tests/run/StreamHandle.lean" rt #[livehpl]
  let mut sr := #[]
  let mut sf := #[]
  for (v, b) in [("sh-lean", shl), ("sh-hpl", shh)] do
    let f := d / s!"{v}.file"
    rmrf f
    sr := sr.push (← runRaw d v b [f.toString])
    sf := sf.push (← readOpt f)
  must (noLeak sr[0]!.out == noLeak sr[1]!.out && sr[0]!.err == sr[1]!.err && sr[0]!.code == sr[1]!.code && sf[0]! == sf[1]! && hasLn sr[1]!.text "leak 0") s!"tests/run/StreamHandle.lean's bytes, file or live blocks under --runtime leaner are not Lean's\n{sr[0]!.text}\n---\n{sr[1]!.text}"
  return "streams of a handle (closures of its primitives) are Lean's; handles leak nothing over rounds, also with --split 3; two modules that both reach the handles link once, each with the stdin glue"

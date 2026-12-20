import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def entry (hc pre : String) : String := " ".intercalate ((lns hc).filter (·.startsWith pre))

def countOps (d : FilePath) (t : String) : IO Bool := grepQ d "_box\\(|_unbox\\(|lean_inc|(lean|hpl)_dec" t

def field2 (t pre : String) : List String := ((lns t).filter (·.startsWith pre)).map fun l => ((l.splitOn " ").getD 1 "")

def callsEnsured (d : FilePath) (hc tramp fn pre x : String) : IO Bool := do
  if ← grepQ d s!"{tramp}.* hpl_r = hpl_l_{fn}___hpl_u\\({pre}hpl_ensure_exclusive\\(hpl_a\\)\\);" hc then return true
  let some sym := (lns hc).findSome? (fun l => ((l.splitOn s!" hpl_r = hpl_l_{fn}__")[1]?).bind (·.splitOn "(" |>.head?)) | return false
  unless ← grepQ d s!"{tramp}.* hpl_r = hpl_l_{fn}__{sym}\\({pre}hpl_a\\);" hc do return false
  grepQ d s!"^LEAN_EXPORT hpl_s[0-9]+ hpl_l_{fn}__{sym}\\(.*\\) \\\{ {x} = hpl_ensure_exclusive\\({x}\\); return hpl_l_{fn}__{sym}___hpl_u\\(.*\\); \\}$" hc

@[expect script "{dir}", msg "^ok: Callback: "]
def main (args : List String) : IO UInt32 := finish "Callback" do
  let d ← fresh args.head!
  let hpl := ".lake/build/bin/leaner"
  let hdr := d / "callback.h"
  discard <| ok (← exec hpl #["--c-header", hdr.toString, "tests/ffi/Callback.lean"]) "leaner --c-header tests/ffi/Callback.lean"
  discard <| ok (← exec "leanc" #["-O3", "-c", s!"-I{d}", "tests/ffi/callback.c", "-o", (d / "cb.o").toString]) "leanc callback.c"
  discard <| ok (← exec "leanc" #["-c", "tests/shared/annot_stub.c", "-o", (d / "annot_stub.o").toString]) "leanc annot_stub.c"
  discard <| ok (← exec "leanc" #["-c", "tests/Harness/live.c", "-o", (d / "live.o").toString]) "leanc live.c"
  let lib := (← exec "lean" #["--print-prefix"]).out.trimAscii.toString ++ "/lib/lean/libmimalloc_paranoid.a"
  let objs := #[d / "live.o", d / "cb.o", d / "annot_stub.o"]
  let rc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, "tests/ffi/Callback.lean"]) "lean -c Callback"
  linkOk (#[← cc rc] ++ objs) (d / "ref") #[lib, "-lpthread"]
  let decls := ["audio", "fill", "mix", "grow", "decay", "synth", "lsynth"]
  let h ← hplOk d "hpl" "tests/ffi/Callback.lean" ((decls.flatMap fun x => ["--decl", x]).toArray ++ #["--runtime", "lean", "-Z", "allow-boxed"])
  linkOk (#[← cc h.c] ++ objs) (d / "hplbin") #[lib, "-lpthread"]
  let raw ← IO.FS.readFile h.c
  let hc := joinFns raw
  emittedOnce "Callback" raw decls
  let ref ← runRaw d "refr" (d / "ref")
  let hr ← runRaw d "hplr" (d / "hplbin")
  must (ref.code == hr.code && ref.out == hr.out) s!"Callback: outputs differ\n{ref.text}\n---\n{hr.text}"
  must (stripLive ref.etext == stripLive hr.etext) s!"Callback: stderr differs\n{ref.etext}\n---\n{hr.etext}"
  let synth := entry hc "int synth_cb("
  must (hasLn hr.text "lib-ports false [true, true, true, true, false] 19003" && hasLn hr.text "ports 1001120" && hasLn hr.etext "port-allocs 0" && has synth "atomic_load_explicit(&hpl_c->p_gain, memory_order_acquire)" && !(← countOps d synth)) s!"Callback: synth_cb's ports\n{synth}\n{hr.text}{hr.etext}"
  must ((← grepQ d "^int decay_cb\\(.* hpl_r = (hpl_)?l_decay(__[0-9a-f]+)?(___hpl_u)?\\(.* if \\(lean_sarray_capacity\\(hpl_o\\) < hpl_cap\\)" hc) && hasLn hr.text "decay 5001010 5 1.250000") "Callback: decay_cb lets a new result array shrink the buffer's capacity"
  must (hasLn hr.etext "rt-allocs 0" && (← grepQ d "^rt-allocs [1-9]" ref.etext)) s!"Callback: the audio thread allocated in hpl's build (or the counter is dead)\n{hr.etext}\n{ref.etext}"
  must ((← callsEnsured d hc "^int audio_cb\\(void\\* hpl_cb, float gain, float\\* out, size_t out_len\\) \\{" "audio" "hpl_c->state, gain, " "x_2") && !(← countOps d (entry hc "int audio_cb("))) "Callback: audio_cb converts or counts"
  let pr ← exec hpl #["tests/ffi/Callback.lean", "-o", (d / "prof.c").toString, "--runtime", "lean", "--profile", "-Z", "allow-boxed", "--decl", "audio", "--decl", "fill", "--decl", "mix", "--decl", "grow"]
  must (pr.code == 0) s!"Callback: leaner --profile refuses\n{pr.out}{pr.err}"
  let po ← cc (d / "prof.c") #["-DHPL_PROFILE_WRAP"]
  linkOk #[po, d / "cb.o", d / "annot_stub.o"] (d / "prof") #["-lpthread", "-Wl,--wrap=lean_alloc_small_object_core", "-Wl,--wrap=lean_alloc_object"]
  let pf := d / "prof.jsonl"
  let prr ← runRaw d "prof" (d / "prof") [] #[("HPL_PROFILE", some pf.toString)]
  must (prr.out == ref.out) "Callback: the profile build changes the output"
  let py := "import json, sys\nrecs = [json.loads(l) for l in open(sys.argv[1])]\ncb = [r for r in recs if r[\"fn\"].split(\".\")[0] in (\"audio\", \"fill\")]\nbad = [r for r in cb if r[\"event\"] not in (\"call\", \"unique\", \"in-bounds\")]\nassert not bad, bad\ncalls = sum(r[\"count\"] for r in cb if r[\"site\"] == \"audio._hpl#0\")\nwrites = sum(r[\"count\"] for r in cb if r[\"event\"] == \"unique\")\nout = sum(r[\"count\"] for r in recs if r[\"site\"] == \"outside-hpl\")\nassert calls == 1000000 and writes == 0 and out < 100000, (calls, writes, out)\nprint(\"%d calls, %d exclusivity tests, 0 allocations and 0 count operations inside the callback; %d allocations outside hpl in the whole run\" % (calls, writes, out))\n"
  IO.FS.writeFile (d / "prof.py") py
  let pyr ← exec "python3" #["-I", (d / "prof.py").toString, pf.toString]
  must (pyr.code == 0) s!"Callback: --profile shows allocations or counts inside the callback\n{pyr.out}{pyr.err}"
  must (hasLn hr.text "lib-new true false" && field2 hr.text "lib-none " == field2 hr.text "lib-freed " && hasLn hr.etext "rt-allocs lib 0" && (← grepQ d "^rt-allocs lib [1-9]" ref.etext)) s!"Callback: library-shaped entries (zeros, _new, allocations)\n{hr.text}{hr.etext}"
  let hh ← IO.FS.readFile hdr
  must ((← grepQ d "^void ray_cb\\(void\\* hpl_l0, unsigned int hpl_l1\\) \\{.*size_t out_len = \\(size_t\\)hpl_l1 \\* 2;" hc) && (← callsEnsured d hc "^void ray_cb\\(void\\* hpl_l0, unsigned int hpl_l1\\) \\{" "ray" "hpl_c->state, " "x_1") && !(← countOps d (entry hc "void ray_cb(" ++ " " ++ entry hc "void ma_cb(")) && (← grepQ d "^uint64_t run_ray\\(hpl_fn_[0-9a-f]+ cb, uint64_t iters\\);$" hh) && (← grepQ d "^hpl_fn_[0-9a-f]+ ray_cb_fn\\(void\\);$" hh)) "Callback: library-shaped entry converts or counts, or the function pointer is untyped"
  return s!"pthreads call @[c_callback] entries (state, in-place buffer, plain, allocating, a new result array keeps the capacity, ports, library-shaped through typed function pointers); {(pyr.out.trimAscii.toString)}"

import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FileIOStd: "]
def main (args : List String) : IO UInt32 := finish "FileIOStd" do
  let d ← fresh args.head!
  let rt := #["--runtime", "leaner", "-Z", "allow-rt", "--root", "hpl_rt_live_blocks"]
  let live ← cc "tests/Harness/live.c" #[] (some (d / "live.o"))
  let livehpl ← cc "tests/Harness/live.c" #["-DHPL_RUNTIME_HPL"] (some (d / "livehpl.o"))
  let (_, ssl) ← build d "ss-lean" "tests/run/StdStreams.lean" #["--runtime", "lean"] (extra := #[live])
  let mut ssb := #[("ss-lean", ssl)]
  for t in ["1", "4"] do
    let (h, b) ← build d s!"ss-t{t}" "tests/run/StdStreams.lean" (rt ++ #["--threads", t, "--explain"]) #[livehpl]
    must (!(has h.text "sym=lean_get_s")) s!"the standard streams are rt records under --runtime leaner\n{h.text}"
    must (hasLine h.text fun l => l.startsWith "closure\tIO.println" && has l "\tHplRt.Console.fdStream." && has l "\tguarded\t") s!"IO.println does not call the default stream's putStr directly under a guard\n{h.text}"
    ssb := ssb.push (s!"ss-t{t}", b)
  ssb := ssb.push ("ss-split", ← splitBld d "ss" "tests/run/StdStreams.lean" rt #[livehpl])
  let sin := d / "ss.in"
  IO.FS.writeFile sin "first line\nABCDEfg rest\nl3\nl4 with more\n\nlast no newline"
  let mut ssr : List (String × String × Raw) := []
  for (v, b) in ssb do
    ssr := ssr ++ [(v, "pipe", ← runPipe d s!"{v}.pipe" b sin), (v, "file", ← runRaw d s!"{v}.file" b [] #[] sin.toString)]
  let get (v i : String) : Raw := (ssr.find? fun (a, b, _) => a == v && b == i).get!.2.2
  must (hasLn (get "ss-lean" "pipe").text "task to stdout" && hasLn (get "ss-lean" "file").text "lines 5 bytes 40" && (get "ss-lean" "file").code == 0) s!"tests/run/StdStreams.lean under Lean's runtime does not print what the test reads\n{(get "ss-lean" "file").text}"
  for v in ["ss-t1", "ss-t4", "ss-split"] do
    for i in ["pipe", "file"] do
      let a := get "ss-lean" i
      let b := get v i
      must (noLeak a.out == noLeak b.out && a.err == b.err && a.code == b.code && hasLn b.text "leak 0") s!"tests/run/StdStreams.lean ({v}, stdin from a {i}): bytes or live blocks are not Lean's\n{a.text}\n---\n{b.text}"
  let (_, msl) ← build d "ms-lean" "tests/run/ManyStreams.lean" #["--runtime", "lean"]
  let (msx, msh) ← build d "ms-hpl" "tests/run/ManyStreams.lean" (rt ++ #["--explain"])
  must (hasLine msx.text fun l => l.startsWith "closure\tIO.println" && has l "\tHplRt.Console.fdStream." && has l "\tguarded\t") s!"ManyStreams: IO.println does not call the default stream's putStr directly under a guard beside ten user streams\n{msx.text}"
  sameRaw (← runRaw d "ms-lean" msl) (← runRaw d "ms-hpl" msh) "tests/run/ManyStreams.lean (ten IO.FS.Stream values beside the standard streams) is not Lean's under --runtime leaner"
  let (_, tfl) ← build d "tf-lean" "tests/run/TempFiles.lean" #["--runtime", "lean"]
  let (tfh, tfb) ← build d "tf-hpl" "tests/run/TempFiles.lean" (rt ++ #["--explain"])
  must (!(hasLine tfh.text fun l => has l "sym=lean_io_create_temp" || has l "sym=lean_io_hard_link" || has l "sym=lean_chmod")) s!"temporary files, hard links or access rights are rt records under --runtime leaner\n{tfh.text}"
  let tmp := d / "tftmp"
  rmrf tmp
  IO.FS.createDirAll tmp
  let t := tmp.toString
  let variants : List (String × List String × Array (String × Option String)) :=
    [("a", [], #[("TMPDIR", some t)]), ("b", [], #[("TMPDIR", some (t ++ "/"))]), ("h", [], #[("TMPDIR", some (t ++ "//"))]), ("c", [], #[("TMPDIR", none), ("TMP", some t)]), ("e", ["errors"], #[("TMPDIR", some "")]), ("g", ["errors"], #[("TMPDIR", some "/")])]
  let mut tr : List (String × String × Raw) := []
  for (v, b) in [("tf-lean", tfl), ("tf-hpl", tfb)] do
    for (x, a, e) in variants do
      tr := tr ++ [(v, x, ← runMerged d s!"{v}.{x}" b a e)]
  let tget (v x : String) : Raw := (tr.find? fun (a, b, _) => a == v && b == x).get!.2.2
  let modes (r : Raw) : IO (List String) := do
    let mut ms := []
    for l in lns (lat r.out) do
      if l.startsWith "path:" then
        let p := (l.drop 5).toString
        let s ← exec "stat" #["-c", "%a %F", p]
        ms := ms ++ [s.out.trimAscii.toString]
        rmrf p
    return ms
  for x in ["a", "b", "c", "h"] do
    let l := tget "tf-lean" x
    let h := tget "tf-hpl" x
    let lm ← modes l
    let hm' ← modes h
    must (lm == hm' && l.code == h.code && (lns (lat l.out)).filter (!·.startsWith "path:") == (lns (lat h.out)).filter (!·.startsWith "path:")) s!"tests/run/TempFiles.lean ({x}) is not Lean's under --runtime leaner\n{lat l.out}\n---\n{lat h.out}"
    if x == "a" then
      must (hasLn (lat l.out) "distinct 40 true" && lm.contains "600 regular empty file" && lm.contains "700 directory") s!"tests/run/TempFiles.lean under Lean's runtime does not print what the test reads\n{lm}\n{lat l.out}"
  for x in ["e", "g"] do
    sameRaw (tget "tf-lean" x) (tget "tf-hpl" x) s!"tests/run/TempFiles.lean ({x}) is not Lean's under --runtime leaner"
  let mr ← runMerged d "tf-hpl.f" tfb ["errors"] #[("TMPDIR", some (d / "tfmissing").toString)]
  must (mr.code == 0 && hasLine (lat mr.out) (·.startsWith "createTempFile: error no such file or directory")) s!"createTempFile in a missing TMPDIR is not an error under --runtime leaner\n{lat mr.out}"
  must ((← tmp.readDir).isEmpty) "tests/run/TempFiles.lean left files behind"
  let sc ← exec "bash" #["-c", "command -v script"]
  let mut tty := "the terminal's buffering (tests/run/TtyLines.lean) not checked: no script(1)"
  if sc.code == 0 then
    let (_, tl) ← build d "tty-lean" "tests/run/TtyLines.lean" #["--runtime", "lean"]
    let (_, th) ← build d "tty-hpl" "tests/run/TtyLines.lean" rt
    let mut tout := #[]
    for (v, b) in [("tty-lean", tl), ("tty-hpl", th)] do
      let o := d / s!"{v}.out"
      discard <| exec "bash" #["-c", "o=$1; b=$2; { for i in $(seq 100); do grep -aq 'prompt> ' \"$o\" 2> /dev/null && break; sleep 0.1; done; printf 'answer\\n'; } | timeout 120 script -qec \"stty -echo; $b\" /dev/null > \"$o\" 2>&1; echo \"rc=$?\" >> \"$o\"", "bash", o.toString, b.toString]
      tout := tout.push (← IO.FS.readBinFile o)
    must (has (lat tout[0]!) "prompt> [read answer]done") s!"tests/run/TtyLines.lean under Lean's runtime does not print what the test reads\n{lat tout[0]!}"
    must (tout[0]! == tout[1]!) s!"tests/run/TtyLines.lean's bytes on the terminal are not Lean's under --runtime leaner\n{lat tout[0]!}\n---\n{lat tout[1]!}"
    tty := "a terminal's handle and stdout are buffered as stdio buffers them"
  return s!"stdin and the current streams (setStdin/setStdout/setStderr, per thread) are Lean's at --threads 1 and 4 and with --split 3, from a pipe and a file, and beside ten other IO.FS.Stream values; temporary files and directories, hard links and access rights are Lean's; {tty}"

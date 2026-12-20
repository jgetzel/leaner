import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FileIO: "]
def main (args : List String) : IO UInt32 := finish "FileIO" do
  let d ← fresh args.head!
  let cwd ← IO.currentDir
  let rt := #["--runtime", "leaner", "-Z", "allow-rt"]
  let scratch := d / "scratch"
  let (_, fl) ← build d "lean" "tests/run/FileIO.lean" #["--runtime", "lean"]
  let (fh, fb) ← build d "hpl" "tests/run/FileIO.lean" (rt ++ #["--explain"])
  let mut outs := #[]
  for (v, b) in [("lean", fl), ("hpl", fb)] do
    rmrf scratch
    outs := outs.push (← runRaw d v b [scratch.toString] #[("FILEIO_TEST_VAR", some "hello")])
  sameRaw outs[0]! outs[1]! "FileIO: --runtime lean and --runtime leaner"
  let ht := outs[1]!.text
  must (outs[1]!.code == 0 && hasLine ht (·.startsWith "big: 10485760 true") && hasLn ht "missing: error no such file or directory (error code: 2)") s!"the program did not run to its end with the 10 MB file and the missing-file error\n{ht}"
  must (hasLine fh.text fun l => l.startsWith "rt n=" && has l " io=0 ") s!"rt records of the io area left under --runtime leaner\n{fh.text}"
  let n := ((lns fh.text).findSome? fun l => if l.startsWith "rt n=" then ((l.drop 5).takeWhile Char.isDigit).toString.toNat? else none).getD 1000
  must (n ≤ 7) s!"tests/run/FileIO.lean takes {n} symbols from Lean's runtime under --runtime leaner, pinned 7"
  let (_, xl) ← build d "xl" "tests/run/FileIOExit.lean" #["--runtime", "lean"]
  let (_, xh) ← build d "xh" "tests/run/FileIOExit.lean" rt
  let xs ← splitBld d "xs" "tests/run/FileIOExit.lean" rt
  for m in ["return", "exit", "force"] do
    let mut res : List (String × Option ByteArray × Nat) := []
    for (v, b) in [("xl", xl), ("xh", xh), ("xs", xs)] do
      if v == "xs" && m == "force" then continue
      let f := d / s!"{v}.{m}.file"
      rmrf f
      let r ← exec b.toString #[f.toString, m]
      res := res ++ [(v, ← readOpt f, r.code)]
    let l := res.lookup "xl" |>.get!
    for (v, c) in res do
      if v != "xl" then
        must (c == l) s!"the bytes an open handle holds at the end of the program (mode {m}) differ between the runtimes ({v})"
  let ex := (← readOpt (d / "xh.exit.file")).map lat |>.getD ""
  let fo := (← readOpt (d / "xh.force.file")).map lat |>.getD ""
  must (has ex "pending bytes" && !(has fo "pending bytes")) "exit did not write the open handle or forceExit did"
  let plat := d / "plat"
  IO.FS.createDirAll plat
  for f in ["hpl_plat.h", "linux.c"] do cp s!"runtime/platform/{f}" plat.toString
  for f in ["mimalloc-prim.c", "mimalloc-glue.c"] do cp s!"runtime/platform/{f}" plat.toString
  cp "runtime/platform/linux.c" (plat / "noio.c").toString
  IO.FS.writeFile (plat / "noio.desc") "platform noio\ngroups console args pages clock\n"
  let penv : Array (String × Option String) := #[("LEANER_PLATFORM_DIR", some (cwd / plat).toString)]
  let ck ← hplOk d "clock" "tests/run/PlatClock.lean" (rt ++ #["--platform", "noio"]) penv
  linkOk #[← cc ck.c] (d / "clock")
  let cr ← ok (← exec (d / "clock").toString #[]) "clock"
  must (cr.out.trimAscii.toString == "clock: true true") "the clock-only program did not run on a platform without files"
  let hc ← IO.FS.readFile fh.c
  let cc' ← IO.FS.readFile ck.c
  must (has hc "lean_external_class hpl_rt_h_class = " && !(has cc' "lean_external_class hpl_rt_h_class = " || has cc' "void hpl_rt_h_flush_all(void) {")) "the handles' glue (RtGlue, group handle of Rt.entries) is missing from a program with files or present in one without"
  let nf ← hpl d "nofiles" "tests/run/FileIO.lean" (rt ++ #["--platform", "noio"]) penv
  must (nf.code != 0 && !(← nf.c.pathExists) && hasLine nf.text fun l => l.startsWith "leaner: --runtime leaner: main" && has l " of the group files, which the platform noio lacks") s!"a program that uses files was not refused on a platform without the files group (or the error does not name the group)\n{nf.text}"
  let pr ← hpl d "proc" "tests/run/NoProc.lean" rt
  must (pr.code != 0 && has pr.text "lean_io_process_spawn" && has pr.text "no provider" && !(← pr.c.pathExists)) s!"IO.Process.output was not refused in --runtime leaner\n{pr.text}"
  return "--runtime leaner reads, writes, appends, rewinds, truncates, lists, renames and removes files like Lean's runtime (stdout, stderr and exit code equal, 10 MB file, errors), no io record left; the bytes an open handle holds at exit are Lean's, also with --split 3; a missing group is a compile error naming it; processes are refused"

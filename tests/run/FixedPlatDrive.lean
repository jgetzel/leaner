import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FixedPlat: "]
def main (args : List String) : IO UInt32 := finish "FixedPlat" do
  let d ← fresh args.head!
  let f := "tests/run/FixedPlat.lean"
  let (_, lean) ← build d "lean" f #["--runtime", "lean"]
  let (fh, fx) ← build d "fx" f #["--runtime", "leaner", "--platform", "fixed", "-Z", "allow-rt", "--explain"]
  must (hasLn fh.text "tests/run/FixedPlat.lean:1 rt-start tests.run.FixedPlat platform=fixed groups=console,args,arena,clock main=true stack=- threads=- forks=false abort-on-panic=false allocator=hpl") "no rt-start record of platform fixed with groups console,args,arena,clock and allocator hpl by default"
  let smallO ← cc fh.c #["-DHPL_FIXED_ARENA_BYTES=33554432"] (some (d / "small.o"))
  linkOk #[smallO] (d / "small")
  for al in ["mimalloc", "leaner"] do
    let h ← hplOk d s!"fx-{al}" f #["--runtime", "leaner", "--platform", "fixed", "-Z", "allow-rt", "--allocator", al]
    let o ← cc h.c #["-DHPL_FIXED_ARENA_BYTES=33554432"] (some (d / s!"small-{al}.o"))
    linkOk #[o] (d / s!"small-{al}")
  let smalls := ["small", "small-mimalloc", "small-hpl"]
  let mut res : Array (String × R) := #[]
  for (m, a) in [("work", []), ("oom", ["oom"]), ("churn", ["churn"])] do
    for (v, b) in [("lean", lean), ("fx", fx)] ++ smalls.map fun (v : String) => (v, d / v) do
      res := res.push (s!"{v}.{m}", ← run b a)
  let get : String → R := fun k => (res.find? (·.1 == k)).get!.2
  for v in "fx" :: smalls do
    same (get "lean.work") (get s!"{v}.work") s!"platform fixed ({v}) differs from --runtime lean"
    same (get "lean.churn") (get s!"{v}.churn") s!"churn on platform fixed ({v}) differs from --runtime lean"
  must ((get "lean.oom").out == (get "fx.oom").out && (get "lean.oom").code == (get "fx.oom").code) "the 1 GiB block does not hold the oom program"
  for v in smalls do
    let so := get s!"{v}.oom"
    must (so.code == 1 && !has so.out "unreachable" && hasLn so.err "INTERNAL PANIC: out of memory") s!"out of memory in the block ({v}) is not the internal panic (exit 1, INTERNAL PANIC: out of memory)\n{so.out}{so.err}"
  let (_, sys) ← strace d "all" "all" fx
  let ls := sysLines sys
  let isMap := fun (l : String) => l.startsWith "mmap(NULL, 1073741824, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE"
  let after := ls.dropWhile (!isMap ·)
  must ((ls.filter (has · "MAP_NORESERVE")).length == 1 && !after.isEmpty && (after.drop 1).all fun l => l.isEmpty || l.startsWith "write(" || l.startsWith "clock_gettime(" || l.startsWith "exit_group(" || l.startsWith "+++ exited") s!"the program made a system call other than write, clock_gettime and exit_group after its one mapping\n{"\n".intercalate after}"
  let (_, ptl) ← build d "pt-lean" "tests/run/PlatTests.lean" #["--runtime", "lean"]
  let (pth, ptf) ← build d "pt-fx" "tests/run/PlatTests.lean" #["--runtime", "leaner", "--platform", "fixed", "--explain"]
  must (hasLine pth.text (·.startsWith "rt n=0 ")) "tests/run/PlatTests.lean has rt records under --runtime leaner"
  let a ← run ptl
  let b ← run ptf
  must (a.code == 0 && b.code == 0 && a.out == b.out) s!"System.Platform's tests are not Lean's under --runtime leaner\n{a.out}{b.out}"
  let files ← hpl d "files" "tests/run/FileIO.lean" #["--runtime", "leaner", "--platform", "fixed", "-Z", "allow-rt"]
  must (files.code != 0 && !(← files.c.pathExists) && hasLine files.text fun l => l.startsWith "leaner: --runtime leaner: main" && has l " calls HplRt.IO." && has l " (hpl_" && has l " of the group files, which the platform fixed lacks (runtime/platform/fixed.desc)") s!"a program that uses files was not refused before its C, naming the function and the group files\n{files.text}"
  return "platform fixed (console, args, arena, clock) prints Lean's bytes, maps its one block once and then only writes, reads the clock and exits; a 32 MiB block holds churn's 200 large arrays one at a time under both allocators; out of memory in the block is the internal panic (exit 1); a program that uses files is refused before its C, naming the function and the group"

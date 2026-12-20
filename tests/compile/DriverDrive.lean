import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def noLean : IO (Array (String × Option String)) := do
  let dirs ← ((← IO.getEnv "PATH").getD "").splitOn ":" |>.filterM fun d => return !(← (FilePath.mk d / "lean").pathExists)
  return #[("PATH", some (":".intercalate dirs)), ("LEAN_SYSROOT", none)]

@[expect script "{dir}", msg "^ok: Driver: "]
def main (args : List String) : IO UInt32 := finish "Driver" do
  let d ← fresh args.head!
  let env ← noLean
  let h ← hplBin #["--help"] env
  must (h.code == 0 && has h.out "usage: leaner FILE.lean") s!"leaner --help without lean on PATH exited {h.code}\n{h.both}"
  let c ← hplBin #["-T", "help"] env
  must (c.code == 0 && has c.out "usage: leaner FILE.lean -T oracle") s!"leaner -T help without lean on PATH exited {c.code}\n{c.both}"
  let b ← hplBin #["--bogus-flag"] env
  must (b.code == 2 && has b.err "leaner: --bogus-flag: no such option") s!"leaner --bogus-flag without lean on PATH exited {b.code}\n{b.both}"
  let n ← hplBin #[] env
  must (n.code == 2 && has n.err "leaner: one FILE.lean") s!"hpl with no arguments and no lean on PATH exited {n.code}\n{n.both}"
  let m ← hplBin #["tests/compile/BigNat.lean", "-T", "oracle"] env
  must (m.code == 1 && has m.err "leaner: no lean on PATH") s!"leaner -T oracle without lean on PATH exited {m.code}\n{m.both}"
  let tr := d / "empty.trace"
  IO.FS.writeFile tr ""
  let t ← hplBin #["trace-export", tr.toString] env
  must (!has t.both "lean") s!"leaner trace-export looked for lean\n{t.both}"
  let (_, sys) ← strace d "help" "openat" (← IO.FS.realPath ".lake/build/bin/leaner") ["--help"]
  must (!has sys ".olean") s!"leaner --help opened an .olean\n{sys}"
  let src := "tests/compile/BigNat.lean"
  let plain ← okTail (← hplBin #[src, "--explain", "-o", (d / "plain.c").toString]) "hpl"
  let again ← okTail (← hplBin #[src, "--explain", "-o", (d / "retry.c").toString, "-T", "driver=retry"]) "leaner -T driver=retry"
  must ((← IO.FS.readBinFile (d / "plain.c")) == (← IO.FS.readBinFile (d / "retry.c"))) "a retried compile wrote other C"
  let a := lns plain.err
  let b := lns again.err
  let k := b.length - a.length
  must (k > 0 && b == a.take k ++ a.take k ++ a.drop k)
    s!"a retried compile did not replay the outs of its first run before its own\n--- plain\n{plain.err}\n--- retried\n{again.err}"
  return "--help, --bogus-flag, no arguments and -T help run with no lean on PATH, -T oracle asks for lean, --help opens no .olean; a forced retry writes the same C and replays its first run's outs"

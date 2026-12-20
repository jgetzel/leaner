import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Harness.Checks
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)
open Harness.Checks

def check (top : FilePath) : IO String := do
  let d ← workDir top
  let (rc, rtOut, rtErr) ← R.parts <$> exec "runtime/leanrt/leanrt.sh" #["--dir"]
  unless rc == 0 do fail s!"runtime/leanrt/leanrt.sh failed\n{tailOf rtErr}"
  let rt := rtOut.trimAscii.toString
  let src ← stageSrc d "tests/compile/RtInit.lean"
  discard <| runOk "hpl RtInit" hplExe #[src, "--runtime", "lean", "-o", (d / "RtInit.c").toString]
  leanc "cc" #["--plain", "-O3", "-c", (d / "RtInit.c").toString, "-o", (d / "lrt.o").toString]
  leanc "link toolchain" #["--toolchain-rt", (d / "lrt.o").toString, "-o", (d / "lrt-tc").toString]
  leanc "link leanrt" #[(d / "lrt.o").toString, "-o", (d / "lrt").toString, s!"-L{rt}"]
  let (_, a) ← R.merged <$> exec (d / "lrt-tc").toString #[]
  let (_, b) ← R.merged <$> exec (d / "lrt").toString #[]
  unless a == b do fail s!"outputs differ with {rt}"
  let sz (n : String) : IO Nat := do return (← (d / n).metadata).byteSize.toNat
  let (s1, s2) := (← sz "lrt", ← sz "lrt-tc")
  unless s1 + 250000 < s2 do fail s!"{s1} bytes with {rt}, {s2} without"
  IO.println "ok: Leanrt: a program linked with runtime/leanrt/leanrt.sh's libleanrt/libuv prints the same and is over 250 kB smaller"
  discard <| runOk "hpl RtMsg" hplExe #["tests/run/RtMsg.lean", "--runtime", "lean", "-o", (d / "msg.c").toString]
  leanc "cc msg" #["--plain", "-O3", "-c", (d / "msg.c").toString, "-o", (d / "msg.o").toString]
  leanc "link msg-tc" #["--toolchain-rt", (d / "msg.o").toString, "-o", (d / "msg-tc").toString]
  leanc "link msg" #[(d / "msg.o").toString, "-o", (d / "msg").toString, s!"-L{rt}", s!"-Wl,-Map={(d / "msg.map").toString}"]
  let backtrace (l : String) : Bool :=
    l == "timeout: the monitored command dumped core" ||
    ((l.startsWith "/" || l.startsWith "./") && l.endsWith "]" &&
      match l.splitOn ") [0x" with
      | pre :: rest@(_ :: _) =>
        let h := ((rest.getLast!).dropEnd 1).toString
        pre.contains '(' && h.length > 0 && h.all isHex
      | _ => false)
  let mut errs : List (String × String × String) := []
  for c in ["msg-tc", "msg"] do
    for a in ["throw", "panic"] do
      let exe := (← IO.FS.realPath (d / c)).toString
      let (rc, o, e) ← R.parts <$> exec exe #[a] #[("LEAN_ABORT_ON_PANIC", some "1")]
      errs := (s!"{c}.{a}", o ++ s!"exit {rc}\n", e) :: errs
  for a in ["throw", "panic"] do
    let (_, o1, e1) := (errs.find? (·.1 == s!"msg-tc.{a}")).get!
    let (_, o2, e2) := (errs.find? (·.1 == s!"msg.{a}")).get!
    let noEnd (l : List String) : List String := if l.getLast? == some "" then l.dropLast else l
    let l1 := noEnd (e1.splitOn "\n")
    let l2 := noEnd (e2.splitOn "\n")
    unless o1 == o2 && l1.take 2 == l2.take 2 && (l1.drop 2 ++ l2.drop 2).all fun l => backtrace l do
      fail s!"RtMsg {a}: stdout, stderr or exit code differ with hpl's runtime"
  let throwE := (errs.find? (·.1 == "msg.throw")).get!.2.2
  let panicE := (errs.find? (·.1 == "msg.panic")).get!.2.2
  unless (throwE.splitOn "\n").any (· == "uncaught exception: boom") && (panicE.splitOn "\n").any (·.startsWith "PANIC at List.head!") do
    fail s!"RtMsg: the messages are not the runtime's: {throwE}{panicE}"
  if has (← IO.FS.readFile (d / "msg.map")) "libc++.a(iostream.cpp.o)" then fail "libc++'s iostream (its static initializer keeps the locale) is linked with hpl's runtime"
  return "hpl's runtime patches keep the runtime's messages (uncaught exception, panic under LEAN_ABORT_ON_PANIC) and link no iostream"

@[expect script "{dir}", msg "^ok: Leanrt: "]
def main (args : List String) : IO UInt32 := finish "Leanrt" (check args.head!)

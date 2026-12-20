import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def rtOk (t : String) : Bool :=
  hasLine t fun l => l.startsWith "rt n=" && has l " alloc=0 rc=0 " && has l " panic=0 init=0 io=0 "

def startLine (alloc stack abort : String) : String :=
  s!"tests/run/HplStart.lean:1 rt-start tests.run.HplStart platform=linux groups=console,args,pages,clock,random,files,env,threads,malloc main=true stack={stack} threads=- forks=false abort-on-panic={abort} allocator={alloc}"

def writes (dir : FilePath) (tag : String) (bin : FilePath) : IO (List String) := do
  let (_, sys) ← strace dir tag "write" bin ["a", "b"]
  return writeSizes sys

@[expect script "{dir}", msg "^ok: HplStart: "]
def main (args : List String) : IO UInt32 := finish "HplStart" do
  let d ← fresh args.head!
  let f := "tests/run/HplStart.lean"
  let rt := #["--runtime", "leaner", "-Z", "allow-rt", "--explain"]
  let (_, lean) ← build d "lean" f #["--runtime", "lean"]
  let (th, hplB) ← build d "hpl" f rt
  let (ta, abortB) ← build d "abort" f (rt ++ #["--allocator", "mimalloc", "--abort-on-panic", "--stack", "1048576"])
  let (tp, plat) ← build d "plat" f (rt ++ #["--allocator", "platform"])
  let (tq, ahpl) ← build d "ahpl" f (rt ++ #["--allocator", "leaner"])
  let (tc, closedB) ← build d "closed" f #["--runtime", "leaner", "--explain"]
  for (v, t) in [("hpl", th), ("plat", tp), ("ahpl", tq), ("closed", tc)] do
    let w := d / s!"why.{v}.txt"
    linkOk #[t.c.withExtension "o"] (d / v) #[s!"-Wl,--why-extract={w}"]
    must (← w.pathExists) s!"the link of {v} wrote no why-extract table"
    let pulled := toolchainMembers (← IO.FS.readFile w)
    must pulled.isEmpty s!"--runtime leaner ({v}) links a member of libInit, libleanrt, libc++ or libc++abi\n{"\n".intercalate pulled}"
  let lakeB := d / "closed-lake"
  let lk ← lakeLink #[tc.c.withExtension "o"] lakeB
  must (lk.code == 0) s!"leaner-cc with Lean's link flags (as Lake links) does not link the closed object\n{lk.out}{lk.err}"
  for b in [closedB, lakeB] do
    let libs ← neededLibs b
    must (libcOnly libs) s!"--runtime leaner without -Z allow-rt is not linked with libc only ({b}): {libs}"
  let mut outs : Array (String × R) := #[]
  for m in ["args", "err", "exit", "read"] do
    let a := if m == "args" then ["a", "b"] else [m]
    let l ← run lean a
    for (v, b) in [("hpl", hplB), ("plat", plat), ("ahpl", ahpl), ("closed", closedB)] do
      let r ← run b a
      same l r s!"mode {m} ({v})"
      if v == "hpl" then outs := outs.push (m, r)
  let get : String → R := fun m => (outs.find? (·.1 == m)).get!.2
  must (has (get "args").out "without newline" && (get "args").code == 3) "mode args did not exit 3 after the line without a newline"
  must ((get "err").code == 1 && (get "exit").code == 7) "the modes did not exit 1 and 7"
  must (hasLine (get "args").err (·.startsWith "PANIC at boom") && hasLine (get "err").err (· == "uncaught exception: bad thing")) "no panic line or uncaught-error line"
  let lw ← writes d "lw" lean
  let hw ← writes d "hw" hplB
  must (lw == hw) s!"stdout's writes (sizes in order) are not Lean's: {lw} vs {hw}"
  if (← exec "which" #["script"]).code == 0 then
    let tty (v : String) (b : FilePath) : IO (List String × String) := do
      let sys := d / s!"{v}.tty.sys"
      let r ← exec "script" #["-qec", s!"strace -f -e trace=write -e signal=none -o {sys} {b} a b", "/dev/null"] #[("LEAN_BACKTRACE", some "0")]
      return (writeSizes (← IO.FS.readFile sys), r.out)
    let (lt, lo) ← tty "lean" lean
    let (ht, ho) ← tty "hpl" hplB
    must (!lt.isEmpty && lt == ht && lo == ho) s!"on a terminal, stdout's writes or the bytes are not Lean's: {lt} vs {ht}"
  let (_, th2) ← strace d "thr" "clone,clone3,sigaltstack" hplB ["a", "b"]
  must (!(sysLines th2).any fun l => l.startsWith "clone(" || l.startsWith "clone3(" || l.startsWith "sigaltstack(") s!"--runtime leaner started a thread or set a signal stack\n{th2}"
  for (v, t) in [("hpl", th), ("plat", tp), ("ahpl", tq), ("closed", tc)] do
    must (rtOk t.text) s!"rt records of the allocator, the counts, start-up, panics or the console left ({v})"
  must (hasLine tp.text (· == startLine "platform" "-" "false")) "no rt-start record of --allocator platform"
  must (hasLine tq.text (· == startLine "hpl" "-" "false")) "no rt-start record of --allocator leaner"
  must (hasLine th.text (· == startLine "hpl" "-" "false")) "--runtime leaner with no --allocator is not hpl's allocator"
  let ac ← IO.FS.readFile ta.c
  must (hasLine ta.text (· == startLine "mimalloc" "1048576" "true") && hasLine ac (· == "#define HPL_STACK_SIZE 1048576") && hasLine ac (· == "#define HPL_ABORT_ON_PANIC 1")) "no rt-start record or build settings for --stack and --abort-on-panic"
  let bad ← hpl d "bad" f #["--runtime", "leaner", "-Z", "allow-rt", "--platform", "nosuch"]
  must (bad.code == 2 && has bad.text "leaner: --platform: no platform nosuch" && !(← (d / "bad.c").pathExists)) s!"--platform nosuch was not a usage error\n{bad.text}"
  let bada ← hpl d "bada" f #["--runtime", "leaner", "-Z", "allow-rt", "--allocator", "nosuch"]
  must (bada.code == 2 && has bada.text "allocator" && !(← (d / "bada.c").pathExists)) s!"--allocator nosuch was not a usage error\n{bada.text}"
  IO.FS.writeFile (d / "nogroup.c") "#define HPL_PLAT_NAME \"linux\"\n#define HPL_PLAT_HAS_CONSOLE 1\n#include \"runtime/platform/hpl_plat.h\"\nunsigned long f(void) { return hpl_plat_clock_mono_ns(); }\n"
  let ng ← exec "leanc" #["-c", (d / "nogroup.c").toString, "-I", ".", "-o", (d / "nogroup.o").toString]
  must (ng.code != 0 && has ng.err "has no group clock") s!"a call of a group the platform lacks compiled\n{ng.err}"
  let la ← run lean ["a", "b"] #[("LEAN_ABORT_ON_PANIC", some "1")]
  let ra ← run abortB ["a", "b"]
  must (la.code == 134 && ra.code == 134 && la.out == ra.out && la.err == ra.err) s!"--abort-on-panic ({ra.code}) is not LEAN_ABORT_ON_PANIC=1 ({la.code})"
  return "--runtime leaner prints Lean's bytes on both streams with Lean's exit codes under the three allocators, --abort-on-panic as LEAN_ABORT_ON_PANIC=1, stdout's writes as Lean's (also on a terminal), no thread or signal stack, no allocator/count/start-up/panic/console records, no member of libInit, libleanrt, libc++ or libc++abi in the link map, libc only without -Z allow-rt, platform and allocator errors"

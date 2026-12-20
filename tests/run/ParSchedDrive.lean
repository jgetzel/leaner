import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def qf : Array String := #["-O2", "-I.", "-DHPL_TEST_INCLUDE=\"tests/run/parsched/driver.h\"", "-DHPL_TASK_RT"]

def field (s k : String) : String :=
  match (s.splitOn s!" {k}=").getD 1 "" |>.splitOn " " with
  | v :: _ => v
  | [] => ""

def roots : Array String := #["hpl_fork", "hpl_join", "hpl_detach", "hpl_drop", "hpl_par_pool", "hpl_thr_run_job", "hpl_thr_run_work", "hpl_task_bind", "hpl_task_get", "hpl_task_map", "hpl_task_promise_new", "hpl_task_promise_release", "hpl_task_promise_resolve", "hpl_task_promise_result", "hpl_task_release", "hpl_task_spawn", "hpl_task_wait_any", "hpl_tk_alloc", "hpl_tk_dec", "hpl_tk_free", "hpl_tk_inc", "hpl_tk_mark_mt"]

def schedBuild (dir : FilePath) (lp : String) : IO Unit := do
  IO.FS.createDirAll dir
  let c := dir / "ps.c"
  let r ← exec ".lake/build/bin/leaner" (#["tests/run/ParSched.lean", "-o", c.toString, "--runtime", "lean", "--strict", "-Z", "enable=par-rt", "-Z", "enable=task-rt"] ++ roots.flatMap (#["--root", ·])) #[("LEAN_PATH", some lp)]
  must (r.code == 0) s!"ParSched: hpl refused tests/run/ParSched.lean\n{r.out}{r.err}"
  let t ← IO.FS.readFile c
  must ((lns t).any (·.startsWith "static void hpl_thr_run_work(void) {") && (lns t).any (·.startsWith "static inline size_t hpl_drop(size_t j) {") && (lns t).any (·.startsWith "static inline lean_object* hpl_task_spawn(")) s!"ParSched: {c} has no scheduler, no hpl_drop or no hpl_task_spawn (HplRt not found?)"
  linkOk #[← cc c (qf ++ #["-O2", "-DHPL_THR_SCHED"]) (some (dir / "ps.o"))] (dir / "ps") #["-lpthread"]

def mutants : List (String × String × String) := [
  ("claim-outside-lock",
    "  let p ← pool\n  let _ ← lock p\n  if (← load s) == queued then\n    let _ ← unlink p j\n    let _ ← store s running",
    "  let p ← pool\n  let q := (← load s) == queued\n  let _ ← lock p\n  if q then\n    let _ ← unlink p j\n    let _ ← store s running"),
  ("done-before-result",
    "  let _ ← runOnce j\n  finish j\n",
    "  let _ ← finish j\n  runOnce j\n"),
  ("finish-unpark-dropped",
    "  if ← cas s running done then thrUnpark s\n",
    "  if ← cas s running done then return 0\n"),
  ("unlock-unpark-dropped",
    "  let _ ← store l 0\n  thrUnpark l\n",
    "  store l 0\n"),
  ("wake-unpark-dropped",
    "    let _ ← unlock p\n    thrUnpark (p + pWake)\n",
    "    unlock p\n"),
  ("task-release-no-unlink",
    "      let _ ← unlink p (t + Tk.job)\n      liveEndLocked p\n",
    "      liveEndLocked p\n"),
  ("task-value-first",
    "  let _ ← store (t + Tk.deps) 0\n  let _ ← store (t + Tk.imp) 0\n  let _ ← store (t + Tk.job + oState) done\n  let _ ← store (t + Tk.value) v\n",
    "  let _ ← store (t + Tk.value) v\n  let _ ← store (t + Tk.deps) 0\n  let _ ← store (t + Tk.imp) 0\n  let _ ← store (t + Tk.job + oState) done\n")]

def plant (src dst name : String) : IO Unit := do
  let some (_, a, b) := mutants.find? (·.1 == name) | fail s!"ParSched: no mutant {name}"
  let t ← IO.FS.readFile src
  let n := (t.splitOn a).length - 1
  unless n == 1 do fail s!"ParSched: mutant {name}: its text occurs {n} times in {src}, want 1"
  IO.FS.writeFile dst (t.replace a b)

def mutant (d : FilePath) (mi : String × String) (seeds : Nat) : IO String := do
  let (m, okp) := mi
  let M := d / "mut" / m
  let f := if m.startsWith "task-" then "Task" else "Par"
  IO.FS.createDirAll (M / "src" / "HplRt")
  IO.FS.createDirAll (M / "lib" / "HplRt")
  let lib := ".lake/build/lib/lean"
  discard <| ok (← exec "bash" #["-c", s!"cp -f {lib}/HplRt.olean* {M}/lib/ && cp -f {lib}/HplRt/*.olean* {M}/lib/HplRt/"]) "cp oleans"
  plant s!"runtime/HplRt/{f}.lean" (M / "src" / "HplRt" / s!"{f}.lean").toString m
  let cwd ← IO.currentDir
  let base := (cwd / lib).toString
  discard <| ok (← exec "lean" #["-R", (M / "src").toString, "-o", (M / "lib" / "HplRt" / s!"{f}.olean").toString, (M / "src" / "HplRt" / s!"{f}.lean").toString] #[("LEAN_PATH", some base)]) s!"lean mutant {m}"
  schedBuild M s!"{M / "lib"}:{base}"
  must ((← IO.FS.readFile (M / "ps.c")) != (← IO.FS.readFile (d / "ps.c"))) s!"ParSched: mutant {m}: its C equals the scheduler's (the copy of HplRt was not read)"
  let r ← runRaw M "seeds" (M / "ps") [] #[("HPL_SCHED_SEEDS", some s!"1 {seeds}"), ("HPL_SCHED_ALL", some "1")]
  must (r.code != 0) s!"ParSched: mutant {m} survived {seeds} seeds"
  let ls := (lns r.text).filter (· != "")
  let ms := ls.getLast!
  let ids := field ms "ids"
  let idk := (ids.splitOn ",").map fun x => (x.splitOn ":").head!
  must (ls.any (·.startsWith "parsched FAIL seed=") && hasLine r.text (·.startsWith "step 0 t0 ") && !ids.isEmpty && (← idk.allM fun i => grepQ d s!"^({okp})$" i)) s!"ParSched: mutant {m} not caught by its checks ({okp}): {ms}"
  return s!"{m}={field ms "failures"}/{seeds}"

@[expect script "{dir}", msg "^ok: ParSched: "]
def main (args : List String) : IO UInt32 := finish "ParSched" do
  let d ← fresh args.head!
  let seeds := 4000
  let b ← exec "lake" #["-q", "build", "HplRt", "LeanerPar"]
  must (b.code == 0) s!"lake build\n{b.out}{b.err}"
  let cwd ← IO.currentDir
  let base := (cwd / ".lake/build/lib/lean").toString
  schedBuild d base
  let t0 ← IO.monoMsNow
  let r ← runRaw d "seeds" (d / "ps") [] #[("HPL_SCHED_SEEDS", some s!"1 {seeds}")]
  must (r.code == 0) s!"ParSched: a seed failed\n{(r.text.take 20000)}"
  let secs := ((← IO.monoMsNow) - t0) / 1000
  let sum := ((lns r.text).filter (· != "")).getLast!
  must (← grepQ d s!"^parsched ok seeds={seeds} .* limits=1:[1-9][0-9]*,2:[1-9][0-9]*,3:[1-9][0-9]*,4:[1-9][0-9]* stays=0:[1-9][0-9]*,1:[1-9][0-9]* drop_detached=queued:[1-9][0-9]*,running:[1-9][0-9]*,done:[1-9][0-9]* drop_dedicated=running:[1-9][0-9]*,done:[1-9][0-9]*$" sum) s!"ParSched: a thread limit, a stays mode or a drop outcome no seed reached: {sum}"
  for sd in [3, 1234] do
    let e : Array (String × Option String) := #[("HPL_SCHED_SEEDS", some s!"{sd} 1"), ("HPL_SCHED_TRACE", some "1")]
    let a ← runRaw d s!"tr{sd}a" (d / "ps") [] e
    let b ← runRaw d s!"tr{sd}b" (d / "ps") [] e
    must (a.out == b.out && hasLine a.text (·.startsWith "step 0 t0 ")) s!"ParSched: seed {sd}'s schedule differs between two runs"
  let ms := [("claim-outside-lock", "ran-once|touched-after-join"), ("done-before-result", "join-early|ran-once|drop|touched-after-join|release-once"), ("finish-unpark-dropped", "deadlock|lost-wakeup"), ("unlock-unpark-dropped", "deadlock|lost-wakeup"), ("task-release-no-unlink", "touched-after-join|free-once|ran-once|leak|pool|deadlock|crash"), ("task-value-first", "touched-after-join|free-once|result|leak|crash")]
  let jobs ← ms.mapM fun mi => IO.asTask (mutant d mi seeds)
  let mut caught : List String := []
  for j in jobs do
    caught := caught ++ [← IO.ofExcept (← IO.wait j)]
  linkOk #[← cc (d / "ps.c") qf (some (d / "lean.o"))] (d / "lean") #["-lpthread"]
  for th in [1, 2, 3, 4, 8] do
    let r ← runMerged d s!"lean{th}" (d / "lean") [] #[("HPL_THREADS", some (toString th)), ("HPL_SCHED_ITERS", some "50")]
    must (r.code == 0 && (← grepQ d s!"^parsched-lean ok iters=50 threads={th} " r.text)) s!"ParSched: the driver on --runtime lean's backend at HPL_THREADS={th}\n{r.text}"
  return s!"{seeds} seeded schedules of HplRt.Par in {secs}s ({(sum.drop 11)}); 6 mutants caught ({caught}); the driver on --runtime lean's backend at HPL_THREADS 1 2 3 4 8"

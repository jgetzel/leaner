import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def tsplit (s : String) : List String × List String :=
  let ls := (lns s).filter (· != "")
  (ls.filter (!·.startsWith "p "), (ls.filter (·.startsWith "p ")).toArray.qsort (· < ·) |>.toList)

def rnorm (s : String) : String :=
  "\n".intercalate ((lns s).filterMap fun l =>
    if l.startsWith "shared RC " then none
    else if l.startsWith "rtapply " && ((l.drop 8).dropEnd 1).all (fun c => c.isDigit || c == '.' || c == 'e' || c == '+' || c == '-' || c == 'm') && l.endsWith "s" then some "rtapply T"
    else some l)

def leanRef (d : FilePath) (tag file : String) : IO FilePath := do
  let c := d / s!"{tag}.ref.c"
  discard <| ok (← exec "lean" #["-c", c.toString, (← stripped d file).toString]) s!"lean {file}"
  linkOk #[← cc c] (d / s!"{tag}.ref")
  return d / s!"{tag}.ref"

def thb (d : FilePath) (p n : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO FilePath := do
  let h ← hplOk d n s!"tests/{p}.lean" (#["--runtime", "leaner", "--explain"] ++ args) env
  must (hasLine h.text (·.startsWith "rt n=0 ") && hasLine h.text (·.startsWith "closed n=0 ")) s!"{p} left rt or open records ({n})\n{h.text}"
  let bin := d / n
  linkOk #[← cc h.c] bin #[s!"-Wl,-Map={d / s!"{n}.map"}"]
  return bin

@[expect script "{dir}", msg "^ok: TaskHpl: "]
def main (args : List String) : IO UInt32 := finish "TaskHpl" do
  let d ← fresh args.head!
  let tk ← leanRef d "TaskHpl" "tests/run/TaskHpl.lean"
  let ra ← leanRef d "RtApply" "tests/compile/RtApply.lean"
  let nt ← leanRef d "NoTask" "tests/run/NoTask.lean"
  let tkr ← ok (← exec tk.toString #[]) "TaskHpl.ref"
  let tks ← ok (← exec tk.toString #["seq"]) "TaskHpl.ref seq"
  let rar ← ok (← exec ra.toString #[]) "RtApply.ref"
  let ntr ← ok (← exec nt.toString #[]) "NoTask.ref"
  let mut threads : List (String × Nat) := []
  for t in ["0", "1", "4", "-"] do
    let fl : Array String := if t == "-" then #[] else #["--threads", t]
    let tb ← thb d "run/TaskHpl" s!"tk{t}" fl
    let rb ← thb d "compile/RtApply" s!"ra{t}" fl
    let (refo, a) := if t == "0" then (tks, ["seq"]) else (tkr, [])
    let mut n := 0
    for _ in [1, 2, 3] do
      let (r, sys) ← strace d s!"tk{t}" "clone,clone3" tb a
      must (r.code == 0) s!"TaskHpl crashed or hung (--threads {t})\n{r.err}"
      must (tsplit r.out == tsplit refo.out) s!"TaskHpl's output is not Lean's (--threads {t})\n{r.out}\n---\n{refo.out}"
      let q ← exec rb.toString #[]
      must (q.code == 0) s!"RtApply crashed or hung (--threads {t})"
      must (q.out == rar.out && rnorm q.err == rnorm rar.err) s!"RtApply's output is not Lean's (--threads {t})\n{q.out}{q.err}"
      n := clones sys
    threads := threads ++ [(t, n)]
  let t0 := (threads.lookup "0").get!
  let t1 := (threads.lookup "1").get!
  must (t0 == 0 && t1 > 2) s!"--threads 0 started {t0} threads (want 0), or --threads 1 no more than 2 ({t1}; the blocked getters let in none)"
  for al in ["mimalloc", "leaner"] do
    let s := s!"split-{al}"
    let h ← hplOk d s "tests/run/TaskHpl.lean" #["--runtime", "leaner", "--allocator", al, "--split", "3", "--threads", "2"]
    let mut objs := #[]
    let mut cs := #[h.c]
    for e in ← d.readDir do
      if e.fileName.startsWith s!"{s}.part" && e.fileName.endsWith ".c" then cs := cs.push e.path
    for c in cs do
      objs := objs.push (← cc c #["-O2"])
    linkOk objs (d / s)
    let r ← ok (← exec (d / s).toString #[]) s!"split {al}"
    must (tsplit r.out == tsplit tkr.out) s!"under --split 3 (--allocator {al}) the output is not Lean's"
  let plat := d / "plat"
  cp "runtime/platform/." plat.toString
  IO.FS.writeFile (plat / "linux.desc") ("\n".intercalate ((lns (← IO.FS.readFile "runtime/platform/linux.desc")).map fun l =>
    match l.splitOn " threads " with
    | a :: b :: rest => a ++ " " ++ " threads ".intercalate (b :: rest)
    | _ => l))
  let cwd ← IO.currentDir
  let nb ← thb d "run/TaskHpl" "tknothr" #["--threads", "4"] #[("LEANER_PLATFORM_DIR", some (cwd / plat).toString)]
  let nr ← ok (← exec nb.toString #["seq"]) "tknothr seq"
  let nm ← ok (← exec "nm" #[nb.toString]) "nm"
  must (tsplit nr.out == tsplit tks.out && !(hasLine nm.out fun l => l.endsWith " t hpl_plat_thread_start" || l.endsWith " T hpl_plat_thread_start" || l.endsWith " t hpl_plat_park" || l.endsWith " T hpl_plat_park" || l.endsWith " t hpl_thr_entry" || l.endsWith " T hpl_thr_entry")) "on the platform without threads TaskHpl's seq part is not Lean's, or thread code is linked"
  let mut stackSys := ""
  for (v, fl) in [("nt", #[]), ("ntstack", #["--stack", "1048576"])] do
    let b ← thb d "run/NoTask" v fl
    let (r, sys) ← strace d v "clone,clone3,mmap" b
    must (r.code == 0) s!"NoTask crashed ({v})"
    must (r.out == ntr.out && r.err == ntr.err) s!"NoTask's output is not Lean's ({v})"
    if v == "nt" then
      let m ← IO.FS.readFile (d / "nt.map")
      must (!(has m "hpl_plat_thread_start" || has m "hpl_plat_park" || has m "hpl_task_" || has m "hpl_tk_run_c") && clones sys == 0) "NoTask links thread or task code, or starts a thread"
    else stackSys := sys
  let stacks := (sysLines stackSys).filterMap fun l =>
    if has l "MAP_STACK" && has l "mmap(NULL, " then ((((l.splitOn "mmap(NULL, ").getD 1 "").takeWhile Char.isDigit).toString.toNat?) else none
  must (clones stackSys == 1 && stacks.any fun s => s ≥ 1048576 && s ≤ 1048576 + 65536) s!"with --stack 1048576 main does not run on one thread of that stack\n{stackSys}"
  let tf ← leanRef d "tf" "tests/run/TaskFiles.lean"
  let tfd := d / "tfdir"
  let fresh' : IO Unit := do
    if ← tfd.pathExists then IO.FS.removeDirAll tfd
    IO.FS.createDirAll tfd
  fresh'
  let tr ← ok (← exec tf.toString #[tfd.toString]) "tf.ref"
  must (hasLn tr.out "shared 800") "tests/run/TaskFiles.lean under Lean's runtime did not print its 800 shared lines"
  for t in ["1", "4", "-"] do
    let fl : Array String := if t == "-" then #[] else #["--threads", t]
    let h ← hplOk d s!"tf{t}" "tests/run/TaskFiles.lean" (#["--runtime", "leaner", "-Z", "allow-rt"] ++ fl)
    linkOk #[← cc h.c] (d / s!"tf{t}")
    for _ in [1, 2, 3] do
      fresh'
      let r ← exec (d / s!"tf{t}").toString #[tfd.toString]
      must (r.code == 0 && r.out == tr.out) s!"TaskFiles' output is not Lean's (--threads {t}, rc={r.code}): a handle shared by tasks\n{r.out}{r.err}"
  return s!"TaskHpl and RtApply under --runtime leaner closed and Lean's output at --threads 0 (a task at its spawn, no thread), 1, 4 and the platform's count, and under --split 3 with allocator mimalloc or hpl; on a platform without threads its seq part (no thread code); {t1} threads at --threads 1 for the deadlock shape; NoTask links no thread code, and with --stack N runs main on a thread of that stack; TaskFiles (handles in tasks, one shared) Lean's output at --threads 1, 4 and the count"

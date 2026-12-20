import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: ParHplRt: "]
def main (args : List String) : IO UInt32 := finish "ParHplRt" do
  let d ← fresh args.head!
  let cwd ← IO.currentDir
  let b ← exec "lake" #["-q", "build", "LeanerPar"]
  must (b.code == 0) s!"lake build LeanerPar\n{b.out}{b.err}"
  let par ← cc ".lake/build/ir/LeanerPar.c" #[] (some (d / "LeanerPar.o"))
  let f := "tests/run/parallel/hpl/ParHpl.lean"
  let refc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", refc.toString, f]) "lean ParHpl"
  linkOk #[← cc refc] (d / "ref") #[par.toString]
  let mut refck : List (String × String) := []
  for k in ["matmul", "map"] do
    let r ← ok (← exec (d / "ref").toString (pargs k).toArray) s!"ref {k}"
    refck := refck ++ [(k, firstWord r.out)]
  let phb (n : String) (extra : Array String) (env : Array (String × Option String) := #[]) : IO (H × FilePath) := do
    let h ← hplOk d n f (#["--decl", "matmul", "--decl", "mapHeavy", "--decl", "main", "--runtime", "leaner", "-Z", "allow-rt", "--explain"] ++ extra) env
    let bin := d / n
    linkOk #[← cc h.c] bin #[par.toString]
    return (h, bin)
  let phr (n : String) (bin : FilePath) (m : Nat) : IO (List (String × Nat)) := do
    let mut cs := []
    for k in ["matmul", "map"] do
      let (r, sys) ← strace d s!"{n}.{k}" "clone,clone3" bin (pargs k)
      must (r.code == 0) s!"ParHpl {k} crashed or hung ({n})"
      must (firstWord r.out == (refck.lookup k).get!) s!"ParHpl {k}: checksum {firstWord r.out}, Lean's {(refck.lookup k).get!} ({n})"
      let c := clones sys
      must (c ≤ m) s!"ParHpl {k} started {c} threads, want at most {m} ({n})"
      cs := cs ++ [(k, c)]
    return cs
  let np := ((← ok (← exec "nproc" #[]) "nproc").out.trimAscii.toString.toNat?).getD 1
  let (_, dbin) ← phb "dflt" #[]
  discard <| phr "dflt" dbin np
  let mut cnt : List (String × List (String × Nat)) := []
  let mut t7 : Option H := none
  let mut t7bin := d / "t7"
  let mut t7c := ""
  for t in [0, 1, 2, 7, 63] do
    let (h, bin) ← phb s!"t{t}" #["--threads", toString t]
    cnt := cnt ++ [(toString t, ← phr s!"t{t}" bin t)]
    if t == 7 then
      t7 := some h
      t7bin := bin
      t7c ← IO.FS.readFile h.c
  for k in ["map", "matmul"] do
    let args := [k, "2"]
    let ref ← ok (← exec (d / "ref").toString args.toArray) s!"ref small {k}"
    let (r, sys) ← strace d s!"small-{k}" "clone,clone3" t7bin args
    must (r.code == 0 && firstWord r.out == firstWord ref.out && clones sys == 0) s!"small {k} started a thread or changed the result"
  let (stkh, stkb) ← phb "stk" #["--threads", "2", "--stack", "1048576"]
  let (sr, ssys) ← strace d "stk" "mmap" stkb ["map", "100000"]
  let sizes := stackSizes ssys
  must (firstWord sr.out == (refck.lookup "map").get! && !sizes.isEmpty && sizes.all fun s => s ≥ 1048576 && s ≤ 1048576 + 65536) s!"--stack 1048576: a checksum not Lean's, no worker stack mapped, or one not of that size\n{sizes}"
  discard <| pure stkh
  must ((cnt.lookup "0").get!.lookup "matmul" == some 0 && ((cnt.lookup "2").get!.lookup "matmul").getD 0 ≥ 1 && ((cnt.lookup "7").get!.lookup "map").getD 0 ≥ 1) "--threads 0 started a thread, or --threads 2 / 7 none"
  let h7 := t7.get!
  let rts := (lns h7.text).filter fun l => l.startsWith "rt n="
  must (hasLine h7.text (fun l => l.startsWith "tests/run/parallel/hpl/ParHpl.lean:1 rt-start " && has l ",threads," && has l " main=true stack=- threads=7 forks=true ") && rts.any (fun l => has l " task=0 ") && rts.all (fun l => ((l.drop 5).takeWhile Char.isDigit).toString.toNat?.getD 100 ≤ 2) && hasLn t7c "#define HPL_THREAD_WORKERS 7" && hasLn t7c "#define HPL_PLAT_USE_THREADS 1") s!"no rt-start record of --threads 7 and the forks, an rt record of Lean's tasks is left, or more than the 2 rt symbols pinned\n{h7.text}"
  let nm7 ← ok (← exec "nm" #[t7bin.toString]) "nm t7"
  must (hasSym nm7.out "hpl_plat_thread_start") "ParHpl under --runtime leaner links no hpl_plat_thread_start"
  let st ← hplOk d "start" "tests/run/HplStart.lean" #["--runtime", "leaner", "-Z", "allow-rt", "--explain"]
  let startc ← IO.FS.readFile st.c
  let sb := d / "start"
  linkOk #[← cc st.c] sb
  let s1 := d / "start.s"
  let s2 := d / "t7.s"
  discard <| ok (← exec "leanc" #["-O1", "-S", st.c.toString, "-o", s1.toString]) "leanc -S start"
  discard <| ok (← exec "leanc" #["-O1", "-S", (d / "t7.c").toString, "-o", s2.toString]) "leanc -S t7"
  let wp (s : String) : Bool := (s.splitOn "pthread_create").length > 1
  must (wp (← IO.FS.readFile s2) && !wp (← IO.FS.readFile s1)) "HplStart's object calls pthread_create, or ParHpl's (--threads 7) does not"
  let nms ← ok (← exec "nm" #[sb.toString]) "nm start"
  must (hasSym nms.out "main") "nm read no symbol of HplStart's binary"
  must (!(hasLn startc "#define HPL_PLAT_USE_THREADS 1") && !(startc.splitOn "\n#define HPL_PLAT_USE_THREADS").length > 1 && !(["hpl_plat_thread_start", "hpl_plat_park", "hpl_plat_unpark", "hpl_thr_entry", "hpl_thr_more"].any (hasSym nms.out))) "a program with no parallel loop links thread code"
  let plat := d / "plat"
  cp "runtime/platform/." plat.toString
  IO.FS.writeFile (plat / "linux.desc") ("\n".intercalate ((lns (← IO.FS.readFile "runtime/platform/linux.desc")).map fun l =>
    match l.splitOn " threads " with
    | a :: b :: rest => a ++ " " ++ " threads ".intercalate (b :: rest)
    | _ => l))
  must (!(hasLine (← IO.FS.readFile (plat / "linux.desc")) fun l => (words l).contains "threads")) "the threads group not removed from the copy of linux.desc"
  let penv : Array (String × Option String) := #[("LEANER_PLATFORM_DIR", some (cwd / plat).toString)]
  let (nh, nb) ← phb "nothr" #["--threads", "7"] penv
  discard <| phr "nothr" nb 0
  let nnm ← ok (← exec "nm" #[nb.toString]) "nm nothr"
  must (hasLine nh.text (fun l => l.startsWith "tests/run/parallel/hpl/ParHpl.lean:1 rt-start " && has l " groups=console,args,pages,clock,random,files,env,malloc main=true ") && !(["hpl_plat_thread_start", "hpl_plat_park", "hpl_thr_entry"].any (hasSym nnm.out))) s!"the platform without threads: rt-start lists threads, or thread code is linked\n{nh.text}"
  return "ParHpl under --runtime leaner equal to Lean at the platform's count and --threads 0,1,2,7,63 (at most N threads; 0: none), no task rt record; --stack N the workers' stack; no thread code without a parallel loop; a platform without threads runs it serially"

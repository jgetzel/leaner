import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: ParHplLoop: "]
def main (args : List String) : IO UInt32 := finish "ParHplLoop" do
  let d ← fresh args.head!
  let cwd ← IO.currentDir
  let b ← exec "lake" #["-q", "build", "LeanerPar"]
  must (b.code == 0) s!"lake build LeanerPar\n{b.out}{b.err}"
  let par ← cc ".lake/build/ir/LeanerPar.c" #[] (some (d / "LeanerPar.o"))
  let plat := d / "plat"
  cp "runtime/platform/." plat.toString
  IO.FS.writeFile (plat / "linux.desc") ("\n".intercalate ((lns (← IO.FS.readFile "runtime/platform/linux.desc")).map fun l =>
    match l.splitOn " threads " with
    | a :: b :: rest => a ++ " " ++ " threads ".intercalate (b :: rest)
    | _ => l))
  must (!(hasLine (← IO.FS.readFile (plat / "linux.desc")) fun l => (words l).contains "threads")) "the threads group not removed from the copy of linux.desc"
  let penv : Array (String × Option String) := #[("LEANER_PLATFORM_DIR", some (cwd / plat).toString)]
  let pc := d / "pref.c"
  discard <| ok (← exec "lean" #["-c", pc.toString, "tests/run/Par.lean"]) "lean Par"
  let pref ← do
    linkOk #[← cc pc #["-O1"]] (d / "pref") #[par.toString]
    runRaw d "pref" (d / "pref")
  let decls := (pdh.flatMap fun x => ["--decl", x]).toArray ++ #["--decl", "main", "--runtime", "leaner", "-Z", "allow-rt"]
  let ppb (n : String) (extra : Array String) (env : Array (String × Option String) := #[]) : IO (Option String × H) := do
    let h ← hpl d n "tests/run/Par.lean" (decls ++ extra) env
    if h.code != 0 then return (some "refused by hpl", h)
    let r ← exec "leanc" #["-O1", "-DNDEBUG", "-c", h.c.toString, "-o", (d / s!"{n}.o").toString]
    if r.code != 0 then return (some "C build failed", h)
    let l ← link #[d / s!"{n}.o"] (d / n) #[par.toString]
    if l.code != 0 then return (some "C build failed", h)
    return (none, h)
  let jobs ← ([("p0", #["--threads", "0"], #[]), ("p1", #["--threads", "1"], #[]), ("p2", #["--threads", "2"], #[]), ("p7", #["--threads", "7"], #[]), ("p63", #["--threads", "63"], #[]), ("pnothr", #["--threads", "7"], penv)] : List (String × Array String × Array (String × Option String))).mapM fun (n, e, v) => IO.asTask (ppb n e v)
  let mut hs : List (String × H) := []
  for (n, j) in ["p0", "p1", "p2", "p7", "p63", "pnothr"].zip jobs do
    let (fl, h) ← IO.ofExcept (← IO.wait j)
    must fl.isNone s!"tests/run/Par.lean under --runtime leaner ({n}): {fl.getD ""}\n{h.text}"
    let r ← runRaw d n (d / n)
    must (r.code == 0) s!"tests/run/Par.lean crashed or hung ({n})"
    sameRaw pref r s!"tests/run/Par.lean under --runtime leaner ({n}): output not Lean's"
    hs := hs ++ [(n, h)]
  let c7 := lns (← IO.FS.readFile (hs.lookup "p7").get!.c)
  let c63 := lns (← IO.FS.readFile (hs.lookup "p63").get!.c)
  let pnm ← ok (← exec "nm" #[(d / "pnothr").toString]) "nm pnothr"
  must (c7.length == c63.length && ((c7.zip c63).filter fun (a, b) => a != b).length == 1 && c63.contains "#define HPL_THREAD_WORKERS 63" && hasSym pnm.out "main" && !(["hpl_plat_thread_start", "hpl_plat_park", "hpl_thr_entry"].any (hasSym pnm.out))) "tests/run/Par.lean's C at --threads 7 and 63 differs beyond HPL_THREAD_WORKERS, or the build without threads links thread code"
  let pnc := d / "pnref.c"
  discard <| ok (← exec "lean" #["-c", pnc.toString, "tests/run/ParNat.lean"]) "lean ParNat"
  linkOk #[← cc pnc] (d / "pnref") #[par.toString]
  let pnr ← ok (← exec (d / "pnref").toString #[]) "pnref"
  let pn ← hplOk d "pn" "tests/run/ParNat.lean" #["--decl", "shift", "--decl", "main", "--runtime", "leaner", "-Z", "allow-rt", "--threads", "3"]
  linkOk #[← cc pn.c] (d / "pn") #[par.toString]
  let (pr, psys) ← strace d "pn" "clone,clone3" (d / "pn")
  let pnC := lns (← IO.FS.readFile pn.c)
  must (pr.code == 0 && pr.out == pnr.out && pnC.contains "#define lean_mark_mt hpl_rt_mark_mt" && pnC.any (fun l => l.startsWith "if (!lean_is_scalar(x_" && has l ") lean_mark_mt(x_" && l.endsWith ");") && clones psys > 0) s!"ParNat's output is not Lean's, no lean_mark_mt of the captured Nat (to hpl_rt_mark_mt), or no worker started\n{pr.out}"
  let na := #["--decl", "frame", "--decl", "main", "--runtime", "leaner", "-Z", "allow-rt"]
  let nah ← hplOk d "na" "tests/run/ParNoAlloc.lean" na
  let rep ← hplOk d "narep" "tests/run/ParNoAlloc.lean" (na ++ #["--report"])
  must (hasLine rep.text fun l => has l "note[no_alloc.checked]" && has l " 2 parallel call(s), whose workers' first start (a platform thread each, once per program) is outside the promise") s!"no no_alloc.checked record naming the 2 parallel calls and the workers' first start\n{rep.text}"
  let an := #[(cwd / ".lake/build/ir/Leaner/Annot.c.o.export").toString, (cwd / ".lake/build/ir/Leaner/Annot/NoAlloc.c.o.export").toString, (cwd / ".lake/build/ir/Leaner/Annot/Ext.c.o.export").toString, (cwd / ".lake/build/ir/Leaner/Annot/ExpectClause.c.o.export").toString]
  linkOk #[← cc nah.c] (d / "na") (#[par.toString] ++ an)
  let nrc := d / "naref.c"
  discard <| ok (← exec "lean" #["-c", nrc.toString, "tests/run/ParNoAlloc.lean"]) "lean ParNoAlloc"
  linkOk #[← cc nrc] (d / "naref") (#[par.toString] ++ an)
  sameRaw (← runRaw d "naref" (d / "naref")) (← runRaw d "na" (d / "na")) "ParNoAlloc's output is not Lean's"
  let src ← IO.FS.readFile "tests/run/ParNoAlloc.lean"
  let shared := "\n".intercalate ((lns src).map fun l =>
    if l == "@[noinline, no_alloc] def frame (xs : unique FloatArray) (dt : Float) : unique FloatArray :=" then "@[noinline, no_alloc] def frame (xs : FloatArray) (dt : Float) : FloatArray :="
    else if l.startsWith "@[noinline] def frames (a : unique FloatArray)" then "@[noinline] def frames (a : FloatArray)" ++ (l.drop "@[noinline] def frames (a : unique FloatArray)".length).toString
    else l)
  must (shared != src) "the shared twin of ParNoAlloc not made"
  IO.FS.writeFile (d / "ParNoAllocShared.lean") shared
  let nas ← hpl d "nas" (d / "ParNoAllocShared.lean").toString na
  refused nas (some "no_alloc.copy") [] "the @[no_alloc] frame on a shared array"
  return "tests/run/Par.lean with main under --runtime leaner equal to Lean at --threads 0,1,2,7,63 and without threads; a captured big Nat marked thread-shared (ParNat, output Lean's); @[no_alloc] frame with 2 parallel loops accepted (output Lean's), its shared twin refused (no_alloc.copy)"

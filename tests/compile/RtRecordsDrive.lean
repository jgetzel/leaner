import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive Harness.Strip System

@[expect script "{dir}", msg "^ok: RtRecords: "]
def main (args : List String) : IO UInt32 := finish "RtRecords" do
  let d ← fresh args.head!
  let t ← exec ".lake/build/bin/hpltest" #["--rt-table", "--check"]
  must (t.code == 0) s!"Hpl/Back/RtTable.lean is not the toolchain's (run lake exe hpltest --rt-table and commit it)\n{t.out}{t.err}"
  let f := "tests/compile/ClosedWorldPure.lean"
  let leanArgs := #["--runtime", "lean", "--decl", "squares"]
  let pure ← hplOk d "pure" f (leanArgs ++ #["--explain"])
  for r in ["rt tests.compile.ClosedWorldPure sym=lean_initialize_runtime_module area=init provider=emitted users=1", "rt tests.compile.ClosedWorldPure sym=lean_run_main area=init provider=emitted users=1", "rt tests.compile.ClosedWorldPure sym=lean_init_task_manager area=init provider=emitted users=1", "rt tests.compile.ClosedWorldPure sym=lean_setup_args area=init provider=emitted users=1"] do
    must (hasLine pure.text fun l => has l s!" {r}") s!"no record '{r}' (the start-up's symbols)\n{pure.text}"
  must (hasLine pure.text fun l => l.startsWith "tests/compile/ClosedWorldPure.lean:1 rt squares sym=") "no rt record of squares, whose C frees and counts"
  let n? := (lns pure.text).findSome? fun l => if l.startsWith "rt n=" && has l " apply=" && has l " alloc=" && has l " rc=" && has l " nat-int=" && has l " other=" then ((l.drop 5).takeWhile Char.isDigit).toString.toNat? else none
  let n := n?.getD 1000
  must (n ≤ 22 && n?.isSome) s!"tests/compile/ClosedWorldPure.lean's count is not 'rt n=K' with K at most 22 and every area\n{pure.text}"
  let plain ← hplOk d "plain" f leanArgs
  let pc ← IO.FS.readFile pure.c
  must (pc == (← IO.FS.readFile plain.c)) "the C differs with --explain under --runtime lean"
  let js ← hplOk d "json" f (leanArgs ++ #["--explain", "--json"])
  let j := (lns js.text).find? fun l => has l "\"sym\":\"lean_run_main\""
  for kv in ["\"record\":\"rt\"", "\"pos\":\"tests/compile/ClosedWorldPure.lean:1\"", "\"fn\":\"tests.compile.ClosedWorldPure\"", "\"area\":\"init\"", "\"provider\":\"emitted\"", "\"users\":1"] do
    must (j.any fun x => has x kv) s!"--json's rt record of lean_run_main has no {kv}: {j}"
  must (hasLine js.text fun l => has l "\"record\":\"rt-count\"" && has l s!"\"n\":{n}," && has l "\"apply\":" && has l ",\"array\":") s!"--json has no rt record or rt-count line with the text's keys\n{js.text}"
  let defaultRt ← hplOk d "default-rt" f
  let hplRt ← hplOk d "hpl-rt" f #["--runtime", "leaner"]
  let hc ← IO.FS.readFile hplRt.c
  must (has hc "hpl_link_closed" && hc == (← IO.FS.readFile defaultRt.c)) "the default runtime does not emit the same closed C as --runtime leaner"
  let cwd ← IO.currentDir
  let root := if d.isAbsolute then d else cwd / d
  IO.FS.createDirAll (root / "tests" / "compile")
  IO.FS.writeFile (root / "tests/compile/ClosedWorld.lean") (stripExpect (← IO.FS.readFile "tests/compile/ClosedWorld.lean"))
  let cl ← hplAt root (root / "closed.c") "tests/compile/ClosedWorld.lean" #[]
  let ct := cl.text
  must (cl.code != 0 && !(← cl.c.pathExists) && !(hasLine ct fun l => has l " area=task " || has l " area=thunk " || has l " area=alloc provider=alloc ") && !(hasLine ct fun l => has l " open-closure spawned " || has l " open-closure thunked " || has l " open-closure traced " || has l " open-closure sorted ") && hasLine ct (fun l => has l " open-init tests.compile.ClosedWorld init=runtime_initialize_Init_Data_Random module=Init_Data_Random: the C calls a toolchain module's initialiser") && hasLine ct (fun l => l.startsWith "leaner: --runtime leaner: rt n=" && has l "; closed n=" && has l " conv=0 init=1: the program cannot close, " && has l "nothing written. Use --runtime lean, which links")) s!"--runtime leaner did not refuse tests/compile/ClosedWorld.lean with its rt and open records, their reasons and --runtime lean, or wrote C\n{ct}"
  let dc ← hplAt root (root / "decl.c") "tests/compile/ClosedWorld.lean" #["--decl", "spawned", "--decl", "pure", "--runtime", "leaner"]
  must (dc.code == cl.code && !(← dc.c.pathExists) && dc.text == ct) s!"--decl changed the module's runtime refusal or wrote C\n{dc.text}"
  let li ← hplOk d "lean-init" "tests/compile/ClosedWorldLean.lean" #["--runtime", "leaner", "--explain"]
  let lc ← IO.FS.readFile li.c
  must (has lc "hpl_link_closed" && !has lc "runtime_initialize_Lean_Data_Json_Parser" &&
    hasLine li.text (· == "closed n=0 call=0 closure=0 conv=0 init=0")) s!"JSON parser kept a Lean runtime dependency\n{li.text}"
  let se ← hplOk d "renamed" "tests/run/SumElem.lean" #["--runtime", "leaner", "--explain", "-Z", "allow-rt"]
  let sc ← IO.FS.readFile se.c
  must (hasLine sc (· == "#define lean_alloc_ctor hpl_rt_alloc_ctor") &&
    hasLine sc (·.startsWith "#define lean_nat_pow hpl_bn_lean_nat_pow_") &&
    rtN se.text == some 0 && !hasLine se.text (has · " rt ") &&
    hasLine se.text (· == "closed n=0 call=0 closure=0 conv=0 init=0"))
    s!"tests/run/SumElem.lean did not emit the runtime renames and close without dependencies\n{se.text}"
  let bad ← hpl d "bad" f #["--decl", "squares", "--runtime", "gc"]
  must (bad.code == 2 && !(← bad.c.pathExists) && hasLine bad.text fun l => l.startsWith "leaner: --runtime: expected hpl or lean, got `gc`") s!"--runtime gc was not a usage error\n{bad.text}"
  return "runtime and start-up records and counts in text and JSON, runtime renames close SumElem, open programs are refused with reasons, the JSON parser closes without a Lean initialiser, --explain preserves C under --runtime lean"

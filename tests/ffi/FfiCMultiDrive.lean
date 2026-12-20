import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: FfiCMulti: "]
def main (args : List String) : IO UInt32 := finish "FfiCMulti" do
  let d ← fresh args.head!
  let dd := d / "tests" / "ffi"
  IO.FS.createDirAll dd
  let lp := some s!"{d}:{(← IO.getEnv "LEAN_PATH").getD ""}"
  let env : Array (String × Option String) := #[("LEAN_PATH", lp)]
  let lo ← cc "tests/ffi/ffic_lib.c" #["-O2"] (some (d / "ffic_lib.o"))
  let ro ← cc "tests/ffi/ffic_refuse.c" #["-O2"] (some (d / "refuse.o"))
  let so ← cc "tests/ffi/ffic_stdout.c" #["-O2"] (some (d / "stdout.o"))
  let lib ← arch d "libmulti.a" #[ro, lo]
  discard <| ok (← exec "lean" #["-o", (dd / "FfiCLib.olean").toString, "-c", (d / "lib.ref.c").toString, "tests/ffi/FfiCLib.lean"] env) "lean FfiCLib"
  discard <| ok (← exec "lean" #["-c", (d / "main.ref.c").toString, "tests/ffi/FfiCMulti.lean"] env) "lean FfiCMulti"
  let base := #["--runtime", "leaner", "-Z", "allow-rt"]
  linkOk #[← cc (d / "lib.ref.c"), ← cc (d / "main.ref.c")] (d / "ref") #[lib.toString]
  let a ← runRaw d "ref" (d / "ref") ["a", "b"]
  must (hasLn a.text "hello multi 2!") s!"Lean's run does not print hello multi 2!\n{a.text}"
  let check (tag : String) (opts : Array String) (copy : Bool) (ffi : Bool) : IO Unit := do
    let dir := d / tag
    let out := if copy then dir else dir / "tests" / "ffi"
    IO.FS.createDirAll out
    let libh ← hplOk out "FfiCLib" "tests/ffi/FfiCLib.lean" opts env
    let linkArgs := if ffi then #["--explain", "--ffi", lib.toString] else #[]
    let mh ← hplOk dir "main" "tests/ffi/FfiCMulti.lean" (opts ++ #["--hpli", dir.toString] ++ linkArgs) env
    let c ← IO.FS.readFile mh.c
    must (has c "ffic_lib_greet" == copy) s!"{tag}: expected a copy of greet in main: {copy}"
    let ml ← if ffi then do
      let flags := words (← IO.FS.readFile (mh.c.withExtension "link"))
      must (flags.qsort (· < ·) == #["-Wl,--wrap=lean_dec_ref_cold", "-Wl,--wrap=lean_mk_string"] && hasLn mh.text s!"tests/ffi/FfiCMulti.lean:1 rt {lib}(ffic_lib.o) sym=lean_mk_string area=string provider=hplrt users=1" && !(has mh.text "refuse.o")) s!"{tag}: wrong archive member or wrappers for the import's extern\n{flags}\n{mh.text}"
      pure flags
    else pure #[]
    linkOk #[← cc libh.c, ← cc mh.c] (dir / "app") (#[lib.toString] ++ ml)
    sameRaw a (← runRaw dir "app" (dir / "app") ["a", "b"]) s!"Lean and {tag}"
  check "release" base true true
  check "dev" (base.push "-O0") false true
  check "devlean" #["--runtime", "lean", "-O0"] false false
  let so' ← hpl d "so" "tests/ffi/FfiCMulti.lean" (base ++ #["--ffi", so.toString]) env
  must (so'.code != 0 && !(← so'.c.pathExists) && !(← (so'.c.withExtension "link").pathExists) && hasLine so'.text (fun x => x.startsWith s!"tests/ffi/FfiCMulti.lean:1 rt {so} sym=printf area=io provider=none users=1: the runtime's C, no provider: C's stdout through stdio")) s!"C that writes to stdio's stdout was not a compile error naming the object and printf, or something was written\n{so'.text}"
  return "two modules under --runtime leaner --ffi print Lean's bytes; the import's extern's member read with or without a copy in main; C on stdio's stdout refuses"

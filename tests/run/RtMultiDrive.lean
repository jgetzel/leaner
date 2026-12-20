import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: RtMulti: "]
def main (args : List String) : IO UInt32 := finish "RtMulti" do
  let d ← fresh args.head!
  let dd := d / "tests" / "run"
  IO.FS.createDirAll dd
  let lp := some s!"{d}:{(← IO.getEnv "LEAN_PATH").getD ""}"
  let env : Array (String × Option String) := #[("LEAN_PATH", lp)]
  discard <| ok (← exec "lean" #["-o", (dd / "RtMultiLib.olean").toString, "-c", (d / "lib.ref.c").toString, "tests/run/RtMultiLib.lean"] env) "lean RtMultiLib"
  discard <| ok (← exec "lean" #["-c", (d / "main.ref.c").toString, "tests/run/RtMulti.lean"] env) "lean RtMulti"
  linkOk #[← cc (d / "lib.ref.c"), ← cc (d / "main.ref.c")] (d / "ref")
  let r ← run (d / "ref")
  must (hasLn r.out "3") s!"Lean's run of tests/run/RtMulti.lean does not print 3\n{r.out}"
  for a in ["mimalloc", "leaner"] do
    let hi := d / s!"hpli.{a}"
    let iface := hi / "tests" / "run" / "RtMultiLib.hpli"
    IO.FS.createDirAll iface.parent.get!
    let fl := #["--hpli", hi.toString, "--allocator", a]
    let lib ← hpl d s!"lib.{a}" "tests/run/RtMultiLib.lean" (fl ++ #["--explain"]) env
    must (lib.code == 0 && hasLine lib.text (·.startsWith "rt n=0 ") && !(hasLine lib.text fun l => has l " rt " && has l " area=alloc ")) s!"the module without main is not at rt n=0 under --runtime leaner --allocator {a}\n{lib.text}"
    IO.FS.writeFile iface (← IO.FS.readFile (lib.c.withExtension "hpli"))
    let m ← hplOk d s!"main.{a}" "tests/run/RtMulti.lean" fl env
    let bin := d / s!"hpl.{a}"
    linkOk #[← cc lib.c, ← cc m.c] bin
    sameRaw (← runRaw d "ref" (d / "ref")) (← runRaw d s!"hpl.{a}" bin) s!"--runtime leaner --allocator {a}"
  return "a module without main whose C allocates is at rt n=0 under --runtime leaner (no -Z allow-rt) with each allocator; the program prints Lean's bytes"

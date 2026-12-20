import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: LinkedModule: "]
def main (args : List String) : IO UInt32 := finish "LinkedModule" do
  let d ← fresh args.head!
  let src := "Hpl/Front/IRUtil.lean"
  must ((← IO.FS.readFile src).contains ":= by intros; rfl") s!"{src} has no autoParam field: pick another module linked into hpl that has one"
  let setup := d / "setup.json"
  IO.FS.writeFile setup "{\"name\":\"Hpl.Front.IRUtil\",\"package\":\"hpl\",\"isModule\":true,\"importArts\":{},\"dynlibs\":[],\"plugins\":[],\"options\":{}}"
  let base := #[src, "-o", (d / "x.c").toString, "--runtime", "lean", "--setup", setup.toString]
  let bad ← hplBin (base ++ #["--dep-hash", "0"])
  let linked := ((bad.err.splitOn "Lake hash ")[1]?.getD "").takeWhile (· != ',') |>.toString
  must (bad.code == 1 && !linked.isEmpty) s!"a wrong --dep-hash: want exit 1 naming the linked hash, got exit {bad.code}\n{tailOf bad.both}"
  let missing ← hplBin base
  must (missing.code == 1 && missing.err.contains linked) s!"no --dep-hash: want exit 1 naming the linked hash, got exit {missing.code}\n{tailOf missing.both}"
  let good ← hplBin (base ++ #["--dep-hash", linked])
  must (good.code == 0) s!"the linked hash {linked}: want exit 0, got exit {good.code}\n{tailOf good.both}"
  return s!"{src} as Hpl.Front.IRUtil: compiles with the linked hash, a wrong or missing hash is an error"

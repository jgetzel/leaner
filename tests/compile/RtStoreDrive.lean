import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def entries (d : FilePath) : IO Nat := do
  unless ← d.pathExists do return 0
  return (← (← d.walkDir).filterM fun p => return !(← p.isDir)).size

@[expect script "{dir}", msg "^ok: RtStore: "]
def main (args : List String) : IO UInt32 := finish "RtStore" do
  let d ← fresh args.head!
  let (kc, ko, ke) ← if ← emitOnly then pure (0, "", "") else R.parts <$> exec "lake" #["env", "lean", "tests/compile/RtStoreKeyIr.lean"]
  unless kc == 0 do fail s!"tests/compile/RtStoreKeyIr.lean (program state a runtime declaration's import reads outside the store's key)\n{tailOf (ko ++ ke)}"
  let a ← stripped d "tests/compile/RtInit.lean"
  let b ← stripped d "tests/compile/RtApply.lean"
  let hpl (src : FilePath) (out store : String) (extra : Array String := #[]) : IO String := do
    discard <| okTail (← hplBin (#[src.toString, "-o", (d / out).toString, "--runtime", "leaner", "-Z", s!"store={store}"] ++ extra)) s!"hpl {src} -Z store={store}"
    IO.FS.readFile (d / out)
  let off ← hpl b "off.c" "off"
  let alone ← hpl b "alone.c" (d / "alone").toString
  let nB ← entries (d / "alone")
  let blobs ← (← (d / "alone").walkDir).filterM fun p => return !(← p.isDir)
  let some f := blobs[0]? | fail "no runtime blob"
  let saved ← IO.FS.readBinFile f
  IO.FS.writeBinFile f (saved.extract 0 (saved.size / 2))
  let repaired ← hpl b "repair.c" (d / "alone").toString
  must (repaired == off && (← IO.FS.readBinFile f) == saved) "did not repair a truncated runtime blob"
  discard <| hpl a "a.c" (d / "shared").toString
  let nA ← entries (d / "shared")
  let cross ← hpl b "cross.c" (d / "shared").toString
  let checked ← hpl b "checked.c" (d / "shared").toString #["-T", "store-check"]
  let nAB ← entries (d / "shared")
  must (nA > 0 && nB > 0) s!"no store entries written ({nA}, {nB})"
  must (nAB < nA + nB) s!"RtApply read none of RtInit's entries ({nA} + {nB} -> {nAB})"
  must (alone == off && cross == off && checked == off) "RtApply's C with the store (its own, after RtInit's, under -T store-check) differs from -Z store=off"
  return s!"importAlone reads only reset or keyed state ({(ko.splitOn "decls=").getLast!.takeWhile Char.isDigit} decls); RtApply after RtInit reuses {nA + nB - nAB} of {nB} entries; C equal to -Z store=off"

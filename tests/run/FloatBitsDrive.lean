import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def closedOk (t : String) : Bool :=
  hasLine t (·.startsWith "rt n=0 ") && hasLn t "closed n=0 call=0 closure=0 conv=0 init=0"

def pair (d : FilePath) (tag f : String) : IO (FilePath × FilePath) := do
  let (_, lean) ← build d s!"{tag}.lean" f #["--runtime", "lean"]
  let (h, hb) ← build d s!"{tag}.hpl" f #["--runtime", "leaner", "--explain"]
  must (closedOk h.text) s!"{f} is not at rt n=0 and closed n=0 under --runtime leaner without -Z allow-rt\n{h.text}"
  let w := d / s!"why.{tag}.txt"
  linkOk #[h.c.withExtension "o"] (d / s!"{tag}.why") #[s!"-Wl,--why-extract={w}"]
  must (← w.pathExists) s!"the link of {tag} wrote no why-extract table"
  let pulled := toolchainMembers (← IO.FS.readFile w)
  must pulled.isEmpty s!"--runtime leaner ({f}) links a member of libInit, libleanrt, libc++ or libc++abi\n{"\n".intercalate pulled}"
  let libs ← neededLibs hb
  must (libcOnly libs) s!"--runtime leaner ({f}) is not linked with libc only: {libs}"
  return (lean, hb)

@[expect script "{dir}", msg "^ok: FloatBits: "]
def main (args : List String) : IO UInt32 := finish "FloatBits" do
  let d ← fresh args.head!
  let (lean, hpl) ← pair d "bits" "tests/run/FloatBits.lean"
  for (m, a) in [("plain", []), ("flip", ["x"])] do
    let l ← runRaw d s!"bits.lean.{m}" lean a
    must (l.code == 0 && ((lns l.text).filter (!·.isEmpty)).length == 47) s!"--runtime lean did not run tests/run/FloatBits.lean ({m})\n{l.text}{l.etext}"
    sameRaw l (← runRaw d s!"bits.hpl.{m}" hpl a) s!"tests/run/FloatBits.lean ({m})"
  let (nl, nh) ← pair d "nbody" "tests/corpus/lean/NBody.lean"
  let l ← run nl ["1000"]
  let h ← run nh ["1000"]
  let e (r : R) : String := ((r.out.splitOn " ").headD "")
  must (l.code == 0 && h.code == 0 && !(e l).isEmpty && e l == e h) s!"nbody 1000: the energy's bits differ\n{l.out}{l.err}\n{h.out}{h.err}"
  return "tests/run/FloatBits.lean (Float and Float32 to and from bits on NaN, infinity, zero and boundary patterns, isNaN/isInf/isFinite, the conversions to UInt and Int) and nbody compile under --runtime leaner without -Z allow-rt at rt n=0 closed n=0, link no member of libInit, libleanrt, libc++ or libc++abi, need libc only, and print Lean's bytes"

import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: CrossRefuse: "]
def main (args : List String) : IO UInt32 := finish "CrossRefuse" do
  let d ← fresh args.head!
  let f := "tests/shared/Cross32.lean"
  let arm := #["--target", "armv7-linux"]
  let hr := #["--runtime", "leaner", "-Z", "allow-rt"]
  let xref (msg : String) (extra : Array String) (tag : String) (check : Bool := false) : IO Unit := do
    let h ← hpl d tag f (#[] ++ extra) (check := check)
    must (h.code == 2 && has h.text msg && !(← h.c.pathExists)) s!"hpl {extra} was not refused with '{msg}'\n{h.text}"
  xref "the targets are" #["--target", "sparc-linux"] "x1"
  xref "needs --runtime leaner (lean.h's static 64-bit scalars" (arm ++ #["--runtime", "lean"]) "x2"
  xref "-Z bignum=gmp on armv7-linux" (arm ++ hr ++ #["-Z", "bignum=gmp"]) "x3"
  xref "-T oracle on armv7-linux: the model (Hpl/Sem/Interp.lean) is Lean on a 64-bit word" (arm ++ hr ++ #["-T", "oracle"]) "x5" (check := true)
  xref "does not run on --target wasm32-wasi" (#["--target", "wasm32-wasi"] ++ hr ++ #["--platform", "linux"]) "x8"
  return "unknown target, 32-bit without --runtime leaner, gmp, -T oracle on 32 bits and a foreign platform refused with exit 2 and their message; the no_alloc.bignum refusals are in tests/reject/NoAlloc32.lean and NoAllocBig.lean"

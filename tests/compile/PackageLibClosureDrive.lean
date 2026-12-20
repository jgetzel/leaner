import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

@[expect script "{dir}", msg "^ok: PackageLibClosure: "]
def main (args : List String) : IO UInt32 := finish "PackageLibClosure" do
  let d ← fresh args.head!
  let src := d / "PkgLibClosure.lean"
  IO.FS.writeFile src "module

public import Std.Data.TreeSet.Basic

@[expose] public section

@[specialize] def rounds {σ β : Type} (step : σ → Nat → β) : Nat → Std.TreeSet Nat compare → σ → Array (Nat × β)
  | 0, _, _ => #[]
  | fuel + 1, dirty, s => if dirty.isEmpty then #[] else
      (dirty.foldl (fun acc i => acc.push (i, step s i)) #[]) ++ rounds step fuel (dirty.erase (dirty.min?.getD 0)) s

def main : IO Unit := do
  let t : Std.TreeSet Nat compare := (List.range 40).foldl (fun t i => t.insert (i * 7 % 13)) {}
  IO.println (rounds (fun (s : Nat) i => s + i) 20 t 5).size
"
  let setup := d / "setup.json"
  IO.FS.writeFile setup "{\"name\":\"PkgLibClosure\",\"package\":\"hpl\",\"isModule\":true,\"importArts\":{},\"dynlibs\":[],\"plugins\":[],\"options\":{}}"
  let c := d / "x.c"
  let r ← hplBin #[src.toString, "-o", c.toString, "--setup", setup.toString]
  must (r.code == 0) s!"hpl refuses the program: exit {r.code}\n{tailOf r.both}"
  let text ← IO.FS.readFile c
  must (text.contains "foldlM___redArg___lam__0") "no library closure of Std's foldlM lambda in the C: the program no longer has the shape this test needs"
  if ← emitOnly then return "emit only"
  let o ← cc c
  linkOk #[o] (d / "x") #["-Wl,--no-gc-sections"]
  let out ← run (d / "x")
  must (out.code == 0 && out.out.trimAscii.toString == "91") s!"the linked program prints {out.out.trimAscii.toString}, exit {out.code}"
  return "a library copy's closure of a library lambda names the library's symbol under a package prefix, and the program links"

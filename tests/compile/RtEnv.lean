import Leaner.Annot.Expect

def runHpl (lp : String) (args : Array String) : IO (Nat × String) := do
  let r ← IO.Process.output { cmd := ".lake/build/bin/leaner", args, env := #[("LEAN_PATH", some lp)], stdin := .null }
  return (r.exitCode.toNat, r.stderr)

def copyTo (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (dst.parent.getD ".")
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

def hasLine (c a b : String) : Bool := (c.splitOn "\n").any fun l => (l.splitOn a).length > 1 && (l.splitOn b).length > 1

@[expect script "{dir}", msg "^ok: RtEnv: "]
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head!
  let lib : System.FilePath := ".lake/build/lib/lean"
  let src := dir / "Ap.lean"
  IO.FS.writeFile src "@[noinline] def ap (a b : String) : String := a ++ b\n"
  copyTo (lib / "HplRt.olean") (dir / "part" / "HplRt.olean")
  copyTo (lib / "HplRt" / "String.olean") (dir / "part" / "HplRt" / "String.olean")
  copyTo (lib / "HplRt" / "String.olean") (dir / "dir" / "HplRt" / "String.olean")
  IO.FS.createDirAll (dir / "none")
  for k in ["part", "dir"] do
    let c := dir / s!"{k}.c"
    let (e, t) ← runHpl (dir / k).toString #[src.toString, "--decl", "ap", "-o", c.toString]
    if e == 0 || (← c.pathExists) || (t.splitOn "is on the search path but does not import").length < 2 then
      IO.eprintln s!"FAIL: RtEnv: hpl wrote C beside a partial HplRt ({k}), or not this error\n{t}"
      return 1
  let c := dir / "none.c"
  let (e, t) ← runHpl (dir / "none").toString #[src.toString, "--decl", "ap", "-o", c.toString]
  if e != 0 || !(← c.pathExists) || !hasLine (← IO.FS.readFile c) "hpl_l_HplRt_String_append" "(x_" then
    IO.eprintln s!"FAIL: RtEnv: with no HplRt on the search path, hpl did not use its own (no HplRt.String.append)\n{t}"
    return 1
  IO.println "ok: RtEnv: an HplRt on the search path that does not import is an error (2 partial states), none there reads hpl's own"
  return 0

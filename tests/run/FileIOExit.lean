unsafe def persistU (h : IO.FS.Handle) : IO IO.FS.Handle := Runtime.markPersistent h
@[implemented_by persistU] opaque persist (h : IO.FS.Handle) : IO IO.FS.Handle

def main (args : List String) : IO UInt32 := do
  let [f, mode] := args | throw (IO.userError "FileIOExit: FILE MODE")
  let h ← IO.FS.Handle.mk f .write
  let h ← persist h
  h.putStr "pending bytes\n"
  match mode with
  | "exit" => IO.Process.exit 5
  | "force" => IO.Process.forceExit 6
  | _ => return 0

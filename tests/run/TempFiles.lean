def masked (p : System.FilePath) : String :=
  let s := p.toString
  let tail := s.toList.drop (s.length - 6)
  if tail.length == 6 && tail.all Char.isAlphanum then String.ofList (s.toList.take (s.length - 6)) ++ "XXXXXX" else s!"bad name {s}"

def attempt (p : System.FilePath) (what : String) (act : IO Unit) : IO Unit := do
  try act catch e => IO.println s!"{what}: error {if p.toString.isEmpty then toString e else (toString e).replace p.toString (masked p)}"

def main (args : List String) : IO UInt32 := do
  if args == ["errors"] then
    attempt "" "createTempFile" do
      let (_, p) ← IO.FS.createTempFile
      IO.println s!"file {masked p}"
      IO.FS.removeFile p
    attempt "" "createTempDir" do
      let p ← IO.FS.createTempDir
      IO.println s!"dir {masked p}"
      IO.FS.removeDir p
    return 0
  let (h, p) ← IO.FS.createTempFile
  IO.println s!"file {masked p}"
  h.putStr "hello\nworld\n"
  h.flush
  h.rewind
  IO.print s!"read {← h.getLine}"
  IO.println s!"size {(← p.metadata).byteSize}"
  let mut names : Array System.FilePath := #[]
  for _ in [0:40] do
    let (_, q) ← IO.FS.createTempFile
    names := names.push q
  let distinct := names.all fun a => (names.filter (· == a)).size == 1
  IO.println s!"distinct {names.size} {distinct}"
  for q in names do IO.FS.removeFile q
  let d ← IO.FS.createTempDir
  IO.println s!"dir {masked d} {← d.isDir}"
  IO.FS.writeFile (d / "inner.txt") "inner"
  IO.println s!"entries {(← d.readDir).map (·.fileName)}"
  IO.FS.removeDirAll d
  IO.println s!"dir gone {!(← d.pathExists)}"
  let l := p.toString ++ ".link"
  IO.FS.hardLink p l
  IO.print s!"link {← IO.FS.readFile l}"
  IO.FS.writeFile p "through p\n"
  IO.print s!"link sees {← IO.FS.readFile l}"
  attempt p "link to an existing name" (IO.FS.hardLink p l)
  attempt p "link of a missing file" (IO.FS.hardLink (p.toString ++ ".none") (p.toString ++ ".new"))
  attempt p "link with NUL" (IO.FS.hardLink "a\x00b" "c")
  IO.FS.removeFile l
  IO.setAccessRights p { user := { read := true } }
  attempt p "write to a read-only file" (IO.FS.writeFile p "no")
  IO.Prim.setAccessRights p 0o644
  IO.FS.writeFile p "yes\n"
  IO.print s!"after chmod {← IO.FS.readFile p}"
  attempt p "chmod of a missing file" (IO.Prim.setAccessRights (p.toString ++ ".none") 0o600)
  attempt p "chmod with NUL" (IO.Prim.setAccessRights "a\x00b" 0o600)
  IO.FS.removeFile p
  let (_, k) ← IO.FS.createTempFile
  let kd ← IO.FS.createTempDir
  IO.println s!"path:{k}"
  IO.println s!"path:{kd}"
  return 0

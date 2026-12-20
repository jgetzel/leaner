def tryIO (what : String) (act : IO String) : IO Unit := do
  try IO.println s!"{what}: {← act}"
  catch e => IO.println s!"{what}: error {e}"

def digest (b : ByteArray) : UInt64 := b.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037

def big (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := 88172645463325252
  for _ in [0:n] do
    x := x ^^^ (x <<< 13); x := x ^^^ (x >>> 7); x := x ^^^ (x <<< 17)
    b := b.push (x >>> 24).toUInt8
  return b

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | throw (IO.userError "FileIO: a scratch directory is the argument")
  let d : System.FilePath := dir
  IO.FS.createDirAll d
  let f := d / "a.txt"
  IO.FS.writeFile f "one\ntwo\nthree"
  tryIO "read" (IO.FS.readFile f)
  tryIO "lines" (do return toString (← IO.FS.lines f))
  IO.FS.withFile f .append fun h => h.putStr "\nfour\n"
  tryIO "append" (IO.FS.readFile f)
  tryIO "getLine" (IO.FS.withFile f .read fun h => do
    let a ← h.getLine; let b ← h.getLine
    let c ← h.getLine; let d ← h.getLine; let e ← h.getLine
    return s!"{a.quote} {b.quote} {c.quote} {d.quote} {e.quote}")
  tryIO "readWrite" (IO.FS.withFile f .readWrite fun h => do
    let a ← h.read 3
    h.rewind
    let b ← h.getLine
    h.putStr "XY"
    h.flush
    h.rewind
    return s!"{a.size} {b.quote} {(← h.readToEnd).quote}")
  tryIO "truncate" (IO.FS.withFile f .readWrite fun h => do
    discard <| h.read 4
    h.truncate
    h.rewind
    return (← h.readToEnd).quote)
  tryIO "writeNew" (IO.FS.withFile f .writeNew fun _ => return "created")
  tryIO "write over" (IO.FS.withFile f .write fun h => do h.putStr "fresh"; return "ok")
  tryIO "read short" (IO.FS.withFile f .read fun h => do
    let a ← h.read 100
    let b ← h.read 100
    return s!"{a.size} {b.size}")
  tryIO "read zero" (IO.FS.withFile f .read fun h => do return toString (← h.read 0).size)
  tryIO "tty" (IO.FS.withFile f .read fun h => do return toString (← h.isTty))
  let g := d / "b.bin"
  let bytes := ByteArray.mk #[0, 1, 2, 255, 254, 10, 0, 13, 10, 128]
  IO.FS.writeBinFile g bytes
  tryIO "bin" (do return toString (← IO.FS.readBinFile g).toList)
  tryIO "bin as text" (IO.FS.readFile g)
  tryIO "bin getLine" (IO.FS.withFile g .read fun h => do return s!"{(← h.getLine).utf8ByteSize}")
  let bad := [[97, 255, 122], [195], [226, 130], [244, 144, 128, 128], [128, 128, 120], [237, 160, 128], [128, 128, 128], [192, 175],
    [248, 136, 128, 128], [104, 195, 169, 255, 119, 195, 182], [97, 0, 98], [226, 130, 172, 0, 240, 159, 152, 128]]
  IO.FS.writeBinFile g (ByteArray.mk (bad.foldl (fun a l => a ++ l.toArray.push 10) #[]))
  tryIO "bad lines" (IO.FS.withFile g .read fun h => do
    let mut r : Array String := #[]
    for _ in bad do
      let l ← h.getLine
      r := r.push s!"{l.toList.map (·.toNat)}/{l.utf8ByteSize}/{l.length}"
    return toString r)
  tryIO "empty" (do IO.FS.writeFile (d / "e") ""; return toString (← IO.FS.readFile (d / "e")).length)
  let n := 10 * 1024 * 1024
  let src := big n
  let h := d / "big.bin"
  IO.FS.writeBinFile h src
  let back ← IO.FS.readBinFile h
  IO.println s!"big: {back.size} {digest back == digest src}"
  IO.FS.withFile h .read fun hd => do
    let mut tot := 0
    let mut dg : UInt64 := 0
    repeat
      let c ← hd.read 65537
      if c.isEmpty then break
      tot := tot + c.size
      dg := dg ^^^ digest c
    IO.println s!"big chunks: {tot} {dg != 0}"
  IO.FS.withFile (d / "big2.bin") .write fun hd => do
    for i in [0:100] do
      hd.write (src.extract (i * 1000) (i * 1000 + 99999))
  tryIO "big2" (do return toString (← IO.FS.readBinFile (d / "big2.bin")).size)
  let m := d / "missing.txt"
  tryIO "missing" (IO.FS.readFile m)
  tryIO "missing bin" (do return toString (← IO.FS.readBinFile m).size)
  tryIO "missing write" (IO.FS.withFile (d / "nodir" / "x") .write fun _ => return "?")
  tryIO "dir read" (IO.FS.readFile d)
  tryIO "dir write" (IO.FS.withFile d .write fun _ => return "?")
  tryIO "missing meta" (do return toString (← m.metadata).byteSize)
  tryIO "remove missing" (do IO.FS.removeFile m; return "?")
  tryIO "rename missing" (do IO.FS.rename m (d / "z"); return "?")
  tryIO "readDir missing" (do return toString (← m.readDir).size)
  tryIO "createDir exists" (do IO.FS.createDir d; return "?")
  tryIO "removeDir full" (do IO.FS.removeDir d; return "?")
  tryIO "nul in name" (IO.FS.readFile "a\x00b")
  tryIO "meta" (do
    let md ← f.metadata
    return s!"{md.byteSize} {repr md.type}")
  tryIO "meta dir" (do return s!"{repr (← d.metadata).type} {← d.isDir} {← f.isDir} {← m.pathExists} {← f.pathExists}")
  IO.FS.createDirAll (d / "sub" / "deep")
  IO.FS.writeFile (d / "sub" / "deep" / "x") "x"
  IO.FS.rename f (d / "sub" / "moved.txt")
  tryIO "moved" (IO.FS.readFile (d / "sub" / "moved.txt"))
  let names ← (d / "sub").readDir
  IO.println s!"readDir: {(names.map (·.fileName)).qsort (· < ·)}"
  let all ← (d / "sub").walkDir
  IO.println s!"walk: {(all.map (·.toString.length)).qsort (· < ·)}"
  IO.FS.removeDirAll (d / "sub")
  IO.println s!"after removeDirAll: {← (d / "sub").pathExists}"
  IO.FS.removeFile h
  IO.FS.removeFile (d / "big2.bin")
  IO.FS.removeFile g
  IO.FS.removeFile (d / "e")
  let lens := #[0, 1, 4095, 4096, 4097, 8191, 8192, 10000]
  IO.FS.withFile (d / "long.txt") .write fun o => do
    for n in lens do o.putStr ((String.ofList (List.replicate n 'x')) ++ "\n")
  tryIO "long lines" (IO.FS.withFile (d / "long.txt") .read fun hd => do
    let mut r : Array Nat := #[]
    for _ in lens do r := r.push (← hd.getLine).length
    return s!"{r} {(← hd.getLine).length}")
  tryIO "long lines read" (do return toString ((← IO.FS.lines (d / "long.txt")).map (·.length)))
  tryIO "many handles" (do
    let mut k := 0
    for _ in [0:3000] do
      k := k + (← IO.FS.withFile (d / "long.txt") .read fun hd => do return (← hd.read 10).size)
    return toString k)
  tryIO "locks" (IO.FS.withFile (d / "long.txt") .read fun hd => do
    hd.lock false
    let a ← hd.tryLock false
    hd.unlock
    let b ← IO.FS.withFile (d / "long.txt") .readWrite fun h2 => do
      h2.lock true
      let c ← hd.tryLock true
      h2.unlock
      return c
    return s!"{a} {b}")
  tryIO "cwd" (do return toString (decide ((← IO.currentDir).toString.length > 0)))
  tryIO "realPath" (do return toString ((← IO.FS.realPath (d / "." / "long.txt")) == (← IO.FS.realPath (d / "long.txt"))))
  tryIO "realPath missing" (do return (← IO.FS.realPath (d / "nope")).toString)
  tryIO "env set" (do return toString (← IO.getEnv "FILEIO_TEST_VAR"))
  tryIO "env missing" (do return toString (← IO.getEnv "FILEIO_TEST_NO_SUCH_VAR"))
  tryIO "env path" (do return toString ((← IO.getEnv "PATH").isSome))
  let t0 ← IO.monoNanosNow
  let t1 ← IO.monoNanosNow
  let ms ← IO.monoMsNow
  IO.println s!"clock: {decide (t0 ≤ t1)} {decide (ms > 0)}"
  let r ← IO.getRandomBytes 64
  let r2 ← IO.getRandomBytes 64
  IO.println s!"random: {r.size} {r2.size} {r != r2} {(← IO.getRandomBytes 0).size}"
  let p ← IO.appPath
  IO.println s!"appPath: {p.fileName.isSome}"
  IO.FS.removeDirAll d
  IO.println s!"done: {← d.pathExists}"
  IO.eprintln "stderr line"
  return 0

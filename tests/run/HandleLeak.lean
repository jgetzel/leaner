@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

def round (d : System.FilePath) (k : Nat) : IO String := do
  let f := d / "h.txt"
  IO.FS.withFile f .write fun h => do
    for i in [0:50] do h.putStrLn s!"line {i} of round {k}"
    h.write (ByteArray.mk #[65, 66, 10])
  let h ← IO.FS.Handle.mk f .append
  h.putStr s!"unflushed {k}\n"
  let g ← IO.FS.Handle.mk f .read
  let mut n := 0
  repeat
    let l ← g.getLine
    if l.isEmpty then break
    n := n + l.length
  let all ← IO.FS.withFile f .read fun h => do
    let a ← h.read 7
    let b ← h.readToEnd
    return s!"{a.size} {b.length}"
  let rw ← IO.FS.withFile f .readWrite fun h => do
    let a ← h.getLine
    h.putStr "XY"
    h.rewind
    return s!"{a.length} {(← h.read 10).size}"
  let miss ← try discard (IO.FS.Handle.mk (d / "missing" / "x") .read); pure "opened" catch e => pure s!"{e}"
  return s!"{n} {all} {rw} {miss} {(← IO.FS.readFile f).length}"

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | throw (IO.userError "HandleLeak: a scratch directory is the argument")
  let d : System.FilePath := dir
  IO.FS.createDirAll d
  IO.println (← round d 0)
  let a ← liveBlocks
  IO.println (← round d 1)
  let b ← liveBlocks
  IO.println (← round d 2)
  let c ← liveBlocks
  IO.FS.removeDirAll d
  IO.println s!"leak {(b : Int) - a} {(c : Int) - b}"
  return 0

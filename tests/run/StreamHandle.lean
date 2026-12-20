@[noinline] def emit (s : IO.FS.Stream) (n : Nat) : IO Unit := do
  for i in [0:n] do s.putStr s!"line {i}\n"
  s.write "bytes\n".toUTF8
  s.flush

@[noinline] def drain (s : IO.FS.Stream) : IO (Nat × Nat) := do
  let mut lines := 0
  let mut bytes := 0
  repeat
    let l ← s.getLine
    if l.isEmpty then break
    lines := lines + 1
    bytes := bytes + l.utf8ByteSize
  let rest ← s.read 16
  return (lines, bytes + rest.size)

@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline] def round (f : System.FilePath) : IO Unit := do
  IO.FS.withFile f .write fun h => emit (IO.FS.Stream.ofHandle h) 300
  let (l, b) ← IO.FS.withFile f .read fun h => drain (IO.FS.Stream.ofHandle h)
  IO.println s!"lines {l} bytes {b}"
  let tty ← IO.FS.withFile f .read fun h => (IO.FS.Stream.ofHandle h).isTty
  IO.println s!"tty {tty}"
  IO.FS.withFile f .read fun h => do
    let s := IO.FS.Stream.ofHandle h
    let a ← s.read 5
    let line ← s.getLine
    IO.print s!"read {a.size} then {line}"

def main (args : List String) : IO UInt32 := do
  let [f] := args | return 1
  round f
  let a ← liveBlocks
  round f
  let b ← liveBlocks
  IO.println s!"leak {b - a}"
  return 0

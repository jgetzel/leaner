def bufStream (r : IO.Ref IO.FS.Stream.Buffer) : IO.FS.Stream := IO.FS.Stream.ofBuffer r

@[noinline] def captureOut (act : IO Unit) : IO String := do
  let r ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let old ← IO.setStdout (bufStream r)
  try act finally let _ ← IO.setStdout old
  return String.fromUTF8! (← r.get).data

@[noinline] def captureErr (act : IO Unit) : IO String := do
  let r ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let old ← IO.setStderr (bufStream r)
  try act finally let _ ← IO.setStderr old
  return String.fromUTF8! (← r.get).data

@[extern "hpl_live_blocks"] opaque liveBlocks : IO Nat

@[noinline] def round (i : Nat) : IO Unit := do
  let s ← captureOut (IO.println s!"round {i}")
  let e ← captureErr (IO.eprintln s!"err {i}")
  let t ← captureErr do
    let k := (← IO.monoNanosNow) * 0 + i
    if dbgTrace s!"trace {k}" (fun _ => k) == 0 then IO.print ""
  if s.length + e.length + t.length == 0 then IO.println "empty"

def main : IO UInt32 := do
  let i ← IO.getStdin
  let first ← i.getLine
  IO.print s!"first {first}"
  let b ← i.read 5
  IO.println s!"read {b.size} {String.fromUTF8! b}"
  try i.flush; IO.println "flush ok" catch e => IO.println s!"flush: {e}"
  IO.println s!"tty {← i.isTty}"
  let mut n := 0
  let mut bytes := 0
  repeat
    let l ← (← IO.getStdin).getLine
    if l.isEmpty then break
    n := n + 1
    bytes := bytes + l.utf8ByteSize
  IO.println s!"lines {n} bytes {bytes}"
  IO.println s!"end {(← i.getLine).length} {(← i.getLine).length} {(← i.read 4).size}"
  let s ← captureOut do
    IO.println "captured line"
    IO.print "no newline"
  IO.println s!"out [{s}]"
  let e ← captureErr (IO.eprintln "captured err")
  IO.println s!"err [{e}]"
  IO.eprintln "real err"
  let tm ← captureErr do
    let v ← timeit "timed" (pure (n + 41))
    IO.println s!"timed value {v}"
  IO.println s!"timeit [{tm.startsWith "timed "} {tm.endsWith "s\n"}]"
  let dt ← captureErr do
    let k := (← IO.monoNanosNow) * 0 + n
    IO.println s!"traced {dbgTrace s!"trace {k}" fun _ => k + 1}"
  IO.println s!"dbgTrace [{dt}]"
  let pn ← captureErr do
    let k := (← IO.monoNanosNow) * 0 + n
    IO.println s!"panicked {(#[1, 2, 3] : Array Nat)[k + 7]!}"
  IO.println s!"panic [{pn}]"
  let r ← IO.mkRef ({ data := "alpha\nbeta\n".toUTF8 } : IO.FS.Stream.Buffer)
  let oldIn ← IO.setStdin (bufStream r)
  let a ← (← IO.getStdin).getLine
  let b ← (← IO.getStdin).getLine
  let _ ← IO.setStdin oldIn
  IO.print s!"buffer {a}{b}"
  IO.println s!"back {(← (← IO.getStdin).getLine).length}"
  let t ← captureOut do
    let tk ← IO.asTask (do
      IO.println "task to stdout"
      let mine ← captureOut (IO.println "task captured")
      return mine)
    match ← IO.wait tk with
    | .ok m => IO.println s!"task gave [{m}]"
    | .error err => IO.println s!"task error {err}"
  IO.println s!"main captured [{t}]"
  let (io, ir) ← IO.FS.withIsolatedStreams (do IO.println "iso out"; IO.eprintln "iso err"; return n + 7)
  IO.println s!"isolated [{io}] {ir}"
  let (jo, jr) ← IO.FS.withIsolatedStreams (isolateStderr := false) (do IO.println "iso out only"; IO.eprintln "iso err passes"; return n)
  IO.println s!"isolated out [{jo}] {jr}"
  let it ← IO.asTask (IO.FS.withIsolatedStreams (do IO.println "task iso"; IO.eprint "task iso err"; return n + 8))
  match ← IO.wait it with
  | .ok (to, tr) => IO.println s!"task isolated [{to}] {tr}"
  | .error err => IO.println s!"task isolated error {err}"
  let so ← IO.getStdout
  so.putStr "direct put\n"
  so.write "direct write\n".toUTF8
  so.flush
  IO.println s!"stdout tty {← so.isTty}"
  try let l ← so.getLine; IO.println s!"stdout getLine {l}" catch e => IO.println s!"stdout getLine: {e}"
  try let b ← so.read 3; IO.println s!"stdout read {b.size}" catch e => IO.println s!"stdout read: {e}"
  let se ← IO.getStderr
  se.putStr "direct err\n"
  se.write "direct err write\n".toUTF8
  se.flush
  try let b ← se.read 3; IO.println s!"stderr read {b.size}" catch e => IO.println s!"stderr read: {e}"
  for k in [0:200] do round k
  let l1 ← liveBlocks
  for k in [200:400] do round k
  let l2 ← liveBlocks
  IO.println s!"leak {l2 - l1}"
  try i.putStr "x"; IO.println "write ok" catch e => IO.println s!"write: {e}"
  return 0

def big : String := String.ofList (List.replicate 5000 'x')

def pick (xs : Array Nat) (i : Nat) : Nat := xs[i]!

@[noinline] def boom (n : Nat) : Nat := if n > 100 then panic! "too big" else n + 1

def console (args : List String) : IO UInt32 := do
  IO.println "start"
  IO.eprintln "to stderr"
  IO.print "no newline yet "
  IO.println s!"args={args.length} {args}"
  let out ← IO.getStdout
  out.putStr "via stream\n"
  out.write "bytes\n".toUTF8
  out.flush
  IO.println s!"tty={← out.isTty}"
  IO.println big
  IO.print s!"{big}\nrest one\nrest two\nkept "
  for i in [0:300] do
    IO.println s!"line {i}"
  IO.println s!"pick={pick #[1, 2, 3] (args.length + 7)}"
  IO.println s!"boom={boom (args.length * 1000)}"
  IO.println (dbgTraceIfShared "s" "unshared")
  (← IO.getStderr).putStr "err stream\n"
  IO.print "tail without newline"
  return 3

def main (args : List String) : IO UInt32 := do
  match args with
  | ["err"] =>
    IO.println "before"
    throw (IO.userError "bad thing")
  | ["exit"] =>
    IO.print "partial "
    IO.println "flushed"
    IO.Process.exit 7
  | ["read"] =>
    let out ← IO.getStdout
    try
      let l ← out.getLine
      IO.println s!"read {l}"
    catch e => IO.println s!"error: {e}"
    try
      let b ← out.read 4
      IO.println s!"read {b.size}"
    catch e => IO.println s!"error: {e}"
    return 0
  | _ => console args

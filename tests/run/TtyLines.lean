def main : IO UInt32 := do
  let h ← IO.FS.Handle.mk "/dev/tty" .write
  h.putStr "h1\nh2 tail"
  IO.eprint "[e1]"
  h.putStr " more\n"
  IO.eprint "[e2]"
  h.putStr "no newline"
  IO.eprint "[e3]"
  h.flush
  IO.eprint "[e4]"
  h.putStr (String.ofList (List.replicate 5000 'x') ++ "\nlong tail")
  IO.eprint "[e5]"
  h.putStr "\n"
  IO.print "prompt> "
  IO.eprint "[e6]"
  let l ← (← IO.getStdin).getLine
  IO.eprint s!"[read {String.ofList (l.toList.filter (· != '\n'))}]"
  IO.println "done"
  return 0

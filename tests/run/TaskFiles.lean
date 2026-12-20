def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  let at_ (n : String) : System.FilePath := ⟨dir ++ "/" ++ n⟩
  let sharedP := at_ "shared"
  let ps := (List.range 16).map fun i => (i, at_ s!"f{i}", at_ s!"g{i}")
  let shared ← IO.FS.Handle.mk sharedP .write
  let ts ← ps.mapM fun (i, p, g) => IO.asTask do
    IO.FS.withFile p .write fun h => do
      for j in [0:200] do h.putStrLn s!"line {i} {j}"
    let d ← IO.FS.Handle.mk g .write
    d.putStr s!"pending {i}"
    for j in [0:50] do shared.putStrLn s!"shared {i} {j}"
    return (← IO.FS.readFile p).length
  let mut n := 0
  for t in ts do
    match ← IO.wait t with
    | .ok v => n := n + v
    | .error e => IO.println s!"error {e}"
  shared.flush
  IO.println s!"read {n}"
  let lines := (← IO.FS.lines sharedP).qsort (· < ·)
  IO.println s!"shared {lines.size}"
  for l in lines do IO.println l
  for (_, _, g) in ps do IO.println (← IO.FS.readFile g)
  return 0

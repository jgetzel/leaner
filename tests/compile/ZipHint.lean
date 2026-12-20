import Leaner.Annot.Expect
structure St where
  out : String := ""
  n : Nat := 0

abbrev M := ReaderT Nat (StateT St (Except String))

def line (s : String) : M Unit := modify fun st => { st with out := st.out ++ s ++ "\n", n := st.n + 1 }

def v (x : Nat) : String := s!"x_{x}"

@[noinline, expect emitted, c "___hpl__pull__[0-9]+___hpl__fuse__[0-9]+___hpl__t(___hpl__f[0-9a-f]+)?___hpl_in_tests_compile_ZipHint___hpl_u\\("] def sets (x : Nat) (fs : List Nat) : M Unit := do
  line s!"{v x} = alloc({fs.length});"
  for (y, i) in fs.zip (List.range fs.length) do line s!"set({v x}, {i}, {v y});"

@[noinline, expect emitted] def pairSum (a : Array (Nat × Nat)) : Nat := a.foldl (fun s (p, q) => s + p * q) 0

@[expect run] def main : IO Unit := do
  let n := (← IO.getEnv "N").getD "" |>.length
  match ((sets 7 [3, 1, 4 + n, 1000000 + n]).run 0).run {} with
  | .ok (_, st) => IO.print st.out; IO.println st.n
  | .error e => IO.println e
  IO.println (pairSum #[(1, 2), (3, 4 + n), (5, 6)])

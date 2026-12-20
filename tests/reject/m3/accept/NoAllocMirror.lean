import Leaner.Annot.Expect
import Leaner.Annot
import Leaner.Annot.NoAlloc
inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)
@[noinline, no_alloc, expect decl] def mirror (t : unique T) : unique T :=
  match t with
  | .leaf => .leaf
  | .node l v r => .node (mirror r) (v + 1) (mirror l)
def T.build : Nat → UInt64 → T
  | 0, _ => .leaf
  | n + 1, v => .node (T.build n (2 * v)) v (T.build n (2 * v + 1))
def T.sum : T → UInt64
  | .leaf => 0
  | .node l v r => l.sum + 3 * v + 7 * r.sum

@[expect run,
  twin "unique " ", no_alloc" under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "reuse=unique" under "--report"]
def main : IO Unit := do
  let t := T.build 10 1
  IO.println s!"{t.sum} {(mirror (copy t)).sum} {(mirror (mirror (copy (T.build 4 5)))).sum}"

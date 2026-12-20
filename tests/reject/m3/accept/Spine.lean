import Leaner.Annot.Expect
import Leaner.Annot
@[noinline, expect decl] def rev (l : unique (List UInt64)) (acc : unique (List UInt64)) : unique (List UInt64) :=
  match l with
  | [] => acc
  | x :: xs => rev xs ((x + 1) :: acc)
inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)
@[noinline, expect decl] def mirror (t : unique T) : unique T :=
  match t with
  | .leaf => .leaf
  | .node l v r => .node (mirror r) v (mirror l)
def T.sum : T → UInt64
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "\"fn\":\"rev\",.*\"record\":\"var\",.*\"state\":\"unique\",\"var\":\"x_0\"" under "--explain --json"]
def main : IO Unit := do
  let xs : List UInt64 := [1, 2, 3]
  IO.println s!"{rev (copy xs) (copy [])} {xs} {(mirror (.node (.node (copy .leaf) 1 (copy .leaf)) 2 (copy .leaf))).sum}"

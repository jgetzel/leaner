import Leaner.Annot.Expect

inductive T where
  | leaf
  | node (l r : T)

inductive C where
  | a
  | b (n : Nat)
  | c
with
  @[computed_field] h : C → UInt64
    | .a => 1
    | .b n => n.toUInt64 + 2
    | .c => 3

inductive E where
  | x | y | z
  deriving BEq, Ord

@[noinline] def tIdx (t : T) : Nat := t.ctorIdx
@[noinline] def tMat (t : T) : Nat := match t with | .leaf => 0 | .node .. => 1

@[noinline] def cIdx (v : C) : Nat := v.ctorIdx
@[noinline] def cMat (v : C) : Nat := match v with | .a => 0 | .b .. => 1 | .c => 2
@[noinline] def mkC (i : Nat) : C := if i % 3 == 0 then .a else if i % 3 == 1 then .b i else .c

@[noinline] def eIdx (e : E) : Nat := e.ctorIdx + (match e with | .x => 10 | .y => 20 | .z => 30)
@[noinline] def mkE (i : Nat) : E := if i % 3 == 0 then .x else if i % 3 == 1 then .y else .z

@[expect run]
def main : IO Unit := do
  let t := T.node .leaf .leaf
  IO.println s!"{tIdx t} {tMat t} {tIdx .leaf} {tMat .leaf}"
  for i in [0:6] do
    let v := mkC i
    IO.println s!"{cIdx v} {cMat v} {v.h}"
  for i in [0:4] do
    IO.println s!"{eIdx (mkE i)} {mkE i == mkE (i+1)} {mkE i == mkE (i+3)} {repr (compare (mkE i) (mkE (i+1)))}"

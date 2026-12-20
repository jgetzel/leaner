import Leaner.Annot.Expect
inductive T | leaf | node (l r : T)

def T.size : T → Nat | .leaf => 1 | .node l r => l.size + r.size + 1

@[noinline, expect decl, c "#_k[0-9]* = " ≤ 250] def big (k : Nat) : Nat :=
  let t1 := T.node .leaf .leaf
  let t2 := T.node t1 t1
  let t3 := T.node t2 t2
  let t4 := T.node t3 t3
  let t5 := T.node t4 t4
  let t6 := T.node t5 t5
  let t7 := T.node t6 t6
  let t8 := T.node t7 t7
  let t9 := T.node t8 t8
  let t10 := T.node t9 t9
  let t11 := T.node t10 t10
  let t12 := T.node t11 t11
  let t13 := T.node t12 t12
  let t14 := T.node t13 t13
  let t15 := T.node t14 t14
  let t16 := T.node t15 t15
  let t17 := T.node t16 t16
  let t18 := T.node t17 t17
  let t19 := T.node t18 t18
  let t20 := T.node t19 t19
  t20.size + k

@[expect run] def main : IO Unit := IO.println (big 0)

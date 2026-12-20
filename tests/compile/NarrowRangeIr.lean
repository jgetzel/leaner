import Leaner.Annot.Expect
import Hpl.Pass.Narrow.Range

open Hpl Hpl.Narrow

@[expect elab]
def agrees (c : Ctx) (n : Nat) : Bool :=
  let r := c.expand.rel
  (List.range n).all fun x =>
    let u := ubsIn r [(x, 0)]
    c.relative [(x, 0)] == u &&
      c.bound x == (u.filterMap fun (y, d) => c.maxv[y]?.map fun m => (Int.ofNat m + d).toNat).min?

def neg : Ctx := (((({ bits := 64 } : Ctx).setMax 4 2).addRel 3 4 (-5)).addRel 2 3 4).addRel 1 2 0

#guard agrees neg 5 && neg.bound 1 == some 1 && neg.bound 3 == some 0
#guard ((neg.addRel 0 1 0).bound 0).isNone
#guard agrees ((neg.addRel 4 1 (-2)).setMax 4 15) 5
#guard agrees ((neg.addRel 1 4 (-8)).meet (neg.setMax 4 20)) 5
#guard agrees ((neg.putRel 2 [(4, 2)]).addRel 3 2 (-7)) 5

def joinAt (p : Var) (js : List (Ctx × Var)) : Ctx :=
  ((jpCtx `probe { bits := 64 } 0 [(p, .nat)] .unreachable (js.map fun (c, x) => (c, [x]))).run' { next := 100 }).getD { bits := 64 }

def chain (n : Nat) : Ctx := Id.run do
  let mut c := ({ bits := 64 } : Ctx).setMax 0 12
  for i in [0:n] do
    c := joinAt (i+1) [(c.addRel (i+50) i (Int.ofNat i + 1), i+50), (c, i)]
  return c

def long := chain 12

#guard long.tails.links.length == 12 && long.rel.isEmpty && long.bound 12 == some 90
#guard agrees long 13
#guard agrees (long.setMax 2 1) 13
#guard agrees (long.addRel 3 2 (-5)) 13
#guard agrees ((long.addRel 13 12 (-7)).addRel 14 13 2) 15
#guard agrees (long.meet (long.setMax 3 2)) 13
#guard agrees (joinAt 13 [(long, 12), (long, 11)]) 14
#guard (joinAt 5 [(neg, 3), (neg, 3)]).relative [(5, 0)] |>.contains (3, 0)

def raw : Ctx := { bits := 64, rel := {(1, [(2, -3)])}, into := {(2, [1])}, maxv := {(2, 9)} }

#guard raw.bound 1 == some 6
#guard agrees (raw.addRel 3 2 3) 4

def joinMany (js : List (Ctx × List Var)) : Ctx :=
  ((jpCtx `probe { bits := 64 } 0 [(13, .nat), (14, .nat), (15, .nat)] .unreachable js).run' { next := 100 }).getD { bits := 64 }

def arms : List (Ctx × List Var) := [
  (((long.addRel 16 12 3).addRel 17 12 (-2)).addRel 18 3 8, [16, 17, 18]),
  (long, [12, 12, 5]),
  (long.addRel 19 12 4, [12, 19, 5])]

def dense (js : List (Ctx × List Var)) : Ctx := Id.run do
  let (c, xs) :: rest := js | return { bits := 64 }
  let mut m := rest.foldl (fun m (d, _) => m.meet d.expand) c.expand
  for i in [:xs.length] do
    let l := rest.foldl (fun l (d, ys) => meetRel l (ubsIn d.expand.rel [(ys[i]!, 0)]))
      (ubsIn c.expand.rel [(xs[i]!, 0)])
    unless l.isEmpty do m := m.putRel (13 + i) l
    let ms := js.filterMap fun (d, ys) => d.bound ys[i]!
    if ms.length == js.length then m := m.setMax (13 + i) (ms.foldl max 0)
  return m

def equalRows (a b : Ctx) : Bool :=
  let xs := List.range 20
  xs.all fun x => a.bound x == b.bound x && xs.all fun y =>
    (a.relative [(x, 0)]).lookup y == (b.relative [(x, 0)]).lookup y

#guard agrees (joinMany arms) 20
#guard (joinMany arms).tails.links.length ≥ 14
#guard equalRows (joinMany arms) (dense arms)
#guard equalRows (joinMany arms.reverse) (dense arms)

def directOnly : Ctx :=
  (List.range 100).foldl (fun c x => c.setMax x (x * x)) ({ bits := 64 } : Ctx)

#guard directOnly.levels.isEmpty && directOnly.bound 12 == some 144
#guard agrees ((directOnly.addRel 10 5 1).setMax 5 900) 24
#guard agrees ((directOnly.addRel 10 5 1).putRel 10 []) 24
#guard agrees (((directOnly.addRel 8 0 5).addRel 7 8 2).setMax 0 2) 12

def addSite (k : Code) : Code := .let 2 .nat false (.prim `Nat.add [0, 1]) k

def comparisons : Code :=
  .jp 0 [] {} (.let 3 .bool false (.prim `Nat.decLt [2, 1]) (.ret 3))
    (.cases 0 [(0, .let 4 .bool false (.prim `Nat.decEq [0, 2]) (.ret 4))]
      (some (.let 5 .bool false (.prim `Nat.decLe [2, 1]) (.jmp 0 []))))

def branches : Code := .cases 1 [(0, .ret 2), (1, addSite comparisons)] (some (.dec 2 .unreachable))

#guard (CmpUses.collect branches).atLet 2 comparisons == some [1, 0, 1]
#guard (CmpUses.collect (addSite (.ret 0))).atLet 2 (.ret 0) == some []
#guard [.inc 2 1 comparisons, .dec 2 comparisons, .jmp 2 [2], .ret 2, .cases 2 [] none,
        .let 3 .nat false (.var 2) (.ret 1),
        .let 3 .bool false (.prim `Nat.decEq [2, 2]) (.ret 3),
        .let 3 .nat false (.prim `Nat.mul [2, 1]) (.ret 3)].all fun k =>
    (CmpUses.collect (addSite k)).atLet 2 k == none

def both := CmpUses.collect (.cases 0 [(0, addSite comparisons)] (some (addSite (.ret 2))))
#guard both.atLet 2 comparisons == some [1, 0, 1]
#guard both.atLet 2 (.ret 2) == none

def fan := (neg.addRel 1 4 3).addRel 2 4 100
#guard neg.levels.isEmpty && !fan.levels.isEmpty
#guard agrees fan 5 && agrees (fan.setMax 4 70) 5
#guard agrees (fan.addRel 1 2 (-3)) 5
#guard agrees ((fan.setMax 1 0).addRel 1 4 1) 5
#guard agrees (((fan.addRel 3 0 5).setMax 4 90).setMax 0 0) 5

def repeatedEdge : Ctx :=
  (({ bits := 64 } : Ctx).setMax 2 50).putRel 0 [(1, -4), (1, -7), (2, 8)]

#guard agrees (repeatedEdge.setMax 1 10) 3 && (repeatedEdge.setMax 1 10).bound 0 == some 3
#guard agrees (((repeatedEdge.setMax 1 10).setMax 1 100).addRel 0 1 (-9)) 3

def diamond : Ctx :=
  (((({ bits := 64 } : Ctx).addRel 0 1 4).addRel 0 2 2).addRel 1 3 (-3)).addRel 2 3 (-2)

#guard agrees (diamond.setMax 3 8) 4 && (diamond.setMax 3 8).bound 0 == some 8
#guard agrees (((diamond.setMax 3 8).setMax 2 3).setMax 3 1) 4
#guard agrees (((diamond.setMax 3 8).putRel 1 []).setMax 3 5) 4

def paths := (((long.addRel 13 12 (-7)).addRel 14 13 3).addRel 15 14 (-2)).addRel 16 15 4

#guard [[(12, 7), (11, -1)], [(13, 5), (12, 2), (14, -8)], [(15, -4)], [(16, 0)]].all fun seed =>
  paths.relative seed == ubsIn paths.expand.rel seed

def shared : Ctx :=
  let c : Ctx := {
    bits := 64
    maxv := {(0, 100), (1, 20), (2, 40), (4, 200)}
    vals := {(7, 1)}
    cmps := {(9, .le, 0, 1), (10, .le, 0, 2)} }
  (c.addRel 3 0 (-1)).addRel 3 4 0

def atJoin (k : Code) : Ctx :=
  let body := Code.let 21 .nat false (.call `probe [0]) (.ret 21)
  let st := (((go `probe).run shared (.jp 0 [] {} body k)).run { next := 100 }).2
  (st.selfCtxs.head?.map (·.1)).getD { bits := 64 }

def through (x : Operand) (j : JoinId) : Code := .cases x [(1, .jmp j [])] none

def nested : Ctx := atJoin <|
  .jp 1 [] {} (.jmp 0 [])
    (.cases 8 [(0, through 9 1), (1, through 10 1)] (some (through 9 0)))

#guard agrees nested 11 && nested.bound 0 == some 40 && nested.bound 3 == some 39
#guard nested.vals[7]? == some 1 && [8, 9, 10].all fun x => nested.vals[x]? == none
#guard !nested.rel.contains 0 && nested.rel[3]? == shared.rel[3]?

def unchanged : Ctx := atJoin (.cases 8 [(0, through 9 0)] (some (.jmp 0 [])))

#guard agrees unchanged 11 && unchanged.bound 0 == some 100 && unchanged.bound 3 == some 99
#guard !unchanged.rel.contains 0

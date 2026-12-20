import Leaner.Annot.Expect
import Hpl.Pass.RC
import Hpl.Pass.Unique
import Hpl.Pass.Unique.Facts
open Hpl Lean

@[expect elab] def pArg : ExtParam := { ty := .obj, borrow := false, erased := false }
def pushExt : ExtFn := { name := `Array.push, kind := ExtKind.standard "lean_array_push", params := [pArg, pArg], ret := .obj }

def direct : Code := .let 2 (.internal) false (.proj (.obj 0) 0) <| .let 3 (.internal) false (.prim `Array.push [1, 2]) <| .ret 3
def viaJp : Code := .jp 9 [(5, (.internal))] {} (.let 2 (.internal) false (.proj (.obj 0) 5) <| .let 3 (.internal) false (.prim `Array.push [1, 2]) <| .ret 3) (.jmp 9 [0])
def unused : Code := .let 2 (.internal) false (.lit (.nat 0)) <| .ret 2

def prog (k : Code) : Program := { decls := [{ name := `f, formals := [{ x := 0, tl := (.internal) }, { x := 1, tl := (.internal) }], ret := (.internal), body := k }], exts := [pushExt] }
def borrowedOf (k : Code) (projOwn : Bool := false) (uniq : List Var := []) : List Var :=
  ((RC.counts true (prog k) (fixed := fun _ => false) (projOwn := projOwn) (uniq := fun _ => uniq)).decls.head?.map
    (·.borrowed)).getD [99]

#guard borrowedOf direct == [0]
#guard borrowedOf viaJp == [0]
#guard borrowedOf direct (projOwn := true) == []
#guard borrowedOf direct (uniq := [0]) == []
#guard borrowedOf viaJp (uniq := [0]) == []
#guard borrowedOf unused == [0, 1]

private def projectionCycle (rev : Bool) : Bool :=
  let forward (f g : Name) : Decl :=
    { name := f, formals := [{ x := 0, tl := .internal }, { x := 1, tl := .internal }], ret := .internal
      body := .jp 9 [(2, .internal)] {} (.let 3 .internal false (.call g [2, 1]) (.ret 3)) (.jmp 9 [0]) }
  let back := forward `e `a
  let body := Code.let 4 .internal false (.proj (.obj 1) 0) <|
    .let 5 .internal false (.proj (.obj 0) 0) back.body
  let last := { back with body := body }
  let ds := [forward `a `b, forward `b `c, forward `c `d, forward `d `e, last]
  let need := (Unique.projNeeds { decls := if rev then ds.reverse else ds }).1
  ds.all fun d => need.getD (d.name, 0) [] == [0, 1] && (need.getD (d.name, 1) []).isEmpty

#guard projectionCycle false
#guard projectionCycle true

#guard Id.run do
  let leaf := Code.let 2 .internal false (.proj (.obj 7) 0) <|
    .let 3 .internal false (.op (.arr .push .obj) [2, 1]) (.ret 3)
  let tree := (List.range 7).foldr (fun i k =>
    .let (4 + 2 * i) .internal false (.proj (.obj i) 0) <|
    .let (5 + 2 * i) .internal false (.call `f [.of (4 + 2 * i), 1]) k) leaf
  let m := (Unique.modes (prog tree) fun _ => false).getD `f {}
  let paths := m.paths.getD 0 []
  return !m.excl.contains 1 && paths.any (·.fs == [7]) && paths.any (fun p => p.below && p.fs == [3, 2, 1])

private def deepBorrow (depth : Nat) (jump : Bool) : Bool :=
  let ty (n : Nat) : Ty.Lean :=
    (List.range n).foldl (fun k _ => .app ``Prod [] [k, .natTy]) .natTy
  let take : ExtFn := {
    name := `take, kind := .hpl "take" [.obj] .obj
    params := [pArg], ret := .obj, keys := some ([ty depth], .natTy) }
  let out := if jump then Code.jmp 0 [.of depth] else Code.ret (.of depth)
  let call := Code.let (depth + 1) .nat false (.prim take.name [0]) out
  let path := (List.range depth).foldr (fun i k =>
    .let (i + 1) (.stated (ty (depth - i - 1)) .obj) false (.proj (.obj 0) (.of i)) k) call
  let d : Decl := {
    name := `deepBorrow, formals := [{ x := 0, tl := .stated (ty depth) .obj }], ret := .nat
    body := if jump then .jp 0 [(depth + 2, .nat)] {} (.ret (.of (depth + 2))) path else path }
  let q := RC.counts true { decls := [d], exts := [take] } (reuse := false)
  q.decls.any fun f => f.body.any fun
    | .inc z _ k => z == depth && k.any fun
      | .let _ _ _ (.prim g _) _ => g == take.name
      | _ => catchall% false
    | _ => catchall% false

#guard deepBorrow 1 false
#guard deepBorrow 8 false
#guard deepBorrow 12 false
#guard deepBorrow 12 true

private def captureOrder (read := false) (hold := false) (nested := false) (useKeep := false)
    (again := false) (castArg := false) (castKeep := false) : List Name :=
  let key := Ty.Lean.app ``Prod [] [.natTy, .natTy]
  let cap := Place.TL.stated (.arrow .natTy .natTy) .obj
  let parent := Place.TL.stated key .obj
  let consume : ExtFn := {
    name := `consume, kind := .hpl "consume" [.obj] .obj
    params := [{ pArg with borrow := read }], ret := .obj
    keys := some ([.natTy], .natTy) }
  let out := if again then Code.let 5 .nat false (.op (.clo (.get 0)) [0]) <|
      .let 6 .nat false (.prim consume.name [5]) (.ret 6)
    else if useKeep then .cases 4 [(0, .ret 3)] (some (.ret 3)) else .ret 3
  let action := Code.let 3 .nat false (.prim consume.name [if nested then 2 else 1]) <|
    .let 4 .bool castKeep (.op (.clo .keep) [{ var := 0, cast := if castArg then some cap.ty else none }]) out
  let d : Decl := {
    name := `useCapture, formals := [{ x := 0, tl := cap, borrowed := hold }], ret := .nat
    body := .let 1 (if nested then parent else .nat) false (.op (.clo (.get 0)) [0])
      (if nested then .let 2 .nat false (.proj (.obj 0) 1) action else action) }
  let q := RC.counts true { decls := [d], exts := [consume] } (reuse := false)
  q.decls.flatMap fun f => f.body.collect fun
    | .dec 0 _ => [`release]
    | .let _ _ _ (.prim g _) _ => [g]
    | .let _ _ _ (.op (.clo .keep) _) _ => [cloKeepExt.name]
    | _ => catchall% []

#guard captureOrder == [`release, `consume]
#guard captureOrder (nested := true) == [`release, `consume]
#guard captureOrder (read := true) == [`consume, cloKeepExt.name, `release]
#guard captureOrder (hold := true) == [`consume, cloKeepExt.name]
#guard captureOrder (useKeep := true) == [`consume, cloKeepExt.name, `release]
#guard captureOrder (again := true) == [`consume, `release, `consume]
#guard captureOrder (castArg := true) == [`consume, cloKeepExt.name, `release]
#guard captureOrder (castKeep := true) == [`consume, cloKeepExt.name, `release]

private def sibling (depth : Nat) (jump : Bool) : Bool :=
  let ty (n : Nat) : Ty.Lean :=
    (List.range n).foldl (fun k _ => .app ``Prod [] [k, .natTy]) .natTy
  let cap := Place.TL.stated (.arrow .natTy .natTy) .obj
  let use : ExtFn := {
    name := `use, kind := .hpl "use" [.obj] .obj
    params := [pArg], ret := .obj, keys := some ([.natTy], .natTy) }
  let leaf := depth + 1
  let x := leaf + 1
  let out := if jump then Code.jmp 0 [.of leaf] else Code.ret (.of leaf)
  let call := Code.let x .nat false (.op (.clo (.get 1)) [0]) <|
    .let (x + 1) .nat false (.prim use.name [.of x]) <|
    .let (x + 2) .bool false (.op (.clo .keep) [0]) out
  let path := (List.range depth).foldr (fun i k =>
    .let (i + 2) (.stated (ty (depth - i - 1)) .obj) false (.proj (.obj 0) (.of (i + 1))) k) call
  let body := Code.let 1 (.stated (ty depth) .obj) false (.op (.clo (.get 0)) [0]) path
  let d : Decl := {
    name := `sibling, formals := [{ x := 0, tl := cap }], ret := .nat
    body := if jump then .jp 0 [(x + 3, .nat)] {} (.ret (.of (x + 3))) body else body }
  let q := RC.counts true { decls := [d], exts := [use] } (reuse := false)
  q.decls.any fun f => f.body.any fun
    | .inc z _ k => z == leaf && k.any fun
      | .dec 0 tail => tail.any fun
        | .let _ _ _ (.prim g _) _ => g == use.name
        | _ => catchall% false
      | _ => catchall% false
    | _ => catchall% false

#guard sibling 1 false
#guard sibling 12 false
#guard sibling 12 true

def t3 : AdtInfo :=
  { name := (.lean (.app `T3 [] [])), deep := true,
    ctors := [Layout.leanRec 0 [(.obj 0, .obj), (.obj 1, .obj), (.obj 2, .arr .u64)]] }
def wrBody : Code :=
  .let 2 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.proj (.obj 2) 0) <| .let 3 (.internal) false (.proj (.obj 0) 0) <| .let 4 (.internal) false (.proj (.obj 1) 0) <|
  .let 5 (.internal) false (.reset 3 0 [(0, 3), (1, 4), (2, 2)]) <| .let 6 ((.stated (.app ``Array [] [.u64Ty]) (.arr .u64))) false (.op (.arr .push .u64) [2, 1]) <|
  .let 7 ((.stated (.app `T3 [] []) (.adt (.lean (.app `T3 [] []))))) false (.reuse 5 0 3 0 0 false [(.obj 0, 3), (.obj 1, 4), (.obj 2, 6)]) <| .ret 7
def wr : Decl := { name := `wr, formals := [{ x := 0, tl := (.stated (.app `T3 [] []) (.adt (.lean (.app `T3 [] [])))) }, { x := 1, tl := .usize }], ret := (.stated (.app `T3 [] []) (.adt (.lean (.app `T3 [] [])))), body := wrBody }
def factsOf (ent : Bool) : Option Decl :=
  (Unique.facts { decls := [wr], adts := [t3] } (entryInferable := fun _ => ent)).prog.decls.head?

#guard (factsOf true).map (·.assumed) == some [0]
#guard (factsOf true).map (·.acomps) == some [(0, [false, false, true])]
#guard (factsOf true).any (·.uniq.contains 2)
#guard (factsOf false).map (·.acomps) == some []
#guard !(factsOf false).any (·.uniq.contains 2)

private def mixedModes (exported : Bool) (keep := false) (lend := false) (nonblocking := false) (inst := false) : List (List Var) :=
  let pair := Place.TL.stated (.app ``Prod [] [.natTy, .natTy]) .obj
  let ps : List Decl.Param := [{ x := 0, tl := .stated (.arrow .natTy .natTy) .obj }, { x := 1, tl := pair }, { x := 2, tl := pair }]
  let worker : Decl :=
    { name := `worker, formals := ps, ret := .nat
      body := .let 3 .nat false (.proj (.obj 0) 1) <|
        .let 4 .nat false (.proj (.obj 0) 2) <|
        .cases 4 [(0, .let 5 .nat false (.ap 0 [3]) (.ret 5))] (some (.ret 4)) }
  let dispatch : Decl :=
    { name := `dispatch, formals := ps.modify 1 ({ · with lent := lend }), ret := .nat, nonblocking
      body := .let 3 .nat false (.call `worker [0, 1, 2]) (.ret 3) }
  let caller : Decl :=
    { name := `caller, formals := ps.modify 1 ({ · with borrowed := keep }), ret := .nat
      body := .let 3 .nat false (.call `dispatch [0, 1, 2]) <|
        .let 4 .nat false (.call `dispatch [0, 1, 2]) (.ret 4) }
  let p : Program := { decls := [dispatch, worker, caller] }
  let transfers := Unique.transfersOf p (· == `caller)
  let result := RC.inferBorrow p (· == `caller) {} (outside := fun f => (exported || inst) && f == `dispatch) (transfers := transfers) (inst := fun f => inst && f == `dispatch)
  (result.decls.take 2).map (·.borrowed)

#guard mixedModes false == [[2], [2]]
#guard mixedModes true == [[2], [2]]
#guard mixedModes true (keep := true) == [[1, 2], [1, 2]]
#guard mixedModes true (inst := true) == [[2], [2]]
#guard mixedModes true (inst := true) (keep := true) == [[2], [2]]
#guard mixedModes false (lend := true) == [[1, 2], [1, 2]]
#guard mixedModes false (nonblocking := true) == [[1, 2], [1, 2]]

private def transferFields (e : Hpl.Expr) (ext : ExtFn) : List Var :=
  let arr := Ty.Lean.app ``Array [] [.natTy]
  let pair := Place.TL.stated (.app ``Prod [] [arr, .natTy]) .obj
  let worker : Decl :=
    { name := `transfer, formals := [{ x := 0, tl := pair }, { x := 1, tl := pair }], ret := .stated arr .obj
      body := .let 2 (.stated arr .obj) false (.proj (.obj 0) 0) <|
        .let 3 .nat false (.proj (.obj 1) 1) <|
        .let 4 (.stated arr .obj) false e (.ret 4) }
  let p : Program := { decls := [worker], exts := [ext] }
  let moves := Unique.transfersOf p (fun _ => false)
  [0, 1].filter fun x => moves.contains (worker.name, x)

#guard transferFields (.prim pushExt.name [2, 3]) pushExt == [0]
#guard transferFields (.prim `external [2, 3])
  { name := `external, kind := .hpl "external" [.obj, .obj] .obj, params := [pArg, { pArg with borrow := true }], ret := .obj } == [0]

private def retainedSound (r : Program) : Bool :=
  r.decls.all fun v => match RC.variantSource? v with
    | none => true
    | some f => r.decls.any fun d => d.name == f && v.body.nodeCount + v.params.length ≤ Inline.loopMax &&
        (v.lent.filter (!d.lent.contains ·)).any fun x => v.borrowed.contains x && !d.borrowed.contains x

private def retainedModes (hold := false) (direct := false) (lock := false)
    (mandatory := false) (one := false) (nonblocking := false) (lend := false)
    (unique := false) (fast := false) (large := false) : Bool := Id.run do
  let key := Ty.Lean.app ``Prod [] [.natTy, .natTy]
  let pair := Place.TL.stated key .obj
  let take : ExtFn := {
    name := `take, kind := .hpl "take" [.obj, .obj] .obj
    params := [pArg, pArg], ret := .obj, keys := some ([.natTy, .natTy], .natTy) }
  let must : ExtFn := {
    name := `must, kind := .hpl "must" [.obj] .obj
    params := [pArg], ret := .obj, keys := some ([key], .natTy) }
  let k := Code.let 4 .nat false (.prim take.name [2, 3]) (.ret 4)
  let k := if large then (List.range 100).foldr (fun i k => .let (7 + i) .nat false (.lit (.nat 0)) k) k else k
  let worker : Decl := {
    name := `worker, formals := [{ x := 0, tl := pair, lent := lend }, { x := 1, tl := pair, lent := lend }], ret := .nat, nonblocking
    made := if fast then [(`parent, .fast)] else []
    body := .let 2 .nat false (.proj (.obj 0) 0) <|
      .let 3 .nat false (.proj (.obj 1) 1) <|
      if mandatory then .let 5 .nat false (.prim must.name [0]) (.let 6 .nat false (.prim must.name [1]) k)
      else if one then .let 5 .nat false (.prim must.name [0]) k else k }
  let tail := Code.let 4 .nat false (.call worker.name [0, 1]) <|
    .let 5 .nat false (.call worker.name [2, 1]) (.ret 5)
  let caller : Decl := {
    name := `caller, formals := [{ x := 0, tl := pair, borrowed := hold }, { x := 1, tl := pair, borrowed := hold }, { x := 2, tl := pair, borrowed := hold }], ret := .nat
    body := if direct then tail else .let 3 .nat false (.call worker.name [0, 1]) tail }
  let taken := [`worker._hpl_lent]
  let p : Program := { decls := [worker, caller], exts := [take, must], taken }
  let fixed := fun f => f == caller.name || (lock && f == worker.name)
  let r := RC.counts true p (reuse := false) (fixed := fixed) (transfers := Unique.transfersOf p fixed)
    (uniq := fun g => if unique && g == worker.name then [0] else [])
  if !retainedSound r then return false
  if hold || lock || mandatory || nonblocking || lend || unique || fast || large then return r.decls.length == 2
  let some clone := r.decls[2]? | return false
  let some main := r.decls[1]? | return false
  let targets := main.body.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | _ => catchall% []
  let expected := if direct then [clone.name, worker.name] else [clone.name, if one then clone.name else worker.name, worker.name]
  let stale := { clone with name := `worker._hpl_lent, made := [] }
  let m := ({} : Unique.ModeSum).add (0, { fs := [1] }, true)
  let rows := Unique.modeRecords (r.withDecls [clone, stale]) (Std.HashMap.ofList [(worker.name, m)])
  let summary (g : Name) := s!"mode\t{g}\tx_0\texclusive\t1"
  return r.decls.length == 3 && clone.internal && !taken.contains clone.name && targets == expected &&
    rows.contains (summary clone.name) == (direct || one) && !rows.contains (summary stale.name) &&
    clone.borrowed == (if direct || one then [1] else [0, 1]) && r.decls[0]?.any (·.borrowed.isEmpty)

#guard retainedModes
#guard retainedModes (hold := true)
#guard retainedModes (direct := true)
#guard retainedModes (lock := true)
#guard retainedModes (mandatory := true)
#guard retainedModes (one := true)
#guard retainedModes (unique := true)
#guard retainedModes (fast := true)
#guard retainedModes (large := true)
#guard retainedModes (nonblocking := true)
#guard retainedModes (lend := true)

private def retainedRecursion (fresh : Bool) (hold := false) : Bool := Id.run do
  let key := Ty.Lean.listOf .natTy
  let list := Place.TL.stated key .obj
  let take : ExtFn := {
    name := `consume, kind := .hpl "consume" [.obj] .obj, params := [pArg], ret := .obj
    keys := some ([.natTy], .natTy) }
  let rebuild : ExtFn := {
    name := `rebuild, kind := .hpl "rebuild" [.obj] .obj, params := [pArg], ret := .obj
    keys := some ([key], key) }
  let loop := Code.let 5 .nat false (.call `walk [if fresh then 4 else 2]) (.ret 5)
  let cons := Code.let 1 .nat false (.proj (.obj 0) 0) <|
    .let 2 list false (.proj (.obj 1) 0) <|
    .let 3 .nat false (.prim take.name [1]) <|
    if fresh then .let 4 list false (.prim rebuild.name [2]) loop else loop
  let walk : Decl := {
    name := `walk, formals := [{ x := 0, tl := list }], ret := .nat
    body := .cases 0 [(0, .let 6 .nat false (.lit (.nat 0)) (.ret 6)), (1, cons)] none }
  let caller : Decl := {
    name := `caller, formals := [{ x := 0, tl := list, borrowed := hold }], ret := .nat
    body := .jp 0 [] {} (.let 2 .nat false (.call walk.name [0]) (.ret 2))
      (.let 1 .nat false (.call walk.name [0]) (.jmp 0 [])) }
  let p : Program := { decls := [walk, caller], exts := [take, rebuild] }
  let fixed := fun g => g == caller.name
  let r := RC.counts true p (reuse := false) (fixed := fixed) (transfers := Unique.transfersOf p fixed)
  if !retainedSound r then return false
  if hold && !fresh then return r.decls.length == 2
  let some clone := r.decls[2]? | return false
  let calls (d : Decl) := d.body.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | _ => catchall% []
  return r.decls.length == 3 && clone.borrowed == [0] &&
    calls clone == [if fresh then walk.name else clone.name] &&
    r.decls[0]?.any (fun f => f.borrowed.isEmpty && calls f == [walk.name]) &&
    r.decls[1]?.any fun f => (calls f).contains clone.name && (calls f).contains walk.name != hold

#guard retainedRecursion false
#guard retainedRecursion true
#guard retainedRecursion false (hold := true)
#guard retainedRecursion true (hold := true)

private def retainedChain (hop : Bool) (large := false) (mid := false) : Bool := Id.run do
  let pair := Place.TL.stated (.app ``Prod [] [.natTy, .natTy]) .obj
  let take : ExtFn := {
    name := `take, kind := .hpl "take" [.obj] .obj, params := [pArg], ret := .obj
    keys := some ([.natTy], .natTy) }
  let worker : Decl := {
    name := `worker, formals := [{ x := 0, tl := pair }], ret := .nat
    body := (if large then (List.range 100).foldr (fun i k => .let (7 + i) .nat false (.lit (.nat 0)) k) else id) <|
      .let 1 .nat false (.proj (.obj 0) 0) <| .let 2 .nat false (.prim take.name [1]) (.ret 2) }
  let middle : Decl := {
    name := `middle, formals := [{ x := 0, tl := pair }], ret := .nat
    body := .let 1 .nat false (.call worker.name [0]) (.ret 1) }
  let dispatch : Decl := {
    name := `dispatch, formals := [{ x := 0, tl := pair }], ret := .nat
    body := .let 1 .nat false (.call (if mid then middle.name else worker.name) [0]) (.ret 1) }
  let callee := if hop then dispatch.name else worker.name
  let caller : Decl := {
    name := `caller, formals := [{ x := 0, tl := pair }], ret := .nat
    body := .let 1 .nat false (.call callee [0]) <| .let 2 .nat false (.call callee [0]) (.ret 2) }
  let p : Program := { decls := [worker, dispatch, caller] ++ (if mid then [middle] else []), exts := [take] }
  let fixed := fun g => g == caller.name
  let r := RC.counts true p (reuse := false) (fixed := fixed) (transfers := Unique.transfersOf p fixed)
  if !retainedSound r then return false
  let calls (d : Decl) := d.body.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | _ => catchall% []
  let named (n : Name) := r.decls.find? (·.name == n)
  let lentOf (n : Name) := r.decls.find? fun d => RC.variantSource? d == some n
  if large then return r.decls.length == p.decls.length
  let some w := named worker.name | return false
  let some d := named dispatch.name | return false
  let some c := named caller.name | return false
  let some w' := lentOf worker.name | return false
  let entries := if hop then [lentOf dispatch.name] else []
  let viaLent := if let some d' := lentOf dispatch.name then calls d' == [w'.name] && d'.borrowed == [0] else false
  return r.decls.length == 4 + entries.length && w.borrowed.isEmpty && d.borrowed.isEmpty && w'.borrowed == [0] &&
    calls d == [worker.name] && (if hop then viaLent && entries.all (·.any (calls c == [·.name, callee]))
      else calls c == [w'.name, worker.name] && (lentOf dispatch.name).isNone)

#guard retainedChain false
#guard retainedChain true
#guard retainedChain true (large := true)
#guard retainedChain true (large := true) (mid := true)

private def retainedMutual : Bool := Id.run do
  let list := Place.TL.stated (Ty.Lean.listOf .natTy) .obj
  let take : ExtFn := {
    name := `consume, kind := .hpl "consume" [.obj] .obj, params := [pArg], ret := .obj
    keys := some ([.natTy], .natTy) }
  let walk (self other : Name) : Decl := {
    name := self, formals := [{ x := 0, tl := list }], ret := .nat
    body := .cases 0 [(0, .let 6 .nat false (.lit (.nat 0)) (.ret 6)),
      (1, .let 1 .nat false (.proj (.obj 0) 0) <| .let 2 list false (.proj (.obj 1) 0) <|
        .let 3 .nat false (.prim take.name [1]) <| .let 5 .nat false (.call other [2]) (.ret 5))] none }
  let caller : Decl := {
    name := `caller, formals := [{ x := 0, tl := list }], ret := .nat
    body := .jp 0 [] {} (.let 2 .nat false (.call `walkA [0]) (.ret 2))
      (.let 1 .nat false (.call `walkA [0]) (.jmp 0 [])) }
  let p : Program := { decls := [walk `walkA `walkB, walk `walkB `walkA, caller], exts := [take] }
  let fixed := fun g => g == caller.name
  let r := RC.counts true p (reuse := false) (fixed := fixed) (transfers := Unique.transfersOf p fixed)
  if !retainedSound r then return false
  let calls (d : Decl) := d.body.collect fun
    | .let _ _ _ (.call g _) _ => [g]
    | _ => catchall% []
  let lentOf (n : Name) := r.decls.find? fun d => RC.variantSource? d == some n
  let some a := lentOf `walkA | return false
  let some b := lentOf `walkB | return false
  return r.decls.length == 5 && calls a == [b.name] && calls b == [a.name] && a.borrowed == [0] && b.borrowed == [0] &&
    (r.decls.take 2).all fun d => d.borrowed.isEmpty && calls d == [if d.name == `walkA then `walkB else `walkA]

#guard retainedMutual

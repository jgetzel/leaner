import Leaner.Annot.Expect
import Hpl.Front.Import.Monad
import Hpl.Front.Import.Lty
import Hpl.Front.Import.Code
import Hpl.Pass.Drop
import Hpl.Pass.Kjp
import Hpl.Pass.RC
import Hpl.Pass.Unbox.Conv
import Hpl.Pass.Unbox.Facts
import Hpl.Pass.Realize

open Hpl

namespace ValueFieldKeysIr

@[expect elab]
def data : Ty.Data := ⟨`Entry, 2, [[], [(.obj 0, .var 0), (.obj 1, .var 1)]]⟩

def owner : Ty.Lean := .app `Entry [] [.const ``Int8, .natTy]
def datas := Ty.Data.index [data]
def fields (t : Ty) : List (Slot × Ty) := [(.obj 1, .obj), (.obj 0, t)]
def record (t : Ty) := Ty.struct (.tuple (.lean owner)) (Layout.structRec 1 (fields t))
def sum : AdtInfo :=
  { name := .lean owner, byValue := true, deep := true
    ctors := [Layout.leanRec 0 [], Layout.leanRec 1 (fields .obj)] }

def cx : Unbox.Ctx :=
  { decl := `test, sigs := {}, workers := {}, exts := {}, ret := .obj, word := 64, datas, adts := adtMap [sum] }

def unused (lay : Ty) (k : Ty.Lean) (v : Unused) : Option (List Ty.Lean) := do
  let (_, st) ← (Unbox.emitUnused k lay 2 v cx { next := 0 }).toOption
  return st.pre.toList.map (·.2.1.key)

def unusedFields : List (Ty × Unused) := [(.obj, .lit .erased), (.obj, .lit .erased)]

#guard unused (record .obj) .anyTy (.mk unusedFields) == some [.natTy, .const ``Int8, .anyTy]
#guard unused (.sum sum.name) owner (.vmk 1 unusedFields) == some [.natTy, .const ``Int8, owner]
#guard unused (.sum sum.name) .erasedTy (.vmk 1 unusedFields) == none
#guard unused (.sum sum.name) owner (.vmk 0 unusedFields) == none
#guard unused (.fixed 2 .obj) (.app ``Array [] [.natTy]) (.mk unusedFields) ==
  some [.natTy, .natTy, .app ``Array [] [.natTy]]

def realized (ps : List (Var × Place.TL)) (src : Ty) (k : Ty.Lean) (pre : Code → Code) (x : Var) : Option (List Ty.Lean) :=
  let node : Conv := { src, dst := record .u8, edge := some .ret }
  match Realize.run { dce := false } cx ps (x + 1) (pre (.let x (.stated k (record .u8)) false (.conv node 0) (.ret (.of x)))) with
  | .ok (c, _) => some ((Code.binders c).map fun (b : Var × Place.TL) => b.2.key)
  | .error _ => none

#guard realized [(0, .stated owner (record .obj))] (record .obj) owner id 1 == some [.natTy, .const ``Int8, .const ``Int8, owner]
#guard realized [(1, .stated .anyTy .obj), (2, .stated .natTy .obj)] .obj .anyTy (.let 0 (.stated .anyTy .obj) false (.ctor 1 2 0 0 [(.obj 0, 1), (.obj 1, 2)])) 3 == some [.anyTy, .const ``Int8, .anyTy]

def moved (k : Ty.Lean) (lay : Ty) (e : Expr) : List Ty.Lean :=
  let d : Decl := {
    name := `take, formals := [{ x := 0, tl := .stated k lay }], ret := .nat,
    body := .let 1 .nat false e (.ret 1) }
  let p := RC.counts true { decls := [d], adts := [sum], keyData := [data] } (reuse := false)
  p.decls.flatMap fun d => d.body.collect fun
    | .let _ t _ (.field 1 _) _ | .let _ t _ (.vfield 1 1 _) _ => [t.key]
    | _ => catchall% []

#guard moved .anyTy (record .obj) (.field 0 0) == [.const ``Int8]
#guard moved owner (.sum sum.name) (.vfield 1 0 0) == [.const ``Int8]
#guard moved .anyTy (.sum sum.name) (.vfield 1 0 0) == [.const ``Int8]
#guard moved .erasedTy (.sum sum.name) (.vfield 1 0 0) == []
#guard moved .erasedTy (record .obj) (.field 0 0) == []

def splitMove (lay : Ty) (z : Var) :=
  (RC.splitAt {(0, lay)} {} (fun _ _ _ _ => none) {(1, (0, 0)), (2, (0, 0))} {} 1 (.dec z (.ret 1))).run' 3

#guard splitMove (record .obj) 0 matches none
#guard splitMove (record .obj) 2 matches some (.ret _)
#guard splitMove (record .u8) 0 matches some (.ret _)

def split : Option Ty.Lean := do
  let t := Place.TL.stated .anyTy (.sum sum.name)
  let any := Place.TL.stated .anyTy .obj
  let d : Decl := {
    name := `split, formals := [{ x := 0, tl := any }, { x := 1, tl := any }], ret := any,
    body := .jp 0 [(2, t)] {} (.let 3 any false (.vfield 1 0 2) (.ret 3)) <|
      .let 4 t false (.vmk 1 [0, 1]) (.jmp 0 [4]) }
  let [(_, [(_, p)])] := (Kjp.decl datas d cx.adts).1.body.joins | none
  return p.key

#guard split == some .natTy

def released (k : Ty.Lean) : Option Ty.Lean := do
  let t := Place.TL.stated k (record .u8)
  let (ws, [1]) ← Kjp.jpWants datas {} {} {} 0 t | none
  let [w, _] := ws | none
  return w.read.key

#guard released .anyTy == some .natTy
#guard released owner == some .natTy

def erasedRecord := Place.TL.stated .erasedTy (record .u8)

#guard (Kjp.jpWants datas {} {} {} 0 erasedRecord).isNone

#guard match Kjp.jpWants datas {} {(0, [(.obj 0, 1, .nat), (.obj 1, 2, .stated (.const ``Int8) .u8)])} {} 0 erasedRecord with
  | some ([a, b], [1]) => a.keep && !b.keep && a.read.key == .natTy && b.read.key == .const ``Int8
  | _ => false

#guard (Kjp.jpWants datas {} {(0, [(.obj 0, 1, .nat), (.obj 0, 2, .string), (.obj 1, 3, .u8)])} {} 0 erasedRecord).isNone

def dropping (known : Bool) (k : Ty.Lean := owner) : Decl :=
  let dec := Code.dec 0 (.ret 1)
  { name := `dropEntry, formals := [{ x := 0, tl := (Place.TL.stated owner .obj).withObject (some (.dropTy k)) }, { x := 1, tl := .u8 }], ret := .u8,
    body := if known then .cases 0 [(1, dec)] (some (.ret 1)) else dec
    shapes := [(0, .ctor 1 2 0 0)] }

def plan (known : Bool) (k : Ty.Lean := owner) (ds := [data]) : Program :=
  { decls := [dropping known k], keyData := ds,
    drops := [{ key := k, ctors := [{cidx := 1, objs := [.any, .any], bytes := 24}] }] }

def dropped (p : Program) : Option (List (List Ty.Lean)) := do
  let (q, _, _) ← (Drop.program p).toOption
  return q.decls.map fun d => d.body.collect fun
    | .let _ t _ (.op (.drop .get) _) _ => [t.key]
    | _ => catchall% []

#guard dropped (plan true) == some [[.const ``Int8, .natTy]]
#guard dropped (plan false) == some [[], [.const ``Int8, .natTy]]
#guard dropped (plan true (.app `Entry [] [.anyTy, .anyTy])) == some [[.const ``Int8, .natTy]]
#guard dropped (plan false (.app `Entry [] [.anyTy, .anyTy])) == some [[], [.anyTy, .anyTy]]
#guard dropped (plan true owner []) == none
#guard dropped (plan false owner []) == none
#guard dropped ((plan false).withDecls [dropping false (.const `Missing)]) == none

def recursive (known : Bool) : Program :=
  { plan known with drops := [{ key := owner, ctors := [{cidx := 1, objs := [.any, .ty owner], bytes := 24}] }] }

#guard dropped (recursive true) == none
#guard dropped (recursive false) == none

structure Wrapped where
  field : Nat

def dropTy (t : Lean.Expr) : Lean.CoreM (Option Ty.Lean × Import.DropTable) := do
  let (r, tables) ← Import.runM { cx := Import.ImportCx.ofEnv {} (← Lean.getEnv) } {} `test (Import.dropTy? t)
  return (r, tables.drops)

#eval show Lean.CoreM Unit from do
  let src := Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Wrapped)
  let (some i, registered) ← dropTy src | throwError "missing recursive type"
  let some t := registered[i]? | throwError "unregistered recursive type"
  unless t.key == .app ``List [0] [.natTy] do throwError "unrefined drop type {t.key.render}"
  let ds ← Import.keyDataOf [t.key]
  let p : Program := { decls := [{ dropping false with formals := [{ x := 0, tl := (Place.TL.stated t.key .obj).withObject (some (.dropTy i)) }, { x := 1, tl := .u8 }], shapes := [] }],
                       drops := registered.toList.map (·.2), keyData := ds }
  unless dropped p == some [[], [.natTy, t.key]] do throwError "incorrect recursive drop fields"

#eval show Lean.CoreM Unit from do
  let (some i, registered) ← dropTy (Lean.mkConst ``Code) | throwError "missing code drop"
  let drops := registered.toList.map (·.2)
  let some t := drops.find? (·.key == i) | throwError "unregistered code drop"
  let some jp := t.ctors.find? (·.cidx == 1) | throwError "missing join"
  let some (DropField.ty child) := jp.objs[1]? | throwError "missing join parameters"
  let params := Ty.Lean.app ``List [0] [.app ``Prod [0, 0] [.natTy, .const ``Place.TL]]
  let some row := drops.find? (·.key == child) | throwError "missing parameter drop"
  unless row.key == params do throwError "parameter drop kept a nested alias"
  let conflict := Ty.Lean.app ``List [0] [.app ``Prod [0, 0] [.const ``Int, .const ``Place.TL]]
  let keyData ← Import.keyDataOf (drops.map (·.key))
  for known in [true, false] do
    let d := { dropping known with
      formals := [{ x := 0, tl := (Place.TL.stated t.key .obj).withObject (some (.dropTy i)) }, { x := 1, tl := .u8 }]
      shapes := [(0, .ctor 1 jp.objs.length 0 0)] }
    let p : Program := { decls := [d], drops, keyData }
    let some reads := dropped p | throwError "code drop rejected join parameters"
    unless reads[if known then 0 else 1]?.any (·.contains params) do throwError "missing parameter read"
    let rename (k : Ty.Lean) : Ty.Lean := if k == child then conflict else k
    let renamed := drops.map fun r => { r with key := rename r.key, ctors := r.ctors.map fun c => { c with objs := c.objs.map fun | .ty k => .ty (rename k) | f => f } }
    unless (dropped { p with drops := renamed }).isNone do
      throwError "accepted conflicting parameter drop"

end ValueFieldKeysIr

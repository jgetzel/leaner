import Leaner.Annot.Expect
import Hpl.Pass.Kjp
import Hpl.Pass.ArgProj
import Hpl.Front.IRUtil

open Hpl

@[expect elab]
def arrayKey (t : Ty.Lean) : Ty.Lean := .app ``Array [] [t]

def splitField (owner read a b : Ty.Lean) : Option Ty.Lean := do
  let datas := Ty.Data.index [{ head := ``Option, arity := 1, ctors := [[], [(.obj 0, .var 0)]] }]
  let t := Place.TL.stated (.app ``Option [] [owner]) .obj
  let d : Decl := {
    name := `splitField
    formals := [{ x := 0, tl := .bool }, { x := 1, tl := .stated a .obj }, { x := 2, tl := .stated b .obj }]
    ret := .stated read .obj
    body := .jp 1 [(3, t)] {} (.let 4 (.stated read .obj) false (.proj (.obj 0) 3) (.ret 4)) <|
      .cases 0 [(0, .let 5 t false (.ctor 1 1 0 0 [(.obj 0, 1)]) (.jmp 1 [5])),
                (1, .let 6 t false (.ctor 1 1 0 0 [(.obj 0, 2)]) (.jmp 1 [6]))] none }
  let [(j, [(x, param)])] := (Kjp.decl datas d).1.body.joins | none
  guard (j != 1 && x != 3)
  return param.key

#guard splitField (arrayKey .u64Ty) .anyTy .anyTy .anyTy == some (arrayKey .u64Ty)
#guard splitField .anyTy .anyTy (arrayKey .u64Ty) (arrayKey .u64Ty) == some (arrayKey .u64Ty)
#guard splitField (arrayKey .anyTy) (arrayKey .u64Ty) .anyTy .anyTy == some (arrayKey .u64Ty)
#guard splitField .anyTy .anyTy (arrayKey .u64Ty) (arrayKey .u32Ty) == some .anyTy
#guard splitField .anyTy .anyTy (arrayKey .u64Ty) .erasedTy == some .anyTy

def projected (owner read : Ty.Lean) : Option (Ty.Lean × Ty.Lean) := do
  let data : Ty.Data := ⟨`Envelope, 1, [[(.obj 0, .var 0)]]⟩
  let t := Place.TL.stated (.app `Envelope [] [owner]) .obj
  let d : Decl := {
    name := `projected
    formals := [{ x := 0, tl := t }]
    ret := .stated read .obj
    body := .let 1 (.stated read .obj) false (.proj (.obj 0) 0) (.ret 1) }
  let p : Program := { decls := [d, { d with name := `projected._hpl_pa }], keyData := [data] }
  let [(_, c, [(0, [want])], _)] := ArgProj.makeCopies true (fun _ => true) p [d] | none
  let [(1, param)] := c.params | none
  guard (c.name != `projected._hpl_pa)
  return (param.key, want.read.key)

#guard projected (arrayKey .u64Ty) .anyTy == some (arrayKey .u64Ty, arrayKey .u64Ty)
#guard projected (arrayKey .u64Ty) (arrayKey .anyTy) == some (arrayKey .u64Ty, arrayKey .u64Ty)
#guard projected (arrayKey .anyTy) (arrayKey .u64Ty) == some (arrayKey .u64Ty, arrayKey .u64Ty)
#guard projected .anyTy .anyTy == some (.anyTy, .anyTy)
#guard projected .u64Ty .erasedTy == some (.erasedTy, .erasedTy)

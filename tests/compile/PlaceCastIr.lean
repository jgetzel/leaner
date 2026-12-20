import Leaner.Annot.Expect
import Hpl.Pass.PlaceCheck

open Hpl Hpl.Place Hpl.Interp

namespace PlaceCastIr

@[expect elab]
def flags : Ty.Lean := .app ``Array [] [.const `Flag]
def owner : Ty.Lean := .app `Frame [] [flags]
def frame : LTy := .data "Frame" [.array (.data "Flag" [])]
def box : TL := { key := owner, ty := frame, lay := .obj }
def fields : List (Slot × Ty) := [(.obj 0, .arr .obj)]
def record : Ty := .struct (.lean owner) (Layout.structRec 0 fields)
def adt : AdtInfo := { name := .lean owner, deep := true, ctors := [Layout.hplRec 0 fields] }
def prog : Program :=
  { decls := [], adts := [adt], keyData := [⟨`Frame, 1, [[(.obj 0, .var 0)]]⟩]
    ldata := [{ name := "Frame", params := [0], ctors := [[{ ty := .var 0 [], lean := .obj 0 }]] },
              { name := "Flag", ctors := [[], []] }] }
def G := Types.ofProgram prog
def child (t : TL) := (G.slotShape t.ty t.lay 0 0).map fun (_, ty, lay) => (G.fieldKey t 0 0, ty, lay)
def sum : AdtInfo :=
  { name := .lean owner, byValue := true, deep := true, ctors := [Layout.leanRec 0 fields] }
def GS := Types.ofProgram (prog.withAdts [sum])
def childS (t : TL) := (GS.slotShape t.ty t.lay 0 0).map fun (_, ty, lay) => (GS.fieldKey t 0 0, ty, lay)

#guard child box == some (some flags, .array (.data "Flag" []), .obj)
#guard child (box.relay record) == some (some flags, .array (.data "Flag" []), .arr .obj)
#guard child (box.relay (.adt adt.name)) == child (box.relay record)
#guard childS (box.relay (.sum sum.name)) == child (box.relay record)
#guard (child { box with key := .anyTy }).any fun (k, _, l) => k == none && l == .obj
#guard (G.slotShape box.ty box.lay 1 0).isNone && (G.slotShape box.ty box.lay 0 1).isNone
#guard G.fieldAt { box with key := .anyTy } 0 (.obj 0) == some 0
#guard G.fieldAt (box.relay record) 0 (.obj 1) == none

def heap (tag : Nat) (dead := false) : Array Cell :=
  #[{ obj := .ctor 0 #[.ref 1] ByteArray.empty }, { obj := .arr #[.box tag], freed := dead }]
def payload (tag : Nat) : Array Val := #[.struct #[.box tag]]
def check (k : Ty.Lean) (lay : Ty) (tag : Nat) (v : Val) (dead := false) :=
  valTy G (heap tag dead) 3 { box with key := k, lay } v

#guard check owner .obj 0 (.ref 0)
#guard check .anyTy .obj 1 (.ref 0)
#guard !check .anyTy .obj 2 (.ref 0)
#guard !check owner .obj 0 (.ref 0) true
#guard check owner (.adt adt.name) 0 (.ref 0)
#guard !check owner (.adt adt.name) 2 (.ref 0)
#guard check .anyTy record 0 (.struct (payload 1))
#guard !check .anyTy record 0 (.struct (payload 2))
#guard valTy GS (heap 0) 3 { box with lay := .sum sum.name } (.sum 0 (payload 0))
#guard !valTy GS (heap 0) 3 { box with lay := .sum sum.name } (.sum 0 (payload 2))
#guard !valTy G (heap 1) 2 box (.ref 0)

def poly : Decl :=
  let v : TL := { key := .var 0, ty := .var 0 [], lay := .obj }
  { name := `poly, formals := [{ x := 0, tl := v }], ret := v, tvars := [0], body := .ret 0 }
def caller : Decl :=
  { name := `caller, formals := [{ x := 0, tl := .nat }, { x := 1, tl := .bool }], ret := box
    body := .jp 0 [(4, box)] {} (.ret 4) <| .cases 1 [
      (0, .let 2 box true (.call `poly [{ var := 0, cast := some frame }]) (.jmp 0 [2])),
      (1, .let 3 box true (.call `poly [0]) (.jmp 0 [3]))] none }
def casts := castCheck (prog.withDecls [poly, caller])

#guard casts.site `caller 2 == [frame]
#guard casts.site `caller 3 == [.leaf]
#guard casts.site `poly 2 == []
#guard [0, 2, 3, 4].all fun x => casts.ok `caller x frame (heap 1) (.ref 0) && !casts.ok `caller x frame (heap 2) (.ref 0)
#guard !casts.ok `poly 2 frame (heap 1) (.ref 0)
#guard !casts.ok `caller 5 frame (heap 1) (.ref 0)

end PlaceCastIr

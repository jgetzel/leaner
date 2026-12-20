import Leaner.Annot.Expect
import Hpl.Front.Import.Code
import Hpl.Front.Codec
open Gear

open Hpl

@[expect elab]
def abiSlots : List (Option ExtParam) :=
  [some { ty := .obj, borrow := false, erased := true }, none, some { ty := .obj, borrow := true, erased := false }]

def live := Import.runtimeSig? abiSlots ([.erasedTy, .const ``lcVoid, .natTy], .u64Ty)

#guard live == some ([.erasedTy, .natTy], .u64Ty)
#guard (Import.runtimeSig? abiSlots ([.natTy, .natTy], .u64Ty)).isNone
#guard (Import.runtimeSig? abiSlots ([.natTy, .natTy, .natTy, .u64Ty], .u64Ty)).isNone

def foreign : ExtFn :=
  { name := `foreign, kind := .lean "foreign", params := abiSlots.filterMap id, ret := .u64, keys := live }

#guard ((Codec.decode (Codec.encode foreign) : Option ExtFn).bind (·.keys)) == live

#eval show Lean.CoreM Unit from do
  let .some (ps, r) ← Import.signatureKeys? ``Array.push 3 | throwError "missing logical signature"
  let arr := Ty.Lean.app ``Array [] [.var 0]
  unless ps == [.erasedTy, arr, .var 0] && r == arr do throwError "lost element type in Array.push"

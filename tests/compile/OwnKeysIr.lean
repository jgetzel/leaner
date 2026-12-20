import Leaner.Annot.Expect
import Hpl.Front.Rep

open Hpl

@[expect elab]
def arr : Ty.Lean := .app ``Array [] [.var 0]

def pushExt : ExtFn :=
  { name := `pushed, kind := .standard "pushed", params := [], ret := .obj, keys := some ([.erasedTy, arr, .var 0], arr) }

def anyObj : Place.TL := .stated .anyTy .obj

def usesNat : Code :=
  .let 4 (.natWord .usize) false (.conv { src := .obj, dst := .usize } 0) (.ret 3)

def pushed : Code :=
  .let 3 anyObj false (.prim `pushed [1, 0, 2]) usesNat

def paramKey (d : Code) : Option Ty.Lean :=
  let p : Program := { exts := [pushExt], decls := [{ name := `f, formals := [{ x := 0, tl := anyObj }, { x := 1, tl := .erased }, { x := 2, tl := anyObj }], ret := anyObj, body := d }] }
  (Program.ownKeys p).decls.head?.bind fun d => (d.params.head?).map (·.2.key)

#guard paramKey (.let 3 anyObj false (.var 2) usesNat) == some .natTy
#guard paramKey pushed == some .anyTy

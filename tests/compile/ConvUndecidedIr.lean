import Leaner.Annot.Expect
import Hpl.Front.Rep

open Hpl

@[expect elab]
def wordOf (src dst : Place.TL) (lay : Ty) : Decl :=
  { name := `probe, formals := [{ x := 0, tl := src }], ret := dst,
    body := .let 1 dst false (.conv { src := .obj, dst := lay } (Operand.of 0)) (.ret 1) }

def boxOf (src dst : Place.TL) : Decl :=
  { name := `probe, formals := [{ x := 0, tl := src }], ret := dst,
    body := .let 1 dst false (.conv { src := .usize, dst := .obj } (Operand.of 0)) (.ret 1) }

def substituted (d : Decl) (t : Place.TL) : Decl := { d with formals := d.formals.map fun p => { p with tl := t } }

def settled (d : Decl) : Except (Lean.Name × Var × String) Decl :=
  (Program.settle { decls := [d] }).map fun p => p.decls.headD d

def kindOf (d : Decl) : Option Conv.Kind := match settled d with
  | .ok { body := .let _ t _ (.conv c _) _, .. } => some (c.kind t.key)
  | _ => none

def refused (d : Decl) : Option (Lean.Name × Var) := match settled d with
  | .error (f, x, _) => some (f, x)
  | .ok _ => none

def stamped (d : Decl) : Bool := match settled d with
  | .ok { body := .let _ _ _ (.conv c _) _, .. } => c.sites.isSome
  | _ => false

def word : Decl := wordOf .nat (.natWord .u64) .u64
def unboxed : Decl := wordOf .internal .u64 .u64

#guard kindOf word == some .natSmall && stamped word
#guard [Place.TL.internal, .erased].all fun t => kindOf (substituted word t) == some .natSmall
#guard kindOf unboxed == some .unbox && stamped unboxed
#guard refused (substituted unboxed .nat) == some (`probe, 1)
#guard refused (wordOf .nat (.stated (.const ``Float32) .f32) .f32) == some (`probe, 1)
#guard refused (wordOf .nat .u8 .u8) == none
#guard kindOf (boxOf .usize .nat) == some .natBox
#guard kindOf (boxOf (.natWord .usize) .internal) == some .natBox
#guard kindOf (boxOf .usize .internal) == some .box
#guard refused (boxOf (.stated .anyTy .usize) .internal) == some (`probe, 1)
#guard ((Rep.evidence {} {} (wordOf .internal (.natWord .u64) .u64)).1.agreed)[(0 : Var)]? == some .natTy
#guard ((Rep.evidence {} {} (substituted unboxed .nat)).1.agreed)[(0 : Var)]? == none

namespace Table

def unbox : Conv := { src := .obj, dst := .u64 }
def box : Conv := { src := .usize, dst := .obj }
def bnat : Ty.Lean := (Place.TL.natWord .usize).key

#guard unbox.undecided .natTy .u64Ty
#guard unbox.undecided bnat .u64Ty
#guard unbox.undecided .u64Ty .natTy
#guard unbox.undecided .natTy .anyTy
#guard !unbox.undecided .anyTy .erasedTy
#guard !unbox.undecided .anyTy .natTy
#guard !unbox.undecided .natTy .natTy
#guard !unbox.undecided .u64Ty .u64Ty
#guard !unbox.undecided .anyTy .u64Ty
#guard !unbox.undecided .u64Ty .anyTy

#guard box.undecided .natTy .anyTy
#guard box.undecided bnat .erasedTy
#guard box.undecided .anyTy .anyTy
#guard !box.undecided .natTy .usizeTy
#guard !box.undecided bnat .usizeTy
#guard !box.undecided .usizeTy .anyTy
#guard !box.undecided .natTy .natTy
#guard !box.undecided .anyTy .natTy
#guard !box.undecided .usizeTy .usizeTy
#guard !({ box with src := .u64 } : Conv).undecided .natTy .anyTy

end Table

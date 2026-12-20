module

public import Hpl.Spec.Place

public section

set_option autoImplicit false

namespace Hpl.Place
open Hpl Hpl.Interp Hpl.Interp.Heap

def Types.ofProgram (P : Program) : Types :=
  { data := P.ldata, datas := P.datas, adts := P.adts, fns := P.decls.map fun d => (d.name, d.formals.map (·.tl))
    insts := P.types.filterMap (·.place)
    sigs := P.exts.filterMap fun e => e.lret.map fun r => (e.name, e.tvars, e.lparams, r)
    of := fun m => (P.adt? m).bind fun a => a.name.leanType?.bind fun t => (P.types.find? (·.key == t)).bind (·.place) }

def tyFuel : Nat := 24

def laysFuel : Nat := 16

private def Level.join (a b : Level) : Level := if a ≤ b then b else a

def Types.partTy (G : Types) (tl : TL) (c : Nat) (sl : Slot) : LTy :=
  ((G.fieldAt tl c sl).bind fun i => G.step tl.ty (.field c i)).getD .any

def Supply.meet (a b : Supply) : Supply := { excl := a.excl.filter fun π => b.excl.contains π }

end Hpl.Place

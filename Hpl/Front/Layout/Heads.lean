module

public import Hpl.Front.Layout.Table
import Hpl.Front.Shape
import Leaner.Annot.Ext

open Leaner

public section

open Lean

namespace Hpl.Layout

def madeHeads : List Name :=
  [``Prod, ``PUnit, ``List, ``Array, ``Bool, ``Float, ``ByteArray, ``FloatArray, ``String, ``lcErased, ``lcAny, ``lcVoid] ++
    [Num.nat, .u8, .u16, .u32, .u64, .usize, .i8, .i16, .i32, .i64, .isize, .f32].map Num.name

def programKeys (p : Program) : List Ty.Lean :=
  p.types.map (·.key) ++ p.decls.flatMap fun d => d.ret.key :: d.foldBinders (fun acc _ tl => tl.key :: acc) []

def ctorHead (k : Name) : CoreM HeadCtor := do
  let env ← getEnv
  let some (.ctorInfo _) := env.find? k | return { name := k, fail := some s!"no constructor {k}", fieldsFail := some s!"no constructor {k}" }
  let base : HeadCtor ← match ← Import.Layout.attempt (Import.ctorLayout k) with
    | .ok l => pure (HeadCtor.ofLayout k l)
    | .error _ => pure { name := k, fail := some s!"no constructor layout for {k}" }
  let base := { base with binders := Import.Layout.ctorBinders? env k }
  match ← Import.Layout.attempt (Shape.fieldTemplate k) with
  | .error _ => return { base with fieldsFail := some s!"no field types for {k}" }
  | .ok none => return base
  | .ok (some (induct, n, fs)) =>
    let tys := fs.toList.map Ty.Lean.ofExpr
    if (templates? tys).isNone then return { base with induct, numParams := n, fieldsFail := some s!"a field type of {k} has no key" }
    return { base with induct, numParams := n, fields := some tys }

def headOf (pol : Policy) (c : Name) : CoreM TypeHead := do
  let env ← getEnv
  let impure ← try pure (Import.ofImpure? (← Compiler.LCNF.nameToImpureType c)) catch _ => pure none
  let (trivial, trivialFail) := match ← Import.Layout.attempt (Compiler.LCNF.hasTrivialImpureStructure? c) with
    | .ok i => (i.map fun i => (i.ctorName, i.fieldIdx), none)
    | .error _ => (none, some s!"no impure structure for {c}")
  let iv? := match env.find? c with
    | some (.inductInfo iv) => some iv
    | _ => none
  let ctors ← match iv? with
    | some iv => iv.ctors.mapM ctorHead
    | none => pure []
  let recHolder ← match iv? with
    | some iv => if pol.flags.sum && pol.flags.recField && 2 ≤ iv.ctors.length && !iv.isRec then Import.Layout.recHolderScan c else pure none
    | none => pure none
  return { name := c, inEnv := env.contains c, impure, trivial, trivialFail, ind := iv?.map fun iv => HeadInd.of iv (Import.implCells env iv) (Import.toolchainDecl env c),
           ctors, recHolder, unboxed := unboxedAttr.hasTag env c, cAbi := cLayoutAttr.hasTag env c }

def _root_.Hpl.HeadCtor.heads (k : HeadCtor) : List Name := Ty.Lean.headsOf (k.fields.getD [])

def collectHeads (pol : Policy) (names : List Name) (known : List TypeHead := []) : CoreM (List TypeHead) := do
  let mut todo := names
  let mut seen := NameSet.ofList (known.map (·.name))
  let mut out := known.toArray
  repeat
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      let h ← headOf pol c
      out := out.push h
      todo := h.ctors.foldl (fun acc k => k.heads ++ acc) todo
  return (out.qsort fun a b => a.name.quickLt b.name).toList

def heads (pol : Policy) (p : Program) : CoreM Program := do
  return { p with heads := ← collectHeads pol ((programKeys p).flatMap Ty.Lean.heads ++ madeHeads) }

end Hpl.Layout

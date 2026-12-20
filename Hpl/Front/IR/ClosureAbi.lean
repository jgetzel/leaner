module

public import Hpl.Front.IR.Decl
public import Hpl.Base.RuntimeNames
open Gear

public section

namespace Hpl

def boxedEntry (arity : Nat) (scalarRet special : Bool) : Bool :=
  arity > 0 && (scalarRet || special) || arity > maxClosureArgs

def closureArityMask : Nat := maxClosureArgs - 1

def under (pre : Lean.Name) : Lean.Name → Lean.Name
  | .anonymous => pre | .str p s => .str (under pre p) s | .num p n => .num (under pre p) n

def cloIsName (g : Lean.Name) (fixed : Nat) : Lean.Name := .num (under `_hpl_clo_is g) fixed

def cloEntryName (g : Lean.Name) (k : Nat) : Lean.Name := (Made.clo k).name g

def cloGetName (i : Nat) : Lean.Name := .num `_hpl_clo_get i

def cloKeepExt : ExtFn :=
  { name := `_hpl_clo_keep, kind := .inline "((void)#1, 0)", params := [{ ty := .obj, borrow := true, erased := false }], ret := .bool }

def cloIsExt (g : Lean.Name) (sym : String) (arity fixed : Nat) : ExtFn :=
  { name := cloIsName g fixed
    kind := .inline s!"(\{ extern lean_object* {sym}({if arity > maxClosureArgs then "lean_object**" else ", ".intercalate (List.replicate arity "lean_object*")}); lean_closure_fun(#1) == (void*){sym} && lean_closure_num_fixed(#1) == {fixed}; })"
    params := [{ ty := .obj, borrow := true, erased := false }], ret := .bool }

def cloGetExt (i : Nat) : ExtFn :=
  { name := cloGetName i
    kind := .inline s!"lean_closure_get(#1, {i})"
    params := [{ ty := .obj, borrow := true, erased := false }], ret := .obj }

def flatEntryArity (n : Nat) : Bool := n + 1 ≤ maxClosureArgs

def flatEntryName (t : Lean.Name) (k : Nat) : Lean.Name := (Made.flat k).name t

def flatEntryFor? {α : Type} (lookup : Lean.Name → Option α) (assumes : α → Bool)
    (g : Lean.Name) (arity fixed : Nat) : Option (Lean.Name × α) := do
  guard (flatEntryArity arity)
  let name := flatEntryName g fixed
  let d ← lookup name
  guard (!assumes d)
  return (name, d)

def tyKeyStr : Ty → String
  | .bool => "b" | .u8 => "c" | .u16 => "h" | .u32 => "i" | .u64 => "l" | .usize => "z" | .f64 => "d" | .f32 => "f" | .obj => "o"
  | .int => "n" | .u128 => "q"
  | .struct n r =>
    let h := r.leanHdr
    s!"S{idStr n.render}_{r.cidx}_{h.objs}_{h.usize}_{h.ssize}" ++ String.join (r.fields.map fun pa => s!"_{locStr pa.1}{tyKeyStr pa.2}") ++ "E"
  | .arr e => (if e.planar then "P" else "A") ++ tyKeyStr e
  | .adt n => s!"D{idStr n.render}"
  | .sum n => s!"V{idStr n.render}"
where
  idStr (s : String) : String :=
    let body := String.join (s.toList.map fun ch =>
      if ch.isAlphanum && ch.toNat < 128 then ch.toString else if ch == '_' then "__" else s!"_x{CText.hex ch.toNat}_")
    s!"{body.length}{body}"
  locStr : Slot → String
    | .obj i => s!"o{i}" | .usize i => s!"u{i}" | .scalar w o _ => s!"s{w}x{o}"

def flatKey (ps : List Ty) (r : Ty) : String :=
  s!"{ps.length}" ++ String.join (ps.map fun t => "_" ++ tyKeyStr t) ++ "_R" ++ tyKeyStr r

def flatSigName (s : Nat) : Lean.Name := .num `_hpl_flat s
def flatTestName (s : Nat) : Lean.Name := cloIsName (flatSigName s) 0
def flatCallName (s : Nat) : Lean.Name := .num `_hpl_fcall s

def flatTestExt (s : Nat) : ExtFn :=
  { name := flatTestName s, kind := .inline "0", params := [{ ty := .obj, borrow := true, erased := false }], ret := .bool }

def flatCallExt (s : Nat) (lean : List Ty) (ps : List Ty) (r leanR : Ty) : ExtFn :=
  { name := flatCallName s, kind := .hpl "" (.obj :: ps) r
    params := { ty := .obj, borrow := false, erased := false } :: lean.map fun t => { ty := t, borrow := false, erased := false, poly := true }
    ret := leanR
    rpoly := true
    tvars := (flatPlace lean.length).1
    lparams := (flatPlace lean.length).2.1
    lret := some (flatPlace lean.length).2.2 }

def leanOf (t : Ty) : Ty := if t.isScalar then t else .obj

def FlatSig.ext (s : FlatSig) : ExtFn := flatCallExt s.idx (s.params.map leanOf) s.params s.ret (leanOf s.ret)

def CloTarget.tested : CloTarget → Lean.Name
  | .decl g .. | .entry g .. | .flat g .. => g
  | .sig s => flatSigName s.idx

def CloTarget.guardNames : CloTarget → List Lean.Name
  | .entry e b .. => [e, b]
  | t@(.decl ..) | t@(.flat ..) | t@(.sig _) => [t.tested]

def CloTarget.ext (t : CloTarget) (k : Nat) : ExtFn :=
  match t with
  | .decl g sym arity | .entry g _ sym arity => cloIsExt g sym arity k
  | .flat f .. => { flatTestExt 0 with name := cloIsName f k }
  | .sig s => flatTestExt s.idx

def CloOp.ext : CloOp → ExtFn
  | .get i => cloGetExt i
  | .keep => cloKeepExt
  | .test t k => t.ext k
  | .call s => s.ext

end Hpl

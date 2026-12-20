module

public meta import Leaner.Annot.Ext
public meta import Gear.CText
meta import Lean.Exception
open Gear

namespace Leaner

open Lean

@[expose, reducible] public def CRef (α : Type) : Type := α

@[expose, reducible] public def COut (α : Type) : Type := α

@[expose, reducible] public def UnsafePtr (α : Type) : Type := α

@[expose] public def CPtr : Type := USize

@[expose, inline] public def CPtr.null : CPtr := (0 : USize)

@[expose, inline] public def CPtr.addr (p : CPtr) : USize := p

@[expose] public def CFn (_sig : String) : Type := USize

@[expose, inline] public def CFn.addr {s : String} (p : CFn s) : USize := p

meta def cScalarNames : List Name :=
  [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``Float, ``Float32, ``Bool, ``Char, ``CPtr]

meta def isCType (env : Environment) (t : Expr) : Bool :=
  match t.consumeMData with
  | .const n [] => cScalarNames.contains n || cLayoutAttr.hasTag env n
  | _ => false

meta def isCFn (t : Expr) : Bool := t.consumeMData matches .app (.const ``CFn []) (.lit (.strVal _))

meta def isErased (env : Environment) (t : Expr) : Bool :=
  match t.consumeMData with
  | .sort _ | .forallE .. | .lam .. | .bvar _ | .fvar _ | .mvar _ => true
  | t => match t.getAppFn with
    | .const c _ => match env.find? c with
      | some ci => (go ci.type)
      | none => true
    | _ => true
where
  go : Expr → Bool
    | .forallE _ _ b _ => go b
    | .sort .zero => true
    | _ => false

meta def checkCLayout (n : Name) : AttrM Unit := do
  let env ← getEnv
  let err {α} (m : String) : AttrM α := throwError "leaner: @[c_layout] structure `{n}`: {m}"
  let some (.inductInfo iv) := env.find? n | err "not an inductive type; put @[c_layout] on a structure"
  let [ctor] := iv.ctors | err "has several constructors; a C struct is one structure"
  if iv.isRec || iv.numIndices != 0 then err "is recursive or indexed; a C struct is neither"
  unless iv.numParams == 0 do err "has parameters; give it none (a C struct has one layout)"
  let some (.ctorInfo cv) := env.find? ctor | err "no constructor"
  let mut ty := cv.type
  while true do
    let .forallE n t b _ := ty | break
    unless isErased env t || isCType env t do
      err s!"field `{n} : {t}` has no C representation; give it one of UInt8..UInt64, Int8..Int64, USize, Leaner.CPtr, Float, Float32, Bool, Char or a @[c_layout] structure"
    ty := b

meta initialize
  cLayoutAttr.registerAttr `c_layout "leaner: lay this structure out as the platform C ABI does, fields in declaration order"
    (validate := checkCLayout)

meta def checkUnboxed (n : Name) : AttrM Unit := do
  let err {α} (m : String) : AttrM α := throwError "leaner: @[unboxed] `{n}`: {m}"
  let some (.inductInfo iv) := (← getEnv).find? n | err "not an inductive type; put @[unboxed] on a structure"
  unless iv.ctors.length == 1 do err "has several constructors; @[unboxed] is for a structure (leaner passes Option-like sums by value where it can, without a mark)"
  if iv.isRec then err "is recursive; a value that holds itself needs a heap cell"
  if iv.numIndices != 0 then err "is an indexed family; @[unboxed] is for a structure"
  unless iv.numParams == 0 do err "has parameters; its layout would depend on the instance, and unspecialised code holds a parameter as a heap cell. Mark a structure without parameters"

meta initialize
  unboxedAttr.registerAttr `unboxed "leaner: a value of this structure is never its own heap object in code hpl compiles; where hpl cannot keep it so is a compile error"
    (validate := checkUnboxed)

meta def checkCFfi (f : Name) (sym : Name) : AttrM Unit := do
  let env ← getEnv
  let err {α} (m : String) : AttrM α := throwError "leaner: @[c_ffi {sym}] `{f}`: {m}"
  let s := sym.toString
  unless CText.isIdent s do err s!"`{s}` is not a C identifier"
  let some ci := env.find? f | err "unknown declaration"
  let ok (t : Expr) : Bool :=
    isCType env t || isCFn t || t.isConstOf ``Unit || t.isConstOf ``ByteArray || t.isConstOf ``FloatArray ||
    (t.isAppOfArity ``Array 1 && !t.appArg!.isConstOf ``Bool && isCType env t.appArg!)
  let okP (t : Expr) : Bool :=
    ok t || t.isConstOf ``String || t.isAppOfArity ``CRef 1 || t.isAppOfArity ``COut 1 || t.isAppOfArity ``UnsafePtr 1
  let mut ty := ci.type
  let mut outs := false
  while true do
    let .forallE n t b _ := ty | break
    unless isErased env t || okP t.consumeMData do
      err s!"parameter `{n} : {t}` has no C representation; give it a C scalar, a @[c_layout] structure, Unit, String, an Array, ByteArray or FloatArray, or CRef/COut of a C value"
    outs := outs || t.consumeMData.isAppOfArity ``COut 1
    ty := b
  let r := ty.consumeMData
  let r := if r.isAppOfArity ``IO 1 || r.isAppOfArity ``BaseIO 1 then r.appArg! else r
  if r.isConstOf ``String then
    err "the result `String`: Lean cannot own a string C made; return a Leaner.CPtr (C keeps the string) or fill an owned ByteArray parameter in place"
  unless outs || ok r do
    err s!"the result `{r}` has no C representation; give it Unit, a C scalar, a @[c_layout] structure, or an owned Array, ByteArray or FloatArray parameter's type"

meta def checkCCallback (f : Name) (sym : Name) (sig : String) (k : Nat) : AttrM Unit := do
  let s := sym.toString
  unless CText.isIdent s do
    throwError "leaner: @[c_callback {sym}] `{f}`: `{s}` is not a C identifier"
  unless sig.all (fun c => CText.idCharC c || c == ' ' || c == '*' || c == ',' || c == '(' || c == ')') do
    throwError "leaner: @[c_callback {sym} \"{sig}\"] `{f}`: the library's C type may hold identifiers, `*`, `,`, spaces and one parameter list in parentheses only"
  if k == 0 then throwError "leaner: @[c_callback {sym} \"{sig}\" 0] `{f}`: elements per frame must be at least 1"

public meta section
syntax (name := c_callback) "c_callback " ident (ppSpace str)? (ppSpace num)? : attr
end

meta initialize cCallbackAttr.registerAttr {
    name := `c_callback
    descr := "leaner: export this function to C as the function `sym` (a callback C code may call from any thread)"
    getParam := fun f stx => do
      let sym := stx[1].getId
      let sig := if stx[2].isNone then "" else stx[2][0].isStrLit?.getD ""
      let k := if stx[3].isNone then 1 else stx[3][0].isNatLit?.getD 1
      if stx[2].isNone && !stx[3].isNone then throwError "leaner: @[c_callback {sym} K]: K (elements per frame) needs the library's C type before it"
      checkCCallback f sym sig k
      return (sym, sig, k) }

meta initialize cFfiAttr.registerAttr {
    name := `c_ffi
    descr := "leaner: this extern is the C function `sym`, called by hpl's code with arrays as pointer and length"
    getParam := fun f stx => do
      let sym ← Lean.Attribute.Builtin.getId stx
      checkCFfi f sym
      return sym }

end Leaner

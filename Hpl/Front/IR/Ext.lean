module

public import Hpl.Front.IR.Ty
import Hpl.Front.CatchAll

public section

namespace Hpl

@[exhaustive] inductive CRet where
  | unit
  | val (ty : Ty) (signed : Bool)
  | inplace (i : Nat)
  | io (r : CRet)
  | outs (r : Option (Ty × Bool)) (os : List (Nat × Ty × Bool))
  | fn (sig : String)
  deriving Repr, Inhabited, BEq

def CRet.single? : CRet → Option Ty
  | .val t _ | .outs none [(_, t, _)] => some t
  | .fn _ => some .usize
  | .unit .. | .inplace .. | .io .. | .outs .. => none

def CArg.want (pty : Ty) : Option CArg → Ty
  | some (.val _ ty _) | some (.ref _ ty _) | some (.out _ ty _) => ty
  | some (.arr _ e _ _) => .arr e
  | some (.fn ..) => .usize
  | none | some (.sarr ..) | some (.unit ..) | some (.str ..) | some (.cell ..) | some (.ring ..) => pty

def CRet.layout (cargs : List CArg) (t : Ty) : CRet → Ty
  | .unit => .obj
  | .io _ => .obj
  | .inplace j => match cargs[j]? with | some (CArg.arr _ e _ _) => .arr e | _ => t
  | r@(.val ..) | r@(.outs ..) | r@(.fn ..) => r.single?.getD .obj

def hplOwn (f : Lean.Name) : Bool :=
  match f.getRoot with
  | .str .anonymous s => "_hpl_".toList.isPrefixOf s.toList
  | _ => false

def copyPrim (f : Lean.Name) : Bool := Prim.base f == `Leaner.copy

def CRet.fnSig? : CRet → Option String
  | .fn s => some s
  | .io r => r.fnSig?
  | .unit | .val .. | .inplace _ | .outs .. => none

def CRet.cval? : CRet → Option (Ty × Bool)
  | .val t sg | .outs (some (t, sg)) _ => some (t, sg)
  | .fn _ => some (.usize, false)
  | .io r => r.cval?
  | .unit .. | .inplace .. | .outs none _ => none

@[exhaustive] inductive ExtKind where
  | standard (cfn : String)
  | inline (pattern : String)
  | lean (sym : String)
  | hpl (sym : String) (params : List Ty) (ret : Ty)
  | const (sym : String) (ground : Bool)
  | static (sym : String) (elem : Ty) (vals : Array Nat)
  | cffi (sym glue : String) (args : List CArg) (ret : CRet)
    (noLen : List Nat := [])
  deriving Repr, Inhabited

structure Mode where
  unique : Bool := false
  borrow : Bool := false
  comps : List Bool := []
  fields : List Nat := []
  spine : List (List (Nat × List Nat)) := []
  deriving BEq, Repr, Inhabited

def Mode.isDefault (m : Mode) : Bool := m == {}

def Mode.show (m : Mode) : String :=
  let c := if m.comps.any id then "(" ++ ",".intercalate (m.comps.map fun b => if b then "unique" else "-") ++ ")" else ""
  (if m.unique then "unique" else if m.borrow then "borrow" else "-") ++ (if m.unique && m.borrow then "+borrow" else "") ++ c

def Mode.ofShow (s : String) : Mode :=
  let (h, cs) := match s.splitOn "(" with
    | [h, c] => (h, (((c.splitOn ")").headD "").splitOn ",").map (· == "unique"))
    | _ => (s, [])
  { unique := h.startsWith "unique", borrow := h.endsWith "borrow", comps := cs }

structure ExtParam where
  ty : Ty
  borrow : Bool
  erased : Bool
  mode : Mode := {}
  poly : Bool := false
  deriving Repr, Inhabited

inductive CatLeaf where
  | slice (a lo hi : Nat) (rev : Bool)
  | get (a i d : Nat)
  | elem (x : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

structure ExtFn where
  name : Lean.Name
  kind : ExtKind
  params : List ExtParam
  ret : Ty
  voids : List Nat := []
  rpoly : Bool := false
  foreign : Bool := false
  int : Bool := false
  rmode : Mode := {}
  total : Bool := false
  unlikely : Bool := false
  tvars : List Nat := []
  lparams : List Place.LTy := []
  lret : Option Place.LTy := none
  keys : Option (List Ty.Lean × Ty.Lean) := none
  copy : Option Lean.Name := none
  deriving Repr, Inhabited

def ExtFn.op (e : ExtFn) : Option PrimOp :=
  match e.kind with
  | .standard _ => (Prim.externRows.find? (·.name == e.name)).map (·.op)
  | _ => Prim.defOp e.name

def ExtFn.aop? (e : ExtFn) : Option AOp :=
  match e.op with
  | some (.arr .arr o) => some o
  | _ => none

end Hpl

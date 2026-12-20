module

public import Hpl.Pass.RcCheckSpec
import Hpl.Pass.RcCheck
import Hpl.Front.IRUtil
import Hpl.Front.WalkP
public import Hpl.Front.IR.Decl
import Hpl.Front.PrimSym
import Hpl.Pass.RCTab

public section

section
namespace Hpl.OwnFrag

def aliasPath : Expr → Option (List Nat)
  | .field i _ => some [i]
  | .vfield c i _ => some [c, i]
  | _ => catchall% none

def under (p : List Nat) (P : List (List Nat)) : List (List Nat) := (P.filter (p.isPrefixOf ·)).map (·.drop p.length)

private def aliases (c : Code) : List Var := c.collect fun
  | .let x _ _ e _ => if (aliasPath e).isSome then [x] else []
  | _ => []

def alOf (d : Decl) : Std.HashSet Var :=
  (aliases d.body).foldl (fun s x => s.insert x) {}

def τOf (d : Decl) : Std.HashMap Var Ty :=
  d.foldBinders (fun m x t => m.insertIfNew x t.lay) {}

end Hpl.OwnFrag
end

section
namespace Hpl.OwnFrag

def litOk : Lit → Bool
  | .boxed .. | .static _ => false
  | .bool .. | .int .. | .f64 .. | .f32 .. | .nat .. | .erased .. | .str .. => true

def scalSlot : Slot → Bool
  | .usize _ => true
  | .scalar _ _ t => t.isScalar
  | .obj _ => false

def scalLit : Lit → Bool
  | .nat n => decide (n < 2 ^ 63)
  | .str _ | .boxed .. | .static _ => false
  | .bool .. | .int .. | .f64 .. | .f32 .. | .erased .. => true

def objIdx : Slot → Option Nat
  | .obj i => some i
  | _ => none

def exprKind : Expr → String
  | .lit _ => "lit" | .var _ => "var" | .call .. => "call" | .prim .. => "prim" | .ctor .. => "ctor" | .proj .. => "proj"
  | .conv cv _ => match cv.layKind with
    | .box => "box" | .unbox => "unbox" | .rebox => "boxReuse" | .natSmall => "natSmall" | .natBox => "natBox" | .retag => "retag" | .reshape => "reshape"
  | .pap .. => "pap" | .ap .. => "ap" | .arith .. => "arith" | .natCmp .. => "natCmp" | .mk .. => "mk" | .field .. => "field"
  | .vmk .. => "vmk" | .vfield .. => "vfield" | .op (.arr ..) _ => "aop" | .op .. => "op" | .reset .. => "reset" | .reuse .. => "reuse"
  | .wide .. => "wide"

private def lvWhy (cx : RcCheck.Cx) (t : Ty) : String :=
  match RcCheck.lv cx t with
  | [] => "a scalar (lv = [])"
  | l => s!"several references (lv: {l.length} paths)"

def primWhy (cx : RcCheck.Cx) (f : Lean.Name) : Option String :=
  if (RC.borrowedGets.find? (·.2.1 == f)).isSome then some s!"prim: an element the array lends ({f})"
  else if cx.consts.contains f then some s!"prim: a constant ({f})"
  else none

def exprWhy (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) : Expr → Option String
  | .lit l => if litOk l then none else some "lit: a persistent literal (boxed or static)"
  | .ctor _ size _ _ fs =>
    if !(fs.all fun q => (objIdx q.1).any (· < size)) then some "ctor: a field that is not an object slot"
    else if !decide ((fs.map fun q => objIdx q.1).Nodup) then some "ctor: a slot filled twice"
    else none
  | .proj (.obj _) _ => none
  | .proj sl _ => if scalSlot sl then none else some "proj: a scalar field of a type that is not a scalar"
  | e@(.conv cv _) => match cv.layKind with
    | .box => if cv.held.isScalar then none else some "box: a type that is not a scalar"
    | .unbox => if cv.held.isScalar then none else some "unbox: a type that is not a scalar"
    | .natBox | .natSmall | .retag => none
    | .rebox | .reshape => some s!"expression {exprKind e}"
  | .arith .. | .natCmp .. => none
  | .call f _ => if (ds[f]?).isSome then none else some s!"call: {f} is not a function of the program"
  | .prim f _ => primWhy cx f
  | .mk _ | .vmk _ _ | .field .. | .vfield .. => none
  | e@(.var ..) | e@(.pap ..) | e@(.ap ..) | e@(.op (.arr ..) _) | e@(.reset ..) | e@(.reuse ..) | e@(.wide ..) => some s!"expression {exprKind e}"
  | .op (.clo (.call _)) _ => none
  | .op (.clo o) _ => some s!"prim: a read of a closure ({o.sig.name})"
  | .op o _ => o.name?.bind (primWhy cx)

def jpFree (look : JoinId → Option RcCheck.JInfo) (ps : List (Var × Place.TL)) (body : Code) : Std.HashSet Var :=
  let rb := RcCheck.readsBinds body
  let bound := List.foldl (fun (x1 : Std.HashSet Var) x2 => x1.insert x2) ∅ (rb.2.fst ++ List.map (fun (x : Var × Place.TL) => x.fst) ps)
  List.foldl (fun (s : Std.HashSet Var) x => if bound.contains x = true then s else s.insert x) ∅
    (rb.fst ++ List.flatMap (fun j' => (Option.map (fun (x : RcCheck.JInfo) => x.free.toList) (look j')).getD []) rb.2.snd)

def retTyped (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) (f : Lean.Name) : Bool :=
  match ds[f]? with
  | some df => let τ := τOf df; (Code.rets df.body).all fun y => RcCheck.lv cx (τ.getD y .obj) == RcCheck.lv cx df.ret.lay
  | none => false

def retLv (cx : RcCheck.Cx) (ty : Ty) (r? : Option Ty) : Bool :=
  RcCheck.lv cx ty == [[]] || ((RcCheck.lv cx ty).isEmpty && (r?.any fun t => (RcCheck.lv cx t).isEmpty))

def letLv (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) (τ : Var → Ty) (ty : Ty) : Expr → Bool
  | .call f _ => RcCheck.lv cx ty == [[]] || (retTyped cx ds f &&
      match ds[f]? with
      | some df => RcCheck.lv cx ty == RcCheck.lv cx df.ret.lay
      | none => false)
  | .mk ys => RcCheck.lv cx ty == ys.zipIdx.flatMap fun q => (RcCheck.lv cx (τ q.1)).map (q.2 :: ·)
  | .vmk c ys => !(RcCheck.lv cx ty).contains [] &&
      (RcCheck.lv cx ty).filter (·.head? == some c) == ys.zipIdx.flatMap fun q => (RcCheck.lv cx (τ q.1)).map (c :: q.2 :: ·)
  | .lit l => RcCheck.lv cx ty == [[]] || scalLit l
  | .prim f _ => retLv cx ty cx.rets[f]?
  | .ctor _ size usize ssize _ => RcCheck.lv cx ty == [[]] || (size == 0 && usize == 0 && ssize == 0)
  | .proj (.obj _) _ => RcCheck.lv cx ty == [[]]
  | .proj _ _ | .arith .. | .natCmp .. => true
  | .conv cv _ => match cv.layKind with
    | .unbox | .natBox | .natSmall => true
    | .box | .rebox | .retag | .reshape => RcCheck.lv cx ty == [[]]
  | .field i y => !(RcCheck.lv cx (τ y)).contains [] && RcCheck.lv cx ty == under [i] (RcCheck.lv cx (τ y))
  | .vfield c i y => !(RcCheck.lv cx (τ y)).contains [] && !(RcCheck.lv cx (τ y)).contains [c] &&
      RcCheck.lv cx ty == under [c, i] (RcCheck.lv cx (τ y))
  | .var .. | .pap .. | .ap .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => RcCheck.lv cx ty == [[]]
  | .op (.clo (.call s)) _ => retLv cx ty (some s.ret)
  | .op o _ => catchall% retLv cx ty (o.sig?.map (·.ret))

def letWhy (cx : RcCheck.Cx) (ty : Ty) : Expr → String
  | .call .. => s!"a call's result of {lvWhy cx ty}, not the callee's result slots or returns"
  | .prim .. => s!"a prim's result of {lvWhy cx ty}, not of its result type"
  | .ctor .. => s!"a constructor with fields or scalar data, of {lvWhy cx ty}"
  | .mk _ => s!"a struct of {lvWhy cx ty}, not its fields' slots"
  | .vmk .. => s!"a by-value sum of {lvWhy cx ty}, not its fields' slots"
  | .proj .. => s!"a field of {lvWhy cx ty}"
  | .lit _ => s!"a literal of {lvWhy cx ty}"
  | .conv cv _ => match cv.layKind with
    | .box => s!"a box of {lvWhy cx ty}"
    | .unbox | .rebox | .natSmall | .natBox | .retag | .reshape => lvWhy cx ty
  | .field .. | .vfield .. =>
    s!"a field of {lvWhy cx ty}, not its variable's slots under its path, or of a variable with a slot at its whole value or constructor"
  | .var .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .op (.arr ..) _ | .reset .. | .reuse .. | .wide .. => lvWhy cx ty
  | .op .. => s!"a prim's result of {lvWhy cx ty}, not of its result type"

def argsTy (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) (τ : Var → Ty) : Expr → Bool
  | .call f ys => match ds[f]? with
    | some df => (ys.zip df.params).all fun q => RcCheck.lv cx (τ q.1) == RcCheck.lv cx q.2.2.lay
    | none => true
  | _ => true

def codeWhy (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) (τ : Var → Ty) (al : Var → Bool)
    (Γ : List (JoinId × RcCheck.JInfo)) (Δ : List Var) (c : Code) : Option String :=
  Code.walkP (fun (Γ, Δ) _ fc => match fc with
    | .let x ty _ e (_, k) =>
      match exprWhy cx ds e with
      | some m => some m
      | none =>
        if !(Expr.vars e).all (· ∈ Δ) then some s!"let x_{x}: reads a variable out of scope"
        else if x ∈ Δ then some s!"let x_{x}: bound twice"
        else if !letLv cx ds τ ty.lay e then some s!"let x_{x}: {letWhy cx ty.lay e}"
        else if RcCheck.lv cx ty.lay != RcCheck.lv cx (τ x) then some s!"let x_{x}: bound at types of other slots"
        else if !argsTy cx ds τ e then some s!"let x_{x}: an argument with other slots than its parameter"
        else if (aliasPath e).isSome && !al x then some s!"let x_{x}: a field not among the function's fields"
        else k (Γ, x :: Δ)
    | .cases x alts d =>
      if x.var ∉ Δ then some s!"cases x_{x}: out of scope"
      else match alts.findSome? (·.2.2 (Γ, Δ)) with
        | some m => some m
        | none => match d.bind (·.2 (Γ, Δ)) with
          | some m => some m
          | none => none
    | .ret x => if x.var ∈ Δ then none else some s!"ret x_{x}: out of scope"
    | .unreachable => none
    | .inc x _ (_, k) => if x ∈ Δ then k (Γ, Δ) else some s!"inc x_{x}: out of scope"
    | .dec x (_, k) => if x ∈ Δ then k (Γ, Δ) else some s!"dec x_{x}: out of scope"
    | .jp j ps jc (body, b) (_, k) =>
      if (Γ.lookup j).isSome then some s!"jp {j}: shadows a join point in scope"
      else if !decide ((ps.map (·.1)).Nodup) then some s!"jp {j}: a parameter twice"
      else if !(ps.all fun p => p.1 ∉ Δ) then some s!"jp {j}: a parameter bound outside"
      else if !(ps.all fun p => RcCheck.lv cx p.2.lay == RcCheck.lv cx (τ p.1)) then
        some s!"jp {j}: a parameter bound at types of other slots"
      else
        let Γ' := (j, { params := ps, free := jpFree (fun j' => Γ.lookup j') ps body, ct := jc }) :: Γ
        if (jpFree (fun j' => Γ.lookup j') ps body).toList.any al then some s!"jp {j}: a field (another name of a slot) free in the body"
        else match b (Γ', ps.map (·.1) ++ Δ) with
        | some m => some m
        | none => k (Γ', Δ)
    | .jmp j ys' => let ys := ys'.map (·.var); match Γ.lookup j with
      | none => some s!"jmp {j}: not in scope"
      | some info =>
        if !ys.all (· ∈ Δ) then some s!"jmp {j}: an argument out of scope"
        else if !decide ys.Nodup then some s!"jmp {j}: an argument twice"
        else if !ys.all (fun y => !info.free.contains y) then some s!"jmp {j}: an argument free in the body"
        else if ys.any al then some s!"jmp {j}: passes a field (another name of a slot)"
        else if !((ys.zip info.params).all fun q => RcCheck.lv cx (τ q.1) == RcCheck.lv cx q.2.2) then
          some s!"jmp {j}: an argument with other slots than its parameter"
        else none) (Γ, Δ) c

section
set_option linter.unusedSimpArgs false
variable {cx : RcCheck.Cx} {ds : Std.HashMap Lean.Name Decl} {τ : Var → Ty} {al : Var → Bool} {Γ : List (JoinId × RcCheck.JInfo)} {Δ : List Var}

attribute [irreducible] codeWhy

end

def declWhy (cx : RcCheck.Cx) (ds : Std.HashMap Lean.Name Decl) (d : Decl) : Option String :=
  if !decide ((d.formals.map (·.x)).Nodup) then some "a parameter twice"
  else
    let τ := τOf d
    let al := alOf d
    codeWhy cx ds (τ.getD · .obj) al.contains [] (d.formals.map (·.x)) d.body

def program (p : Program) : Array (Lean.Name × String) :=
  let ds := p.declMap
  p.decls.foldl (init := #[]) fun acc d => match declWhy (RcCheck.cxOf p) ds d with
    | none => acc
    | some m => acc.push (d.name, m)

def fragOk (p : Program) : Bool := (program p).isEmpty

end Hpl.OwnFrag
end

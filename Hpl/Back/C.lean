module

public import Hpl.Spec.C
import Lean.Compiler.ExternAttr
public import Lean.Compiler.ExternAttr
open Gear

public section

section
namespace Hpl.C
def Lit.print : Lit → String
  | .dec n => toString n
  | .decU n => s!"{n}u"
  | .u64 n => s!"UINT64_C({n})"
mutual
def Expr.print : Expr → String
  | .var x => x
  | .lit l => l.print
  | .sizeof t => s!"sizeof({t})"
  | .paren e => s!"({e.print})"
  | .cast t e => s!"({t.spell}){e.print}"
  | .bin op a b => s!"{a.print} {op.spell} {b.print}"
  | .tbin op a b => s!"{a.print}{op.spell}{b.print}"
  | .not e => s!"!{e.print}"
  | .cond c a b => s!"{c.print} ? {a.print} : {b.print}"
  | .rd f as => s!"{f.spell}({args as})"
  | .unreachableIf c e => s!"(\{ if ({c.print}) __builtin_unreachable(); {e.print}; })"
  | .raw t => t
  | .call f as => s!"{f.print}({args as})"
  | .str s => CText.cLit s
  | .member e m => s!"{e.print}.{m}"
  | .arrow e m => s!"{e.print}->{m}"
  | .index a i => s!"{a.print}[{i.print}]"
  | .addr e => s!"&{e.print}"
  | .deref e => s!"*{e.print}"
  | .compl e => s!"~{e.print}"
  | .braces es => "{" ++ args es ++ "}"
  | .desig f e => s!".{f} = {e.print}"
  | .pat p as => Lean.expandExternPattern p (prints as)
  | .neg e => s!"-{e.print}"
def prints : List Expr → List String
  | [] => []
  | e :: es => e.print :: prints es
def args : List Expr → String
  | [] => ""
  | [e] => e.print
  | e :: es => e.print ++ ", " ++ args es
end
def Callee.spell : Callee → String
  | .fn s | .ext s _ => s
  | .fx f => f.spell
  | .c f => f.print
def Stmt.clause : Stmt → String
  | .assign x e => s!"{x} = {e.print}"
  | .decl t x e => s!"{t.declare x} = {e.print}"
  | .call none f as => s!"{f.spell}({args as})"
  | .call (some x) f as => s!"{x} = {f.spell}({args as})"
  | .expr e => e.print
  | .set l e => s!"{l.print} = {e.print}"
  | _ => ""
def Attr.gnu : Attr → Option String
  | .cold => some "cold"
  | .used => some "used"
  | .weak => some "weak"
  | .noinline => some "noinline"
  | .noreturn => some "noreturn"
  | .destructor => some "destructor"
  | .aligned n => some s!"aligned({n})"
  | .alias t => some s!"alias(\"{t}\")"
  | .musttail => some "musttail"
  | .tlsInitialExec => some "tls_model(\"initial-exec\")"
  | .tlsLocalExec => some "tls_model(\"local-exec\")"
  | .tls | .rtHot | .rtAlways | .leanMalloc | .tkWeak | .tailCall | .tlsIe | .tlsLe | .leanAlways => none
def Attr.spell (a : Attr) : String := match a, a.gnu with
  | _, some g => s!"__attribute__(({g}))"
  | .tls, none => "_Thread_local"
  | .rtHot, none => "HPL_RT_HOT"
  | .rtAlways, none => "HPL_RT_ALWAYS"
  | .leanMalloc, none => "LEAN_ATTR_MALLOC"
  | .tkWeak, none => "HPL_TK_W"
  | .tailCall, none => "HPL_MUSTTAIL"
  | .tlsIe, none => "HPL_TLS_IE"
  | .tlsLe, none => "HPL_TLS_LE"
  | .leanAlways, none => "LEAN_ALWAYS_INLINE"
  | _, none => ""
def Stmt.isClause : Stmt → Bool
  | .assign .. | .decl .. | .call .. | .expr _ | .set .. => true
  | _ => false
private def Stmt.needsThenBlock (hasElse : Bool) : Stmt → Bool
  | .when .. | .unreachableIf _ => hasElse
  | .ite _ _ e => !hasElse || e.needsThenBlock hasElse
  | .forLoop _ _ _ b => b.needsThenBlock hasElse
  | _ => false
mutual
def Stmt.emitIn (pre sep acc : String) : Stmt → String
  | .assign x e => acc ++ s!"{x} = {e.print};" ++ sep
  | .decl t x e => acc ++ s!"{t.declare x} = {e.print};" ++ sep
  | .call none f as => acc ++ s!"{f.spell}({args as});" ++ sep
  | .call (some x) f as => acc ++ s!"{x} = {f.spell}({args as});" ++ sep
  | .block ss => Stmt.emitList pre sep (acc ++ "{" ++ sep) ss ++ "}" ++ sep
  | .switch e arms => Stmt.emitArms pre sep (acc ++ s!"switch ({e.print}) \{" ++ sep) arms ++ "}" ++ sep
  | .label l => acc ++ s!"{l}: ;" ++ sep
  | .goto l => acc ++ s!"goto {l};" ++ sep
  | .ret e => acc ++ s!"return {e.print};" ++ sep
  | .retCall mt f as => acc ++ s!"{if mt then Attr.tailCall.spell ++ " " else ""}return {f.spell}({args as});" ++ sep
  | .unreachableIf c => acc ++ s!"if ({c.print}) __builtin_unreachable();" ++ sep
  | .expr e => acc ++ s!"{e.print};" ++ sep
  | .set l e => acc ++ s!"{l.print} = {e.print};" ++ sep
  | .when c t =>
    let acc := acc ++ s!"if ({c.print}) "
    if t.needsThenBlock false then t.emitIn pre sep (acc ++ "{" ++ sep ++ pre) ++ "}" ++ sep
    else t.emitIn pre sep acc
  | .ite c t e =>
    let acc := acc ++ s!"if ({c.print}) "
    let acc := if t.needsThenBlock true then t.emitIn pre sep (acc ++ "{" ++ sep ++ pre) ++ "}"
      else acc ++ ((t.emitIn pre sep "").dropSuffix sep).toString
    e.emitIn pre sep (acc ++ " else ")
  | .retVoid => acc ++ "return;" ++ sep
  | .cont => acc ++ "continue;" ++ sep
  | .brk => acc ++ "break;" ++ sep
  | .staticAssert e m => acc ++ s!"_Static_assert({e.print}, {(Expr.str m).print});" ++ sep
  | .forLoop i c st b => b.emitIn pre sep (acc ++ s!"for ({", ".intercalate (i.map Stmt.clause)}; {c.print}; {", ".intercalate (st.map Stmt.clause)}) ")
  | .loop u ss =>
    let pragma := if u then (if sep == " " then "\n" else "") ++
      "#if defined(__clang__)\n_Pragma(\"clang loop unroll_count(2)\")\n#elif defined(__GNUC__)\n_Pragma(\"GCC unroll 2\")\n#endif\n" else ""
    Stmt.emitList pre sep (acc ++ pragma ++ "while (1) {" ++ sep) ss ++ "}" ++ sep
def Stmt.emitList (pre sep acc : String) : List Stmt → String
  | [] => acc
  | s :: ss => Stmt.emitList pre sep (s.emitIn pre sep (acc ++ pre)) ss
def Stmt.emitArms (pre sep acc : String) : List (Option Nat × Stmt) → String
  | [] => acc
  | (n, s) :: as => Stmt.emitArms pre sep (s.emitIn pre sep (acc ++ pre ++ match n with | some n => s!"case {n}: " | none => "default: ")) as
end
def Stmt.emit (acc : String) (s : Stmt) : String := s.emitIn "" "\n" acc
def Stmt.print (s : Stmt) : String := s.emit ""
def Stmt.printList (ss : List Stmt) : String := Stmt.emitList "" "\n" "" ss
def Scope.spell : Scope → String
  | .plain => ""
  | .leanExport => "LEAN_EXPORT"
  | .static => "static"
  | .hidden => "__attribute__((visibility(\"hidden\")))"
  | .extern => "extern"
def Inl.spell : Inl → String
  | .plain => ""
  | .hint => "inline"
  | .always => "inline __attribute__((always_inline))"
def Attr.group (out gs : List String) : List String :=
  if gs.isEmpty then out else out ++ [s!"__attribute__(({", ".intercalate gs}))"]
def Attr.spells (as : List Attr) : List String :=
  let (out, gs) := as.foldl (fun (out, gs) a => match a.gnu with
    | some g => (out, gs ++ [g])
    | none => (Attr.group out gs ++ [a.spell], [])) (([] : List String), ([] : List String))
  Attr.group out gs
def Link.spell (l : Link) : String :=
  " ".intercalate (([l.scope.spell, l.inl.spell] ++ Attr.spells l.attrs).filter (!·.isEmpty))
def Link.inlined (l : Link) : Link := if l.scope == .static then { l with inl := .always } else l
private def Link.pre (l : Link) : String := let s := l.spell; if s.isEmpty then "" else s ++ " "
def Fn.head (f : Fn) : String :=
  let ps := ", ".intercalate (f.params.map fun (t, x) => t.declare x)
  s!"{f.link.pre}{f.ret.spell} {f.sym}({if ps.isEmpty then "void" else ps})"
private def Fn.emit (acc : String) (f : Fn) (compact : Bool := false) : String :=
  let (first, pre) := match f.src with
    | some (file, l) => (s!"#line {l} {CText.cLit file}\n", s!"#line {l}\n")
    | none => ("", "")
  let sep := if compact && f.src.isNone then " " else "\n"
  Stmt.emitList pre sep (f.locals.foldl (fun acc (t, x) => acc ++ pre ++ s!"{t.declare x};" ++ sep) (acc ++ first ++ s!"{f.head} \{" ++ sep)) f.body ++ "}\n"
private def Fn.print (f : Fn) : String := f.emit ""
def protoHead (l : Link) (r : Ty) (x : String) (ps : List (Ty × String)) : String :=
  l.pre ++ s!"{r.spell} {x}({if ps.isEmpty then "void" else ", ".intercalate (ps.map fun (t, y) => if y.isEmpty then t.spell else t.declare y)})"
private def Item.emitWith (compact : Bool) (acc : String) : Item → String
  | .fn f => f.emit acc compact
  | .proto l r x ps => acc ++ protoHead l r x ps ++ ";\n"
  | .global l t x init => acc ++ l.pre ++ t.declare x ++ (match init with | some e => s!" = {e.print}" | none => "") ++ ";\n"
  | .staticAssert e m => acc ++ s!"_Static_assert({e.print}, {(Expr.str m).print});\n"
def Item.emit (acc : String) (i : Item) : String := i.emitWith false acc
def Item.print (i : Item) : String := i.emit ""

structure Rename where
  var : String → String := id
  sym : String → String := id
  text : String → String := id

section Rename
variable (r : Rename)
mutual
def Ty.ren : Ty → Ty
  | .raw s => .raw (r.text s)
  | .named n => .named (r.text n)
  | .ptr t => .ptr (Ty.ren t)
  | .const t => .const (Ty.ren t)
  | .arr t => .arr (Ty.ren t)
  | .fnPtr t ps => .fnPtr (Ty.ren t) (Ty.rens ps)
  | .restrict t => .restrict (Ty.ren t)
  | .arrN t n => .arrN (Ty.ren t) n
  | .agg ts xs => .agg (Ty.rens ts) xs
  | .uni ts xs => .uni (Ty.rens ts) xs
  | .atomic t => .atomic (Ty.ren t)
  | t@.bool | t@.u8 | t@.u16 | t@.u32 | t@.u64 | t@.size | t@.int | t@.uint | t@.obj | t@.i64 | t@.f32 | t@.f64 | t@.char | t@.void => t
def Ty.rens : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.ren t :: Ty.rens ts
end
mutual
def Expr.ren : Expr → Expr
  | .var x => .var (r.var x)
  | .lit l => .lit l
  | .sizeof t => .sizeof (r.text t)
  | .paren e => .paren (Expr.ren e)
  | .cast t e => .cast (Ty.ren r t) (Expr.ren e)
  | .bin o a b => .bin o (Expr.ren a) (Expr.ren b)
  | .tbin o a b => .tbin o (Expr.ren a) (Expr.ren b)
  | .not e => .not (Expr.ren e)
  | .cond c a b => .cond (Expr.ren c) (Expr.ren a) (Expr.ren b)
  | .rd f as => .rd f (Expr.rens as)
  | .unreachableIf c e => .unreachableIf (Expr.ren c) (Expr.ren e)
  | .raw t => .raw (r.text t)
  | .call f as => .call (Expr.ren f) (Expr.rens as)
  | .str s => .str s
  | .member e m => .member (Expr.ren e) m
  | .arrow e m => .arrow (Expr.ren e) m
  | .index a i => .index (Expr.ren a) (Expr.ren i)
  | .addr e => .addr (Expr.ren e)
  | .deref e => .deref (Expr.ren e)
  | .compl e => .compl (Expr.ren e)
  | .braces es => .braces (Expr.rens es)
  | .desig f e => .desig f (Expr.ren e)
  | .pat p as => .pat (r.text p) (Expr.rens as)
  | .neg e => .neg (Expr.ren e)
def Expr.rens : List Expr → List Expr
  | [] => []
  | e :: es => Expr.ren e :: Expr.rens es
end
def Callee.ren : Callee → Callee
  | .fn s => .fn (r.sym s)
  | .ext s n => .ext (r.sym s) n
  | .fx f => .fx f
  | .c f => .c (Expr.ren r f)
mutual
def Stmt.ren : Stmt → Stmt
  | .assign x e => .assign (r.var x) (Expr.ren r e)
  | .decl t x e => .decl (Ty.ren r t) (r.var x) (Expr.ren r e)
  | .call x f as => .call (x.map r.var) (Callee.ren r f) (Expr.rens r as)
  | .block ss => .block (Stmt.rens ss)
  | .switch e arms => .switch (Expr.ren r e) (Stmt.renArms arms)
  | .label l => .label l
  | .goto l => .goto l
  | .ret e => .ret (Expr.ren r e)
  | .retCall mt f as => .retCall mt (Callee.ren r f) (Expr.rens r as)
  | .unreachableIf c => .unreachableIf (Expr.ren r c)
  | .expr e => .expr (Expr.ren r e)
  | .set l e => .set (Expr.ren r l) (Expr.ren r e)
  | .when c t => .when (Expr.ren r c) (Stmt.ren t)
  | .ite c t e => .ite (Expr.ren r c) (Stmt.ren t) (Stmt.ren e)
  | .retVoid => .retVoid
  | .cont => .cont
  | .brk => .brk
  | .loop u ss => .loop u (Stmt.rens ss)
  | .staticAssert e m => .staticAssert (Expr.ren r e) m
  | .forLoop i c st b => .forLoop (Stmt.rens i) (Expr.ren r c) (Stmt.rens st) (Stmt.ren b)
def Stmt.rens : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.ren s :: Stmt.rens ss
def Stmt.renArms : List (Option Nat × Stmt) → List (Option Nat × Stmt)
  | [] => []
  | (n, s) :: as => (n, Stmt.ren s) :: Stmt.renArms as
end
private def renVar (p : Ty × String) : Ty × String := (Ty.ren r p.1, r.var p.2)
def Fn.ren (f : Fn) : Fn :=
  { f with ret := Ty.ren r f.ret, sym := r.sym f.sym, params := f.params.map (renVar r), locals := f.locals.map (renVar r), body := Stmt.rens r f.body }
def Item.ren : Item → Item
  | .fn f => .fn (Fn.ren r f)
  | .proto l t x ps => .proto l (Ty.ren r t) (r.sym x) (ps.map (renVar r))
  | .global l t x i => .global l (Ty.ren r t) (r.sym x) (i.map (Expr.ren r))
  | .staticAssert e m => .staticAssert (Expr.ren r e) m
end Rename

def Rename.vars (σ : Std.HashMap String String) : Rename := { var := fun x => σ.getD x x }
def Rename.syms (σ : Std.HashMap String String) : Rename := { var := fun x => σ.getD x x, sym := fun x => σ.getD x x }
def Fn.alpha (σ : Std.HashMap String String) (f : Fn) : Fn := f.ren (.vars σ)
def Item.alpha (σ : Std.HashMap String String) (i : Item) : Item := i.ren (.vars σ)

section Idents
def patNames (p : String) (a : Array String := #[]) : Array String :=
  let flush (a : Array String) (w : String) : Array String := if w.isEmpty || w.front.isDigit then a else a.push w
  let (a, w) := p.foldl (fun (a, w) c => if c.isAlphanum || c == '_' then (a, w.push c) else (flush a w, "")) (a, "")
  flush a w
mutual
def Expr.ids : Expr → Array String → Array String
  | .var x, a => a.push x
  | .lit _, a | .sizeof _, a | .raw _, a | .str _, a => a
  | .paren e, a | .not e, a | .addr e, a | .deref e, a | .compl e, a | .neg e, a | .cast _ e, a | .member e _, a | .arrow e _, a | .desig _ e, a => Expr.ids e a
  | .bin _ x y, a | .tbin _ x y, a | .index x y, a | .unreachableIf x y, a => Expr.ids y (Expr.ids x a)
  | .cond c x y, a => Expr.ids y (Expr.ids x (Expr.ids c a))
  | .rd f as, a => Expr.idsList as (a.push f.spell)
  | .call f as, a => Expr.idsList as (Expr.ids f a)
  | .braces es, a => Expr.idsList es a
  | .pat p as, a => Expr.idsList as (patNames p a)
def Expr.idsList : List Expr → Array String → Array String
  | [], a => a
  | e :: es, a => Expr.idsList es (Expr.ids e a)
end
def Callee.ids : Callee → Array String → Array String
  | .fn s, a | .ext s _, a => a.push s
  | .fx f, a => a.push f.spell
  | .c f, a => Expr.ids f a
mutual
def Stmt.ids : Stmt → Array String → Array String
  | .assign x e, a | .decl _ x e, a => Expr.ids e (a.push x)
  | .call x f as, a => Expr.idsList as (Callee.ids f (match x with | some x => a.push x | none => a))
  | .retCall _ f as, a => Expr.idsList as (Callee.ids f a)
  | .block ss, a | .loop _ ss, a => Stmt.idsList ss a
  | .switch e arms, a => Stmt.idsArms arms (Expr.ids e a)
  | .label _, a | .goto _, a | .retVoid, a | .cont, a | .brk, a => a
  | .ret e, a | .unreachableIf e, a | .expr e, a | .staticAssert e _, a => Expr.ids e a
  | .set l e, a => Expr.ids e (Expr.ids l a)
  | .when c t, a => Stmt.ids t (Expr.ids c a)
  | .ite c t e, a => Stmt.ids e (Stmt.ids t (Expr.ids c a))
  | .forLoop i c st b, a => Stmt.ids b (Stmt.idsList st (Expr.ids c (Stmt.idsList i a)))
def Stmt.idsList : List Stmt → Array String → Array String
  | [], a => a
  | s :: ss, a => Stmt.idsList ss (Stmt.ids s a)
def Stmt.idsArms : List (Option Nat × Stmt) → Array String → Array String
  | [], a => a
  | (_, s) :: as, a => Stmt.idsArms as (Stmt.ids s a)
end
def Fn.refs (f : Fn) (a : Array String := #[]) : Array String := Stmt.idsList f.body a
def Item.refs (i : Item) (a : Array String := #[]) : Array String := match i with
  | .fn f => f.refs a
  | .global _ _ _ (some e) | .staticAssert e _ => Expr.ids e a
  | _ => a
def Item.ids (i : Item) (a : Array String := #[]) : Array String := match i with
  | .fn f => f.refs (a.push f.sym)
  | .proto _ _ x _ | .global _ _ x none => a.push x
  | .global _ _ x (some e) => Expr.ids e (a.push x)
  | .staticAssert e _ => Expr.ids e a
variable (f : String → Array String → Array String) in
mutual
def Ty.frags : Ty → Array String → Array String
  | .raw s, a | .named s, a => f s a
  | .ptr t, a | .const t, a | .arr t, a | .restrict t, a | .atomic t, a => Ty.frags t a
  | .arrN t n, a => match n with
    | .num _ => Ty.frags t a
    | .closureMaxArgs => f n.spell (Ty.frags t a)
  | .fnPtr r ps, a => Ty.fragsList ps (Ty.frags r a)
  | .agg ts _, a | .uni ts _, a => Ty.fragsList ts a
  | .bool, a | .u8, a | .u16, a | .u32, a | .u64, a | .size, a | .int, a | .uint, a | .obj, a | .i64, a | .f32, a | .f64, a | .char, a | .void, a => a
def Ty.fragsList : List Ty → Array String → Array String
  | [], a => a
  | t :: ts, a => Ty.fragsList ts (Ty.frags t a)
end
variable (f : String → Array String → Array String) in
mutual
def Expr.frags : Expr → Array String → Array String
  | .sizeof t, a | .raw t, a => f t a
  | .pat p as, a => Expr.fragsList as (f p a)
  | .cast t e, a => Expr.frags e (Ty.frags f t a)
  | .var _, a | .lit _, a | .str _, a => a
  | .paren e, a | .not e, a | .addr e, a | .deref e, a | .compl e, a | .neg e, a | .member e _, a | .arrow e _, a | .desig _ e, a => Expr.frags e a
  | .bin _ x y, a | .tbin _ x y, a | .index x y, a | .unreachableIf x y, a => Expr.frags y (Expr.frags x a)
  | .cond c x y, a => Expr.frags y (Expr.frags x (Expr.frags c a))
  | .rd _ as, a | .braces as, a => Expr.fragsList as a
  | .call g as, a => Expr.fragsList as (Expr.frags g a)
def Expr.fragsList : List Expr → Array String → Array String
  | [], a => a
  | e :: es, a => Expr.fragsList es (Expr.frags e a)
end
def Callee.frags (f : String → Array String → Array String) : Callee → Array String → Array String
  | .c g, a => Expr.frags f g a
  | .fn _, a | .ext .., a | .fx _, a => a
variable (f : String → Array String → Array String) in
mutual
def Stmt.frags : Stmt → Array String → Array String
  | .decl t _ e, a => Expr.frags f e (Ty.frags f t a)
  | .assign _ e, a | .ret e, a | .unreachableIf e, a | .expr e, a | .staticAssert e _, a => Expr.frags f e a
  | .call _ g as, a | .retCall _ g as, a => Expr.fragsList f as (Callee.frags f g a)
  | .block ss, a | .loop _ ss, a => Stmt.fragsList ss a
  | .switch e arms, a => Stmt.fragsArms arms (Expr.frags f e a)
  | .label _, a | .goto _, a | .retVoid, a | .cont, a | .brk, a => a
  | .set l e, a => Expr.frags f e (Expr.frags f l a)
  | .when c t, a => Stmt.frags t (Expr.frags f c a)
  | .ite c t e, a => Stmt.frags e (Stmt.frags t (Expr.frags f c a))
  | .forLoop i c st b, a => Stmt.frags b (Stmt.fragsList st (Expr.frags f c (Stmt.fragsList i a)))
def Stmt.fragsList : List Stmt → Array String → Array String
  | [], a => a
  | s :: ss, a => Stmt.fragsList ss (Stmt.frags s a)
def Stmt.fragsArms : List (Option Nat × Stmt) → Array String → Array String
  | [], a => a
  | (_, s) :: as, a => Stmt.fragsArms as (Stmt.frags s a)
end
def Item.frags (f : String → Array String → Array String) (i : Item) (a : Array String) : Array String :=
  let tys (ps : List (Ty × String)) (a : Array String) : Array String := Ty.fragsList f (ps.map (·.1)) a
  match i with
  | .fn g => Stmt.fragsList f g.body (tys g.locals (tys g.params (Ty.frags f g.ret a)))
  | .proto _ r _ ps => tys ps (Ty.frags f r a)
  | .global _ t _ init => (init.map (Expr.frags f · (Ty.frags f t a))).getD (Ty.frags f t a)
  | .staticAssert e _ => Expr.frags f e a
end Idents
def BinOp.prec : BinOp → Nat
  | .mul | .div | .mod => 3 | .add | .sub => 4 | .shl | .shr => 5 | .lt | .le | .gt | .ge => 6 | .eq | .ne => 7
  | .band => 8 | .bxor => 9 | .bor => 10 | .land => 11 | .lor => 12
private def BinOp.rightPrec (op : BinOp) : Nat := op.prec - 1
private def postfixPrec : Nat := 1
private def unaryPrec : Nat := 2
private def condPrec : Nat := 13
def Expr.prec : Expr → Nat
  | .bin op _ _ | .tbin op _ _ => op.prec
  | .cond .. => condPrec
  | .not _ | .cast .. | .addr _ | .deref _ | .compl _ | .neg _ => unaryPrec
  | _ => postfixPrec
private def Expr.fits (e : Expr) (limit : Nat) : Bool := e.prec ≤ limit
def Expr.asRightOperand (e : Expr) (op : BinOp) : Expr :=
  if e.fits op.rightPrec then e else .paren e
mutual
private def Expr.parsesAt (limit : Nat) (e : Expr) : Bool :=
  e.fits limit && match e with
  | .bin op a b | .tbin op a b => Expr.parsesAt op.prec a && Expr.parsesAt op.rightPrec b
  | .cond c a b => Expr.parsesAt (condPrec - 1) c && Expr.parsesAt condPrec a && Expr.parsesAt condPrec b
  | .not e | .cast _ e | .addr e | .deref e | .compl e | .neg e => Expr.parsesAt unaryPrec e
  | .paren e | .desig _ e => Expr.parsesAt condPrec e
  | .rd _ as | .braces as | .pat _ as => Expr.allParse as
  | .unreachableIf c e => Expr.parsesAt condPrec c && Expr.parsesAt condPrec e
  | .call f as => Expr.parsesAt postfixPrec f && Expr.allParse as
  | .member e _ | .arrow e _ => Expr.parsesAt postfixPrec e
  | .index a i => Expr.parsesAt postfixPrec a && Expr.parsesAt condPrec i
  | .var _ | .lit _ | .sizeof _ | .raw _ | .str _ => true
def Expr.allParse : List Expr → Bool
  | [] => true
  | e :: es => Expr.parsesAt condPrec e && Expr.allParse es
end
def Expr.parses (e : Expr) : Bool := e.parsesAt condPrec
def Callee.parses : Callee → Bool
  | .c f => f.parsesAt postfixPrec
  | .fn _ | .ext .. | .fx _ => true
mutual
def Stmt.parses : Stmt → Bool
  | .assign _ e | .decl _ _ e | .ret e | .unreachableIf e | .expr e => e.parses
  | .set l e => l.parses && e.parses
  | .when c t => c.parses && t.parses
  | .ite c t e => c.parses && t.parses && e.parses
  | .retVoid | .cont | .brk => true
  | .staticAssert e _ => e.parses
  | .call _ c as | .retCall _ c as => c.parses && Expr.allParse as
  | .block ss | .loop _ ss => Stmt.allParse ss
  | .switch e arms => e.parses && Stmt.armsParse arms
  | .label _ | .goto _ => true
  | .forLoop i c st b => Stmt.allParse i && c.parses && Stmt.allParse st && b.parses && i.all Stmt.isClause && st.all (fun s => s.isClause && !(s matches .decl ..)) && (i.length ≤ 1 || i.all (!· matches .decl ..))
def Stmt.allParse : List Stmt → Bool
  | [] => true
  | s :: ss => s.parses && Stmt.allParse ss
def Stmt.armsParse : List (Option Nat × Stmt) → Bool
  | [] => true
  | (_, s) :: as => s.parses && Stmt.armsParse as
end
def Fn.parses (f : Fn) : Bool := Stmt.allParse f.body
inductive Rhs where
  | pure (e : Expr)
  | call (f : Callee) (args : List Expr)
  | ite (c : Expr) (a b : List Stmt × Rhs)
  deriving Inhabited
def Rhs.into (x : Option String) : Rhs → List Stmt
  | .pure e => match x with
    | some x => [.assign x e]
    | none => []
  | .call f as => [.call x f as]
  | .ite c (sa, a) (sb, b) => [.ite c (.block (sa ++ a.into x)) (.block (sb ++ b.into x))]
end Hpl.C
end

section
namespace Hpl.C
open Hpl.Interp (Val Obj Cell OV)
inductive LinkCond | rtStart | rtMain | rtApply | allocHpl | mainModule | stackSize | threadWorkers | platThreads
  deriving Inhabited, BEq, DecidableEq

def LinkCond.macro : LinkCond → String
  | .rtStart => "HPL_RT_START"
  | .rtMain => "HPL_RT_MAIN"
  | .rtApply => "HPL_RT_APPLY"
  | .allocHpl => "HPL_ALLOC_HPL"
  | .mainModule => "HPL_MAIN_MODULE"
  | .stackSize => "HPL_STACK_SIZE"
  | .threadWorkers => "HPL_THREAD_WORKERS"
  | .platThreads => "HPL_PLAT_HAS_THREADS"

def LinkCond.valued : LinkCond → Bool
  | .platThreads => true
  | _ => false

structure LinkCfg where
  rtStart : Bool := false
  rtMain : Bool := false
  rtApply : Bool := false
  allocHpl : Bool := false
  mainModule : Bool := false
  stackSize : Bool := false
  threadWorkers : Bool := false
  platThreads : Bool := false
  deriving Inhabited, BEq

def LinkCfg.holds (k : LinkCfg) : LinkCond → Bool
  | .rtStart => k.rtStart
  | .rtMain => k.rtMain
  | .rtApply => k.rtApply
  | .allocHpl => k.allocHpl
  | .mainModule => k.mainModule
  | .stackSize => k.stackSize
  | .threadWorkers => k.threadWorkers
  | .platThreads => k.platThreads

inductive Knob | thrSched | tkObjs | tsanControl | profileWrap | noProtos | ffiImpl | poolBytes | mutantDrop | walkCount | checkString | noInt128 | testInclude
  deriving Inhabited, BEq, DecidableEq

def Knob.macro : Knob → String
  | .thrSched => "HPL_THR_SCHED"
  | .tkObjs => "HPL_TK_OBJS"
  | .tsanControl => "HPL_TSAN_CONTROL"
  | .profileWrap => "HPL_PROFILE_WRAP"
  | .noProtos => "HPL_NO_PROTOS"
  | .ffiImpl => "HPL_FFI_IMPL"
  | .poolBytes => "HPL_POOL_BYTES"
  | .mutantDrop => "HPL_TEST_MUTANT_DROP"
  | .walkCount => "HPL_TEST_WALK_COUNT"
  | .checkString => "HPL_RT_STR_CHECK"
  | .noInt128 => "HPL_NO_INT128"
  | .testInclude => "HPL_TEST_INCLUDE"

inductive Guard
  | prelude
  | drop
  | simd
  | fnTy (s : String)
  | ffi (s : String)
  | cb (s : String)
  | cType (c : String)
  | header (g : String)
  | impl (g : String)
  deriving Inhabited, BEq

def Guard.macro : Guard → String
  | .prelude => "HPL_PRELUDE"
  | .drop => "HPL_DROP_PRELUDE"
  | .simd => "HPL_SIMD_TYPES"
  | .fnTy s => s!"HPL_FN_{s}"
  | .ffi s => s!"HPL_F_{s}"
  | .cb s => s!"HPL_CB_{s}"
  | .cType c => s!"HPL_C_{c}"
  | .header g => s!"HPL_H_{g}"
  | .impl g => s!"HPL_IMPL_{g}"

inductive FnMacro
  | dropExcl | resetCopy | unpred | s2v | v2s | rtFlat | inplace | flatCheck | strCheck | bn | bnRaw
  | intBoth | intSlow | walkCopy | tsanSeed | stringify | expand | sym | gmpBinary
  deriving Inhabited, BEq

def FnMacro.signature : FnMacro → String × List String
  | .dropExcl => ("HPL_DROP_EXCL", ["o"])
  | .resetCopy => ("HPL_RESET_COPY", ["x", "tag", "objs", "ssz"])
  | .unpred => ("HPL_UNPRED", ["c"])
  | .s2v => ("HPL_S2V", ["VT", "s"])
  | .v2s => ("HPL_V2S", ["R", "VT", "w"])
  | .rtFlat => ("HPL_RT_FLAT", ["o"])
  | .inplace => ("HPL_RT_INPLACE", ["hdr"])
  | .flatCheck => ("hpl_rt_flat_ck", ["s", "hdr", "es", "k"])
  | .strCheck => ("hpl_rt_str_ck", ["s", "k"])
  | .bn => ("HPL_BN", ["o"])
  | .bnRaw => ("HPL_BN_RAW", ["o"])
  | .intBoth => ("HPL_I_BOTH", ["a", "b"])
  | .intSlow => ("HPL_I_SLOW", ["F", "a", "b"])
  | .walkCopy => ("HPL_WALK_COPY", ["a", "b"])
  | .tsanSeed => ("HPL_TSAN_SEED", [])
  | .stringify => ("HPL_SYM3", ["p"])
  | .expand => ("HPL_SYM2", ["p"])
  | .sym => ("HPL_SYM", ["s"])
  | .gmpBinary => ("HPL_BNG_Z2", ["F", "a1", "a2", "isInt"])

def FnMacro.spell (m : FnMacro) : String := m.signature.1
def FnMacro.call (m : FnMacro) (as : List Expr) : Expr := .call (.var m.spell) as

inductive MacroStep
  | stmt (s : Stmt)
  | uninit (t : Ty) (x : String)
  | like (e : Expr) (x : String) (init : Expr)
  deriving Inhabited, BEq

def MacroStep.print : MacroStep → String
  | .stmt s => s.print
  | .uninit t x => s!"{t.declare x};\n"
  | .like e x init => s!"__typeof__({e.print}) {x} = {init.print};\n"

def MacroStep.ren (r : Rename) : MacroStep → MacroStep
  | .stmt s => .stmt (s.ren r)
  | .uninit t x => .uninit (t.ren r) (r.var x)
  | .like e x init => .like (e.ren r) (r.var x) (init.ren r)

def MacroStep.ids (a : Array String) : MacroStep → Array String
  | .stmt s => s.ids a
  | .uninit _ x => a.push x
  | .like e x init => init.ids (e.ids (a.push x))

inductive Replacement
  | expr (e : Expr)
  | once (ss : List Stmt)
  | seq (ss : List MacroStep)
  | value (ss : List MacroStep) (result : Expr)
  | stringify (x : String)
  | concat (es : List Expr)
  deriving Inhabited, BEq

def Replacement.print : Replacement → String
  | .expr e => e.print
  | .once ss => "do { " ++ (Stmt.printList ss).replace "\n" " " ++ "} while (0)"
  | .seq ss => ((String.join (ss.map MacroStep.print)).dropSuffix ";\n").toString.replace "\n" " "
  | .value ss e => "({ " ++ (String.join (ss.map MacroStep.print)).replace "\n" " " ++ e.print ++ "; })"
  | .stringify x => "#" ++ x
  | .concat es => " ".intercalate (prints es)

def Replacement.ren (r : Rename) : Replacement → Replacement
  | .expr e => .expr (e.ren r)
  | .once ss => .once (Stmt.rens r ss)
  | .seq ss => .seq (ss.map (·.ren r))
  | .value ss e => .value (ss.map (·.ren r)) (e.ren r)
  | .stringify x => .stringify x
  | .concat es => .concat (Expr.rens r es)

def Replacement.ids : Replacement → Array String
  | .expr e => e.ids #[]
  | .once ss => Stmt.idsList ss #[]
  | .seq ss => ss.foldl MacroStep.ids #[]
  | .value ss e => e.ids (ss.foldl MacroStep.ids #[])
  | .stringify x => #[x]
  | .concat es => Expr.idsList es #[]

def FnMacro.ren (m : FnMacro) (r : Rename) (body : Replacement) : Replacement :=
  let keep (f : String → String) (s : String) := if m.signature.2.contains s then s else f s
  body.ren { var := keep r.var, sym := keep r.sym, text := keep r.text }

inductive Macro
  | knob (k : Knob)
  | guard (g : Guard)
  | elf
  | linux
  | apple
  | clang
  | hasAttribute
  | hasBuiltin
  | gnu | glibc | byteOrder | littleEndian | ptrMax | u64Max | x86_64 | int128 | leanMi | leanTsan | rawLoad
  | fnMacro (m : FnMacro)
  | attr (a : Attr)
  deriving Inhabited, BEq

def Macro.spell : Macro → String
  | .knob k => k.macro
  | .guard g => g.macro
  | .elf => "__ELF__"
  | .linux => "__linux__"
  | .apple => "__APPLE__"
  | .clang => "__clang__"
  | .hasAttribute => "__has_attribute"
  | .hasBuiltin => "__has_builtin"
  | .gnu => "__GNUC__"
  | .glibc => "__GLIBC__"
  | .byteOrder => "__BYTE_ORDER__"
  | .littleEndian => "__ORDER_LITTLE_ENDIAN__"
  | .ptrMax => "UINTPTR_MAX"
  | .u64Max => "UINT64_MAX"
  | .x86_64 => "__x86_64__"
  | .int128 => "__SIZEOF_INT128__"
  | .leanMi => "LEAN_MIMALLOC"
  | .leanTsan => "LEAN_TSAN"
  | .rawLoad => "hpl_raw_load"
  | .fnMacro m => m.spell
  | .attr a => a.spell

inductive Pp
  | link (c : LinkCond)
  | defined (m : Macro)
  | not (p : Pp)
  | and (a b : Pp)
  | hasAttr (a : Attr)
  | hasBuiltin (name : String)
  | eq (a b : Macro)
  deriving Inhabited, BEq

def Pp.print : Pp → String
  | .link c => if c.valued then c.macro else s!"defined({c.macro})"
  | .defined m => s!"defined({m.spell})"
  | .not (.eq a b) => s!"{a.spell} != {b.spell}"
  | .not (.and a b) => s!"!({a.print} && {b.print})"
  | .not p => "!" ++ p.print
  | .and a b => a.print ++ " && " ++ b.print
  | .hasBuiltin n => s!"__has_builtin({n})"
  | .eq a b => s!"{a.spell} == {b.spell}"
  | .hasAttr a => s!"__has_attribute({(a.gnu.getD a.spell)})"

def Pp.opening : Pp → String
  | .defined m => s!"#ifdef {m.spell}"
  | .not (.defined m) => s!"#ifndef {m.spell}"
  | .link c => if c.valued then s!"#if {c.macro}" else s!"#ifdef {c.macro}"
  | .not (.link c) => if c.valued then s!"#if !{c.macro}" else s!"#ifndef {c.macro}"
  | p => s!"#if {p.print}"

def Pp.resolve (k : LinkCfg) : Pp → Sum Bool Pp
  | .link c => .inl (k.holds c)
  | .defined m => .inr (.defined m)
  | .hasAttr a => .inr (.hasAttr a)
  | .hasBuiltin n => .inr (.hasBuiltin n)
  | .eq a b => .inr (.eq a b)
  | .not p => match p.resolve k with
    | .inl b => .inl !b
    | .inr q => .inr (.not q)
  | .and a b => match a.resolve k, b.resolve k with
    | .inl false, _ | _, .inl false => .inl false
    | .inl true, r | r, .inl true => r
    | .inr x, .inr y => .inr (.and x y)

inductive Top where
  | item (i : Item) (compact : Bool := false)
  | include (h : String)
  | legacy (text : String) (syms : List String := []) (refs : List String := []) (glob : List String := [])
  | decl (text : String) (names : List String)
  | typedef (t : Ty) (name : String)
  | comment (text : String)
  | structDef (tag : String) (tys : List Ty) (names : List String)
  | ext (t : Ty) (x : String)
  | asmProto (link : Link) (ret : Ty) (sym : String) (params : List (Ty × String)) (label : String)
  | ifs (arms : List (Pp × List Top)) (els : List Top)
  | define (m : Macro)
  | attrMacro (m : Attr) (attrs : List Attr)
  | knob (k : Knob) (dflt : Nat)
  | fnMacro (m : FnMacro) (body : Replacement)
  | valueMacro (name : String) (value : Expr)
  | includeMacro (k : Knob)
  | vector (t : Ty) (name : String) (bytes : Expr) (alignment : Option Expr := none) (mayAlias : Bool := false)
  | error (msg : String)
  deriving Inhabited, BEq

def Top.staticFn (ret : Ty) (sym : String) (params : List (Ty × String)) (body : List Stmt)
    (inl : Inl := .hint) (attrs : List Attr := []) (compact : Bool := false)
    (locals : List (Ty × String) := []) : Top :=
  .item (.fn { link := { scope := .static, inl, attrs }, ret, sym, params, locals, body }) compact

def Top.guarded (g : Guard) (body : List Top) : Top := .ifs [(.not (.defined (.guard g)), .define (.guard g) :: body)] []

mutual
def Top.print : Top → String
  | .item i compact => i.emitWith compact ""
  | .include h => s!"#include <{h}>\n"
  | .legacy t _ _ _ => t
  | .decl t _ => t
  | .typedef t x => s!"typedef {t.declare x};\n"
  | .comment s => s!"/* {s} */\n"
  | .structDef tag ts xs => s!"typedef struct {tag} \{ {Ty.fields ts xs}} {tag};\n"
  | .ext t x => s!"extern {t.declare x};\n"
  | .asmProto l r x ps lbl => protoHead l r x ps ++ s!" __asm__({(FnMacro.sym.call [.str lbl]).print});\n"
  | .ifs arms els => Top.printArms true arms ++ (if els.isEmpty then "" else "#else\n" ++ Top.printList els) ++ "#endif\n"
  | .define m => s!"#define {m.spell}\n"
  | .attrMacro m as => s!"#define {" ".intercalate (m.spell :: Attr.spells as)}\n"
  | .knob k d => s!"#ifndef {k.macro}\n#define {k.macro} {d}\n#endif\n"
  | .fnMacro m b => s!"#define {m.spell}({", ".intercalate m.signature.2}) {b.print}\n"
  | .valueMacro x e => s!"#define {x} {e.print}\n"
  | .includeMacro k => s!"#include {k.macro}\n"
  | .vector t x n alignment mayAlias =>
    let attrs := [s!"vector_size({n.print})"] ++ (alignment.toList.map fun a => s!"aligned({a.print})") ++
      (if mayAlias then ["may_alias"] else [])
    s!"typedef {t.declare x} __attribute__(({", ".intercalate attrs}));\n"
  | .error m => s!"#error \"{m}\"\n"
def Top.printList : List Top → String
  | [] => ""
  | t :: ts => Top.print t ++ Top.printList ts
def Top.printArms (first : Bool) : List (Pp × List Top) → String
  | [] => ""
  | (p, b) :: as => (if first then p.opening else "#elif " ++ p.print) ++ "\n" ++ Top.printList b ++ Top.printArms false as
end

def Top.pick (acc : List (Pp × List Top)) : List (Sum Bool Pp × List Top) → List Top → List Top
  | [], els => if acc.isEmpty then els else [.ifs acc.reverse els]
  | (.inl false, _) :: rest, els => Top.pick acc rest els
  | (.inl true, b) :: _, _ => if acc.isEmpty then b else [.ifs acc.reverse b]
  | (.inr q, b) :: rest, els => Top.pick ((q, b) :: acc) rest els

mutual
def Top.resolve (k : LinkCfg) : Top → List Top
  | .ifs arms els => Top.pick [] (Top.resolveArms k arms) (Top.resolveList k els)
  | t => [t]
def Top.resolveList (k : LinkCfg) : List Top → List Top
  | [] => []
  | t :: ts => Top.resolve k t ++ Top.resolveList k ts
def Top.resolveArms (k : LinkCfg) : List (Pp × List Top) → List (Sum Bool Pp × List Top)
  | [] => []
  | (p, b) :: as => (p.resolve k, Top.resolveList k b) :: Top.resolveArms k as
end

mutual
def Top.ren (r : Rename) : Top → Top
  | .item i compact => .item (i.ren r) compact
  | .include h => .include h
  | .legacy t xs rs gs => .legacy (r.text t) (xs.map r.sym) (rs.map r.sym) (gs.map r.sym)
  | .decl t xs => .decl (r.text t) (xs.map r.sym)
  | .typedef t x => .typedef (Ty.ren r t) (r.text x)
  | .comment s => .comment s
  | .structDef tag ts xs => .structDef (r.text tag) (Ty.rens r ts) xs
  | .ext t x => .ext (Ty.ren r t) (r.sym x)
  | .asmProto l t x ps lbl => .asmProto l (Ty.ren r t) (r.sym x) (ps.map fun (t, y) => (Ty.ren r t, r.var y)) lbl
  | .ifs arms els => .ifs (Top.renArms r arms) (Top.renList r els)
  | .define m => .define m
  | .attrMacro m as => .attrMacro m as
  | .knob k d => .knob k d
  | .fnMacro m b => .fnMacro m (m.ren r b)
  | .valueMacro x e => .valueMacro (r.sym x) (e.ren r)
  | .includeMacro k => .includeMacro k
  | .vector t x n a m => .vector (t.ren r) (r.text x) (n.ren r) (a.map (·.ren r)) m
  | .error m => .error m
def Top.renList (r : Rename) : List Top → List Top
  | [] => []
  | t :: ts => Top.ren r t :: Top.renList r ts
def Top.renArms (r : Rename) : List (Pp × List Top) → List (Pp × List Top)
  | [] => []
  | (p, b) :: as => (p, Top.renList r b) :: Top.renArms r as
end

mutual
def Top.leaves : Top → List Top
  | .ifs arms els => Top.leavesArms arms ++ Top.leavesList els
  | t => [t]
def Top.leavesList : List Top → List Top
  | [] => []
  | t :: ts => Top.leaves t ++ Top.leavesList ts
def Top.leavesArms : List (Pp × List Top) → List Top
  | [] => []
  | (_, b) :: as => Top.leavesList b ++ Top.leavesArms as
end

def Top.items (t : Top) : List Item := t.leaves.filterMap fun | .item i _ => some i | _ => none

private def Top.leafIds : Top → Array String
  | .item i _ => i.ids
  | .fnMacro m b => #[m.spell] ++ m.signature.2.toArray ++ b.ids
  | .valueMacro x e => e.ids #[x]
  | .includeMacro k => #[k.macro]
  | .vector _ x n a _ => Expr.idsList (n :: a.toList) #[x]
  | .comment _ | .ifs .. | .define _ | .attrMacro .. | .knob .. | .error _ | .include _ => #[]
  | .legacy _ xs rs _ => (xs ++ rs).toArray
  | .decl _ xs => xs.toArray
  | .typedef _ x | .structDef x .. | .ext _ x => #[x]
  | .asmProto _ _ x _ l => #[x, l]

def Top.ids (t : Top) : Array String := t.leaves.foldl (fun a l => a ++ l.leafIds) #[]

private def Top.leafFrags (f : String → Array String → Array String) : Top → Array String → Array String
  | .item i _, a => i.frags f a
  | .typedef ty _, a | .ext ty _, a | .vector ty .., a => Ty.frags f ty a
  | .structDef _ tys _, a => Ty.fragsList f tys a
  | .asmProto _ r _ ps _, a => Ty.fragsList f (ps.map (·.1)) (Ty.frags f r a)
  | _, a => a

def Top.frags (f : String → Array String → Array String) (t : Top) : Array String := t.leaves.foldl (fun a l => l.leafFrags f a) #[]

def Top.names (t : Top) : Array String := t.leaves.foldl (fun a l => l.leafFrags (fun s a => patNames s a) (a ++ l.leafIds)) #[]

private def Top.leafRefs : Top → Array String
  | .item i _ => i.refs
  | .include _ | .typedef .. | .comment _ | .structDef .. | .ext .. | .asmProto .. | .ifs .. | .define _ | .attrMacro .. | .knob .. | .error _
  | .fnMacro .. | .valueMacro .. | .includeMacro _ | .vector .. | .decl .. => #[]
  | .legacy _ _ rs _ => rs.toArray

def Top.refs (t : Top) : Array String := t.leaves.foldl (fun a l => a ++ l.leafRefs) #[]

def Item.syms : Item → List String
  | .fn f => [f.sym]
  | .proto _ _ x _ | .global _ _ x _ => [x]
  | .staticAssert .. => []

private def Top.leafSyms : Top → List String
  | .item i _ => i.syms
  | .include _ | .typedef .. | .comment _ | .structDef .. | .ext .. | .asmProto .. | .ifs .. | .define _ | .attrMacro .. | .knob .. | .error _
  | .fnMacro .. | .valueMacro .. | .includeMacro _ | .vector .. | .decl .. => []
  | .legacy _ xs _ _ => xs

def Top.syms (t : Top) : List String := t.leaves.flatMap Top.leafSyms

structure DeclOut where
  name : Lean.Name
  items : List Item := []
  join : List Item := []
  protos : List Item := []
  sites : Nat := 0
  objEntry : Bool := false
  refused : Option String := none
  debug : Option (String × String) := none
  deriving Inhabited

structure Global where
  name : Lean.Name
  sym : String
  ty : Ty
  init : Option String := none
  deriving Inhabited, BEq

structure CUnit where
  head : List Top := []
  tyDefs : List (List Top) := []
  ffi : List Top := []
  types : List Top := []
  decls : Array DeclOut := #[]
  glue : List (Option Lean.Name × List Top) := []
  objs : Option (List Top) := none
  tail : List Top := []
  prims : Array DeclOut := #[]
  globals : List Global := []
  deriving Inhabited

def DeclOut.all (o : DeclOut) : List Item := o.items ++ o.join

def DeclOut.ren (r : Rename) (o : DeclOut) : DeclOut :=
  { o with items := o.items.map (·.ren r), join := o.join.map (·.ren r), protos := o.protos.map (·.ren r), debug := o.debug.map fun (s, p) => (r.sym s, p) }

def CUnit.ren (r : Rename) (u : CUnit) : CUnit :=
  let tops := Top.renList r
  { u with head := tops u.head, tyDefs := u.tyDefs.map tops, ffi := tops u.ffi, types := tops u.types, decls := u.decls.map (·.ren r), glue := u.glue.map fun (k, ts) => (k, tops ts),
           objs := u.objs.map tops, tail := tops u.tail, prims := u.prims.map (·.ren r) }

def CUnit.resolve (k : LinkCfg) (u : CUnit) : CUnit :=
  let tops := Top.resolveList k
  { u with head := tops u.head, tyDefs := u.tyDefs.map tops, ffi := tops u.ffi, types := tops u.types, glue := u.glue.map fun (n, ts) => (n, tops ts),
           objs := u.objs.map tops, tail := tops u.tail }

def DeclOut.fns (o : DeclOut) : List Fn := Item.fns o.all

def DeclOut.parts (o : DeclOut) : Array (List Top) :=
  let mark := Top.comment s!"hpl: {o.name}"
  let own := (match o.debug with
    | some (s, pos) => [.comment s!"hpl-sym {s} {o.name} {pos}", mark]
    | none => [mark]) ++ o.items.map (.item ·)
  #[own] ++ (if o.join.isEmpty then #[] else #[mark :: o.join.map (.item ·)])

def CUnit.glueSyms (u : CUnit) : List String := u.glue.flatMap fun (_, ts) => ts.flatMap (·.syms)

def CUnit.externSyms (u : CUnit) : List String := u.types.flatMap (·.syms)

def CUnit.unresolved (u : CUnit) : List String :=
  let fs := u.decls.toList.flatMap (·.fns)
  dedup ((fs.flatMap fun f => Stmt.callsList f.body).filter fun g =>
    !fs.any (·.sym == g) && !u.glueSyms.contains g && !u.externSyms.contains g)

def CUnit.primLeak (u : CUnit) : Option String :=
  let ps := u.prims.toList.flatMap fun o => o.fns.map (·.sym)
  let fs := u.decls.toList.flatMap (·.fns)
  match fs.find? (ps.contains ·.sym) with
  | some f => some f.sym
  | none => fs.findSome? fun f => (Stmt.callsList f.body).find? ps.contains

def modelled? (items : List Item) : Bool :=
  let fs := Item.fns items
  fs.all (·.modelled) && fs.all (fun f => (Stmt.callsList f.body).all fun g => fs.any (·.sym == g)) && (dedup (fs.map (·.sym))).length == fs.length
end Hpl.C
end

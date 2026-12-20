module

public import Hpl.Pass.LayoutEnv
import Hpl.Pass.Facts
import Hpl.Front.PrimSym
import Hpl.Spec.Simd
import Hpl.Spec.Layout

public section

section
namespace Hpl.Layout
open Std

def hasAll (Γ : Env) : List Var → List Ty → Bool
  | [], [] => true
  | x :: xs, t :: ts => has Γ x t && hasAll Γ xs ts
  | _, _ => false

def obj (Γ : Env) (x : Var) : Bool :=
  match Γ[x]? with
  | some t => t.isObj
  | none => false

def primArgs (Γ : Env) : List Var → List ExtParam → Bool
  | x :: xs, p :: ps =>
    (p.erased || ((p.ty matches .obj) && (Γ[x]?.any Ty.leanObj)) || has Γ x p.ty) && primArgs Γ xs ps
  | _, _ => true

def cffiArgs (Γ : Env) (cargs : List CArg) : Nat → List Var → List ExtParam → Bool
  | i, x :: xs, p :: ps =>
    if p.erased then cffiArgs Γ cargs i xs ps else has Γ x (CArg.want p.ty cargs[i]?) && cffiArgs Γ cargs (i + 1) xs ps
  | _, _, _ => true

def copyOk (Γ : Env) (t : Ty) (xs : List Var) (ps : List ExtParam) : Bool :=
  match ((xs.zip ps).filter (!·.2.erased)).getLast? with
  | some (a, _) => (t matches .arr _) && has Γ a t
  | none => false

def simdArgs (Γ : Env) (vt : Ty) (vec : List Nat) : Nat → List Var → List ExtParam → Bool
  | i, x :: xs, p :: ps => has Γ x (if vec.contains i then vt else p.ty) && simdArgs Γ vt vec (i + 1) xs ps
  | _, _, _ => true

def simdOk (Γ : Env) (t : Ty) (f : Lean.Name) (xs : List Var) (e : ExtFn) : Bool :=
  match Simd.info? f with
  | some si =>
    let vt? : Option Ty := if si.kind.vecRes then some t else (si.kind.vecArgs.findSome? (xs[·]?)).bind (Γ[·]?)
    match vt? with
    | some vt@(.struct n ..) => Simd.vecTy? f == some n && simdArgs Γ vt si.kind.vecArgs 0 xs e.params &&
        (si.kind.vecRes || ((e.ret matches .obj) && t.leanObj) || Ty.sameRep e.ret t)
    | _ => false
  | none => false

def arithW (Γ : Env) (a : Var) : Ty :=
  match Γ[a]? with
  | some .int => .int
  | _ => .usize

def cmp : ArithOp → Bool
  | .lt | .le | .eq => true
  | _ => false

def slotHolds : Slot → Ty → Bool
  | .obj _, t => t.isObj
  | .usize _, t => Ty.sameRep .usize t
  | .scalar _ _ st, t => Ty.sameRep st t

def slotOk (Γ : Env) : Slot × Operand → Bool
  | (.obj _, y) => obj Γ y.var
  | (.usize _, y) => has Γ y.var .usize
  | (.scalar _ _ st, y) => has Γ y.var st

def aopSig? (Γ : Env) (op : AOp) (el : Ty) (xs : List Var) : Option (List Ty × Ty) := do
  let a ← match op.arrayArg with
    | some i => xs[i]?.bind (Γ[·]?)
    | none => some (.arr el)
  match a.arrPlace? with
  | some (place, e) => guard (e.sameStorage el && place.supports op)
  | none => guard (a == .obj && (op matches .small _) && (el == .obj || el.strided))
  return (op.argTys el a, op.resAt el a)

def aopOk (Γ : Env) (op : AOp) (el : Ty) (xs : List Var) (t : Ty) : Bool :=
  (aopSig? Γ op el xs).any fun (args, res) => hasAll Γ xs args && Ty.sameRep res t

def ctorAt (A : HashMap Ty.Key AdtInfo) (t : Ty) (c s u ss : Nat) : Bool :=
  match t with
  | .obj => true
  | .adt n => match A[n]? with
    | some a => a.ctors.any fun k => k.cidx == c && k.place.1 == ⟨s, u, ss⟩
    | none => false
  | _ => catchall% false

def projAt (A : HashMap Ty.Key AdtInfo) (Γ : Env) (i : Nat) (y : Var) (t : Ty) : Bool :=
  match Γ[y]? with
  | some .obj => Ty.sameRep .obj t
  | some (.adt n) => match A[n]? with
    | some a => a.ctors.any fun k => k.cellSlots.any fun (s, ft) => s == .obj i && Ty.sameRep ft t
    | none => false
  | _ => catchall% false

def staticOk (A : HashMap Ty.Key AdtInfo) (t : Ty) : SVal → Bool
  | .ctor c fs => Ty.sameRep .obj t || match t with
    | .adt n => match A[n]? with
      | some a => a.ctors.any fun k => k.cidx == c && k.place.1 == ⟨fs.length, 0, 0⟩ &&
          fs.attach.zipIdx.all fun (⟨v, _⟩, i) => k.placed.any fun f => f.lean == .obj i && f.ours == .obj i && staticOk A f.ty v
      | none => false
    | _ => catchall% false
  | .scalar n => Ty.sameRep .obj t || ctorAt A t n 0 0 0
  | .clo .. | .str _ => Ty.sameRep .obj t

def litOk (A : HashMap Ty.Key AdtInfo) (t : Ty) : Lit → Bool
  | .bool _ => Ty.sameRep .bool t
  | .int lt _ => !(lt matches .f64 | .f32 | .struct ..) && Ty.sameRep lt t
  | .f64 _ => Ty.sameRep .f64 t
  | .f32 _ => Ty.sameRep .f32 t
  | .nat _ | .erased => t.isObj
  | .str _ | .boxed .. => Ty.sameRep .obj t
  | .static v => staticOk A t v

def wideOk (Γ : Env) (t : Ty) : WideOp → List Var → Bool
  | .add, [a, b] | .mul, [a, b] | .sub, [a, b] | .div, [a, b] | .mod, [a, b] | .shr, [a, b] | .shl, [a, b] =>
    has Γ a .u128 && has Γ b .u128 && Ty.sameRep .u128 t
  | .lt, [a, b] | .le, [a, b] | .eq, [a, b] => has Γ a .u128 && has Γ b .u128 && Ty.sameRep .bool t
  | .const _, [] => Ty.sameRep .u128 t
  | .ofWord, [a] => (Γ[a]?.map Ty.isWord) == some true && Ty.sameRep .u128 t
  | .toWord ty, [a] => has Γ a .u128 && Ty.sameRep ty t
  | _, _ => catchall% false

def byValue (A : HashMap Ty.Key AdtInfo) (n : Ty.Key) (c : Nat) : Option (List Ty) := (A[n]?).bind (·.vals[c]?)

def exprOk (D : HashMap Lean.Name Decl) (X : HashMap Lean.Name ExtFn) (A : HashMap Ty.Key AdtInfo) (Γ : Env) (t : Ty) : Expr → Bool
  | .var y => has Γ y t
  | .call f xs =>
    match D[f]? with
    | some d => hasAll Γ (xs.map (·.var)) (d.formals.map (·.tl)) && Ty.sameRep d.ret t
    | none => false
  | .prim f xs =>
    match X[f]? with
    | none => false
    | some e =>
      if e.int || hplOwn f then true
      else match e.kind with
        | .hpl _ ps r => hasAll Γ (xs.map (·.var)) ps && Ty.sameRep r t
        | .cffi _ _ cargs cret _ => cffiArgs Γ cargs 0 (xs.map (·.var)) e.params && Ty.sameRep (cret.layout cargs t) t
        | .standard _ | .inline _ | .lean _ | .const .. | .static .. =>
          (primArgs Γ (xs.map (·.var)) e.params && (((e.ret matches .obj) && t.leanObj) || Ty.sameRep e.ret t)) ||
          (copyPrim f && copyOk Γ t (xs.map (·.var)) e.params) || simdOk Γ t f (xs.map (·.var)) e
  | .arith op a b => has Γ a (arithW Γ a) && has Γ b (arithW Γ a) && Ty.sameRep (if cmp op then .bool else arithW Γ a) t
  | .conv c y =>
    match c.mode with
    | .copy => has Γ y c.src && Ty.sameRep c.dst t
    | .reuse o => c.src != .obj && c.dst == .obj && has Γ y.var c.src && obj Γ o.var && Ty.sameRep .obj t
  | .natCmp .. => Ty.sameRep .bool t
  | .mk ys =>
    match t with
    | .struct _ { fields := fs, .. } => hasAll Γ (ys.map (·.var)) (fs.map (·.2))
    | _ => catchall% false
  | .field i y =>
    match Γ[y.var]? with
    | some (.struct _ { fields := fs, .. }) => (match fs[i]? with | some (_, ft) => Ty.sameRep ft t | none => false)
    | _ => catchall% false
  | .proj (.obj i) y => projAt A Γ i y.var t
  | .proj (.usize _) _ => Ty.sameRep .usize t
  | .proj (.scalar _ _ st) _ => Ty.sameRep st t
  | .lit l => litOk A t l
  | .pap _ _ _ ys => ys.all (fun y => obj Γ y.var) && Ty.sameRep .obj t
  | .ap f ys => obj Γ f.var && ys.all (fun y => obj Γ y.var) && Ty.sameRep .obj t
  | .ctor c s u ss fs => ctorAt A t c s u ss && fs.all (slotOk Γ)
  | .vmk c xs =>
    match t with
    | .sum n => match byValue A n c with
      | some ts => hasAll Γ (xs.map (·.var)) ts
      | none => false
    | _ => catchall% false
  | .vfield c i x =>
    match Γ[x.var]? with
    | some (.sum n) => match (byValue A n c).bind (·[i]?) with
      | some ft => Ty.sameRep ft t
      | none => false
    | _ => catchall% false
  | .op (.arr op el) xs => aopOk Γ op el (xs.map (·.var)) t
  | .op (.fuse o) xs => primArgs Γ (xs.map (·.var)) o.sig.params
  | .op (.late _) _ | .op (.lb _) _ | .op (.drop _) _ | .op (.cat _) _ | .op (.excl _) _ | .op (.clo .keep) _ | .op (.clo (.test ..)) _ | .op (.clo (.call _)) _ => true
  | .op (.clo (.get _)) _ => t.isObj
  | .reset _ x _ => obj Γ x.var && Ty.sameRep .obj t
  | .reuse tok c s u ss _ fs => obj Γ tok.var && ctorAt A t c s u ss && fs.all (slotOk Γ)
  | .wide op xs => wideOk Γ t op (xs.map (·.var))

def codeOk (D : HashMap Lean.Name Decl) (X : HashMap Lean.Name ExtFn) (A : HashMap Ty.Key AdtInfo) (Γ : Env) (ret : Ty) (jps : HashMap JoinId (List (Var × Place.TL)))
    (c : Code) : Bool := Code.walk (ρ := HashMap JoinId (List (Var × Place.TL))) (fun jps _ fc => match fc with
  | .let _ t _ e k => exprOk D X A Γ t e && k jps
  | .jp j ps _ b k => b (jps.insert j ps) && k (jps.insert j ps)
  | .jmp j xs =>
    match jps[j]? with
    | some ps => hasAll Γ (xs.map (·.var)) (ps.map (·.2))
    | none => false
  | .cases _ alts d => alts.all (·.2 jps) && (match d with | some c => c jps | none => true)
  | .ret x => has Γ x ret
  | .unreachable => true
  | .inc _ _ k | .dec _ k => k jps) jps c

def oneLayout (d : Decl) : Bool :=
  let Γ := envOf d
  (Decl.binders d).all fun q => Γ[q.1]?.any (·.sameStorage q.2.lay)

def declOk (D : HashMap Lean.Name Decl) (X : HashMap Lean.Name ExtFn) (A : HashMap Ty.Key AdtInfo) (d : Decl) : Bool :=
  oneLayout d && codeOk D X A (envOf d) d.ret {} d.body

def wtProgram (p : Program) : Bool :=
  let D : HashMap Lean.Name Decl := p.declMap
  let X : HashMap Lean.Name ExtFn := p.extMap
  let A : HashMap Ty.Key AdtInfo := p.adtMap
  p.decls.all (declOk D X A)

end Hpl.Layout
end

section
namespace Hpl.Layout
open Std

private def leanAbi (e : ExtFn) : ExtFn :=
  match e.kind with
  | .hpl sym _ _ => { e with kind := .lean sym }
  | .cffi _ glue _ _ _ => { e with kind := .lean glue }
  | .standard .. | .inline .. | .lean .. | .const .. | .static .. => e

def beforeUnbox (p : Program) : Program := p.withExts (p.exts.map leanAbi)

def program (p : Program) : Array (Lean.Name × String) :=
  let D : HashMap Lean.Name Decl := p.declMap
  let X : HashMap Lean.Name ExtFn := p.extMap
  let A : HashMap Ty.Key AdtInfo := p.adtMap
  p.decls.foldl (fun out d =>
    if declOk D X A d then out else
    let Γ := envOf d
    let why := if !oneLayout d then "a variable is bound in two layouts" else
      match (Check.lets d.body).find? fun (_, t, e) => !exprOk D X A Γ t e with
      | some (x, t, _) => s!"x_{x} : {t.lay.show} is bound to a value of another layout, or reads a variable in another layout than its own"
      | none => "a jump or a return passes a variable in another layout than the receiver's"
    out.push (d.name, s!"layout typing: {why}")) #[]

end Hpl.Layout
end

module

public import Hpl.Front.IRUtil
public import Hpl.Pass.Bounds
open Gear

public section

namespace Hpl.Version

open Std (HashMap HashSet)

@[inline] def renameUses (self : Lean.Name) (ren : HashMap Var Var) : Code.VarF Id where
  use u a := match u with
    | .arg _ (.call g _) _ _ true => if g == self && !self.isAnonymous then a else a.map fun y => ren.getD y y
    | .contract _ => a
    | .arg .. | .jmp .. | .scrut | .ret | .rc => a.map fun y => ren.getD y y

structure St where
  next : Nat

abbrev M := StateM St

instance : Supply .var St := { get := St.next, set := fun s n => { s with next := n } }

def fastName (f : Lean.Name) : Lean.Name := Made.fast.name f
def slowName (f : Lean.Name) : Lean.Name := Made.slow.name f

def checkedOps : List Bounds.Access := Bounds.accesses.filter fun a => (Prim.sizeFn? a.sizeFn).isSome

def writesTo (orig : HashMap Var Var) (ps : List Var) (c : Code) : Bool := c.any fun
  | .let _ _ _ (.prim g xs) _ => match Prim.op? g with
    | some (.arr _ .set!) | some (.arr _ .set) | some (.arr _ .uset) => ((Prim.arg? g .arr).bind (xs[·]?) |>.bind (orig[·.var]?)).any ps.contains
    | _ => false
  | _ => false

def sizeFns : List Lean.Name := Prim.names (· matches .arr _ .size)

def introduced : List Lean.Name := sizeFns ++ checkedOps.map (·.proven) ++ Prim.namesOf [.num .nat .mul]

@[inline] private def collectDefaultFirst {α} (f : Code → List α) (c : Code) : List α :=
  Code.walk (ρ := List α) (fun t c fc => f c ++ match fc with
    | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k t
    | .jp _ _ _ b k => b (k t)
    | .cases _ alts d =>
      let t := alts.foldr (fun a t => a.2 t) t
      match d with | some k => k t | none => t
    | .jmp .. | .ret .. | .unreachable => t) [] c

def selfTail (f : Lean.Name) (c : Code) : List (List Operand) := collectDefaultFirst (fun
  | .let r _ _ (.call g xs) (.ret r') => if g == f && r == r'.var then [xs] else []
  | _ => []) c

private def sizeOrigins (m : HashMap Var Var) (c : Code) : HashMap Var Var := Code.walk (fun (m : HashMap Var Var) _ fc => match fc with
  | .let x _ _ (.prim f xs) k =>
    k (match Bounds.preserving.lookup f with
      | some i => match xs[i]?.bind (m[·.var]?) with | some p => m.insert x p | none => m
      | none => m)
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k m
  | .jp _ _ _ b k => k (b m)
  | .cases _ alts d => alts.foldl (fun m pa => pa.2 m) ((d.map (· m)).getD m)
  | .jmp .. | .ret .. | .unreachable => m) m c

def sizeOriginsJ (m : HashMap Var Var) (body : Code) : HashMap Var Var := Id.run do
  let m := sizeOrigins m body
  let jps := body.joins
  if jps.isEmpty then return m
  let js : HashMap JoinId (List (Array Operand)) := body.fold (b := {}) fun js c => match c with
    | .jmp j xs => js.insert j (xs.toArray :: js.getD j [])
    | _ => js
  let binders : List Var := body.fold (fun l c => match c with
    | .let x .. => x :: l
    | .jp _ ps .. => ps.map (·.1) ++ l
    | _ => catchall% l) []
  let round (m : HashMap Var Var) : HashMap Var Var := Id.run do
    let mut m' := m
    for (j, ps) in jps do
      let some (xs :: rest) := js[j]? | continue
      for ((x, _), i) in ps.zipIdx do
        let origin (args : Array Operand) := args[i]?.bind fun a => m[a.var]?
        let some q := origin xs | continue
        if rest.all (origin · == some q) then m' := m'.insert x q
    return if m'.size == m.size then m else sizeOrigins m' body
  return Fix.shrink (fun m => (binders.filter (!m.contains ·)).length) round m

def renameSelf (f g : Lean.Name) (c : Code) : Code := Code.rewrite (Code.Hooks.toRewrite { «let» := fun _ r t ct e c k => match e, c with
  | .call h xs, .let _ _ _ _ (.ret r') => .let r t ct (.call (if h == f && r == r'.var then g else h) xs) k
  | _, _ => .let r t ct e k }) () c

@[expose] def leaf? (c : Code) : Option (List (Var × Place.TL × Bool × Expr) × Operand) := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .let x t ct e k => match e with
    | .call .. => none
    | _ => (k ()).map fun (ls, r) => ((x, t, ct, e) :: ls, r)
  | .ret r => some ([], r)
  | .jp .. | .jmp .. | .cases .. | .unreachable | .inc .. | .dec .. => none) () c

section
set_option linter.unusedSimpArgs false

theorem leaf?_let : leaf? (.let x t ct e k) = (match e with
    | .call .. => none
    | _ => (leaf? k).map fun (ls, r) => ((x, t, ct, e) :: ls, r)) := by
  delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_ret : leaf? (.ret r) = some ([], r) := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_jp : leaf? (.jp j ps jc b k) = none := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_jmp : leaf? (.jmp j xs) = none := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_cases : leaf? (.cases x alts d) = none := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_unreachable : leaf? .unreachable = none := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_inc : leaf? (.inc x n k) = none := by delta leaf?; rw [Code.walk_eq]; rfl
theorem leaf?_dec : leaf? (.dec x k) = none := by delta leaf?; rw [Code.walk_eq]; rfl

attribute [irreducible, hpl_eqns leaf?_let leaf?_ret leaf?_jp leaf?_jmp leaf?_cases leaf?_unreachable leaf?_inc leaf?_dec] leaf?

end

def natArgs (c : Code) : List Var := collectDefaultFirst (fun
  | .let _ _ _ (.prim g xs) _ => if (Prim.numOp? .nat g).any [.add, .sub, .mul, .div, .mod, .shr, .decLt, .decLe, .decEq].contains then xs.map (·.var) else []
  | _ => []) c

def subArgs (c : Code) : List (Var × Var) := collectDefaultFirst (fun
  | .let _ _ _ (.prim g [a, b]) _ => if Prim.numOp? .nat g == some .sub then [(a.var, b.var)] else []
  | _ => []) c

def jumps (j : JoinId) (c : Code) : List (List Var) := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
  | .jmp j' as => if j' == j then [as.map (·.var)] else []
  | .let _ _ _ _ k | .inc _ _ k | .dec _ k => k ()
  | .jp j' _ _ b k => b () ++ (if j' == j then [] else k ())
  | .cases _ alts d => alts.flatMap (·.2 ()) ++ (d.map (· ())).getD []
  | .ret _ | .unreachable => []) () c

section
set_option linter.unusedSimpArgs false

attribute [irreducible] jumps

end

def jpArgs (c : Code) (m : HashMap Var (List Var) := {}) : HashMap Var (List Var) := Code.walkP (fun (m : HashMap Var (List Var)) _ fc => match fc with
  | .jp j ps _ (_, b) (k0, k) =>
    let js := jumps j k0
    k (b (ps.zipIdx.foldl (fun m ((q, _), n) => m.insert q (js.filterMap (·[n]?))) m))
  | .let _ _ _ _ (_, k) | .inc _ _ (_, k) | .dec _ (_, k) => k m
  | .cases _ alts d =>
    let m := alts.foldl (fun m pa => pa.2.2 m) m
    match d with | some (_, b) => b m | none => m
  | .jmp .. | .ret _ | .unreachable => m) m c

end Hpl.Version

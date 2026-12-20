module

public import Std.Data.TreeMap.Basic
public import Hpl.Pass.RCTab

public section

namespace Hpl.RcCheck

structure JInfo where
  params : List (Var × Place.TL)
  free : Std.HashSet Var
  ct : JpContract := {}

structure Cx where
  masks : Std.HashMap Lean.Name (List Bool)
  consts : Std.HashSet Lean.Name
  adts : Std.HashMap Ty.Key AdtInfo
  iops : Std.HashMap Lean.Name String
  rets : Std.HashMap Lean.Name Ty := {}
  keys : Std.HashMap Var Ty.Lean := {}
  drops : Drop.Drops := {}
  dropTypes : Std.HashMap Var Ty.Lean := {}
  frozen : Option (Nat × Std.HashSet Lean.Name) := none

def leaves (adts : Std.HashMap Ty.Key AdtInfo) : Nat → Ty → List (List Nat)
  | 0, _ => [[]]
  | n + 1, t => match t with
    | .obj | .int | .arr _ | .adt _ => [[]]
    | .struct _ { fields := fs, .. } => fs.zipIdx.flatMap fun ((_, ft), i) => (leaves adts n ft).map (i :: ·)
    | .sum s => match adts[s]? with
      | some a => a.vals.zipIdx.flatMap fun (fts, c) => fts.zipIdx.flatMap fun (ft, i) => (leaves adts n ft).map (c :: i :: ·)
      | none => [[]]
    | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => []

def lv (cx : Cx) (t : Ty) : List (List Nat) := leaves cx.adts 16 t

def sizePrims : List Lean.Name := Prim.names (· matches .arr _ .size)

def readsBinds (c : Code) : List Var × List Var × List JoinId := Code.para (fun _ fc => match fc with
  | .let x _ _ e k => let (r, b, j) := k; (Expr.vars e ++ r, x :: b, j)
  | .jp _ ps _ body k =>
    let (r1, b1, j1) := body
    let (r2, b2, j2) := k
    (r1 ++ r2, ps.map (·.1) ++ b1 ++ b2, j1 ++ j2)
  | .jmp j xs => (xs.map (·.var), [], [j])
  | .cases x alts d =>
    let rs := alts.map (·.2)
    let rd := d.getD ([], [], [])
    (x.var :: rs.flatMap (·.1) ++ rd.1, rs.flatMap (·.2.1) ++ rd.2.1, rs.flatMap (·.2.2) ++ rd.2.2)
  | .ret x => ([x.var], [], [])
  | .unreachable => ([], [], [])
  | .inc x _ k | .dec x k => let (r, b, j) := k; (x :: r, b, j)) c

section
set_option linter.unusedSimpArgs false

end

attribute [irreducible] readsBinds

end Hpl.RcCheck

namespace Hpl.RcCheck

abbrev Src := JpSrc

structure VI where
  ty : Ty
  root : Var
  path : List Nat
  src : Src
  nat? : Option Nat := none
  deriving Inhabited

abbrev Slots := List (List Nat × Nat)

structure Jump where
  srcs : List (Option Src)
  smalls : List Var
  free : List (Var × Slots)

abbrev Bounds := Std.HashMap (Var × Nat) (Var × Nat)

structure St where
  persistent : Std.HashSet Var := {}
  vars : Std.TreeMap Var VI := {}
  toks : Std.TreeMap Var Slots := {}
  jps : Std.TreeMap JoinId JInfo := {}
  below : Bounds := {}

abbrev M := StateT St (Except String)

end Hpl.RcCheck

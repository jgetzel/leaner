module

public import Hpl.Front.IR.Decl

public section

namespace Hpl.ImagePlan

inductive Dir where
  | box | unbox
  deriving BEq, Inhabited

def Dir.orient (d : Dir) (native lean : α) : α × α :=
  match d with
  | .box => (native, lean)
  | .unbox => (lean, native)

inductive Policy where
  | native (shaped : Std.HashSet Ty.Key)
  | full

structure Step where
  private mk ::
  ty : Ty
  leg : Ty.Leg

def Policy.step (p : Policy) (slot : Bool) (t : Ty) : Step :=
  ⟨t, match p with
    | .native shaped => Ty.leg shaped slot t
    | .full => match t with
      | .obj => .keep
      | .adt _ | .arr _ | .struct .. | .sum _ => .image
      | .int | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => .scalar⟩

def Step.release (s : Step) (d : Dir) (owns : Bool) : Bool :=
  owns && d == .unbox && s.ty.boxedCell

structure Field (α : Type) where
  private mk ::
  native : α
  lean : Slot
  step : Step

abbrev Member := Field Nat
abbrev Cell := Field Rec.Field

def Policy.fieldStep (p : Policy) (slot : Bool) (r : Rec) (s : Slot) (t : Ty) : Step :=
  p.step (slot || r.paramAt s) t

private def Policy.member (p : Policy) (slot : Bool) (r : Rec) (i : Nat) (s : Slot) (t : Ty) : Member :=
  ⟨i, s, p.fieldStep slot r s t⟩

def Policy.members (p : Policy) (slot : Bool) (r : Rec) : List Member :=
  r.fields.zipIdx.map fun ((s, t), i) => p.member slot r i s t

def foreignMembers (r : Rec) : List Member :=
  r.fields.zipIdx.map fun ((s, t), i) => ⟨i, s, (Policy.native {}).step false t⟩

def Policy.cells (p : Policy) (r : Rec) : Hdr × List Cell :=
  let (h, fs) := r.placement
  (h, fs.map fun f => ⟨f, f.lean, p.step f.param f.ty⟩)

def Field.indices? (f : Member) (d : Dir) : Option (Nat × Nat) := do
  let .obj i := f.lean | none
  return d.orient f.native i

def Field.slots (f : Cell) (d : Dir) : Slot × Slot := d.orient f.native.ours f.lean

def Field.forward? (f : Cell) (d : Dir) : Option (Nat × Nat) := do
  guard (f.step.leg == .keep)
  let (.obj i, .obj j) := f.slots d | none
  return (i, j)

def Step.retained (p : Policy) (d : Dir) (s : Step) : List (List Nat) :=
  match _h : s.ty with
  | .arr _ => if s.leg == .keep then [[]] else []
  | .obj | .int | .adt _ | .sum _ => [[]]
  | .struct _ r => r.fields.attach.zipIdx.flatMap fun (⟨(loc, t), _⟩, i) =>
    let f := p.member (s.leg == .slotBox) r i loc t
    match f.indices? d with
    | some (src, _) => (f.step.retained p d).map (src :: ·)
    | none => []
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .u128 => []
termination_by sizeOf s.ty
decreasing_by
  have := Rec.Of.sizeOf_snd_lt ‹_ ∈ r.fields›
  simp [_h, Policy.member, Policy.fieldStep, Policy.step] at *
  omega

def Field.retained (p : Policy) (d : Dir) (f : Member) : List (List Nat) :=
  match f.indices? d with
  | some (src, _) => (f.step.retained p d).map (src :: ·)
  | none => []

def Field.cellRetained (p : Policy) (d : Dir) (f : Cell) : List (List Nat) :=
  let paths := f.step.retained p d
  if d == .box && !f.native.leaves.isEmpty then
    f.native.leaves.filterMap fun l => do
      let .obj j := l.slot | none
      guard (paths.contains l.path)
      return [j]
  else match (f.slots d).1 with
    | .obj j => paths.map (j :: ·)
    | _ => []

structure Use where
  private mk ::
  dir : Dir
  ty : Ty
  slot : Bool
  owns : Bool

def Use.root (u : Use) (p : Policy) : Step := p.step u.slot u.ty

def ctors (tag : Option Nat) (a : AdtInfo) : List Rec :=
  a.ctors.filter fun r => tag.all (· == r.cidx)

end Hpl.ImagePlan

namespace Hpl

def Conv.image? (c : Conv) (key : Ty.Lean) (src : Var) (released : Option Var) : Option ImagePlan.Use :=
  let mk (d : ImagePlan.Dir) : ImagePlan.Use := ⟨d, c.held, c.slot, c.held.movable && released == some src⟩
  match c.kind key with
  | .box => some (mk .box)
  | .unbox => some (mk .unbox)
  | .rebox | .natBox | .natSmall | .retag | .reshape => none

end Hpl

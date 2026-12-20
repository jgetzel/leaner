module

public import Hpl.Front.IR.Ty
import Hpl.Front.CatchAll

@[expose] public section

namespace Hpl

def Ty.Key.sameFamily (a b : Ty.Key) : Bool :=
  a == b || (a.head == b.head && match a.untuple.leanType?, b.untuple.leanType? with
    | some s, some t => (s.mergeEvidence? t).isSome
    | _, _ => false)

mutual
def Ty.sameObjectTree : Ty → Ty → Bool
  | .struct n r, .struct m s =>
    r.lean == s.lean && r.plc == s.plc && r.params == s.params &&
      n.sameFamily m && Ty.sameObjectFields r.fields s.fields
  | a, b => catchall% a.isObj && a.sameStorage b
def Ty.sameObjectFields : List (Slot × Ty) → List (Slot × Ty) → Bool
  | [], [] => true
  | (.obj i, t) :: xs, (.obj j, u) :: ys =>
    i == j && Ty.sameObjectTree t u && Ty.sameObjectFields xs ys
  | _, _ => false
end

def Ty.sameArrayStorage : Ty → Ty → Bool
  | .arr a@(.struct ..), .arr b@(.struct ..) =>
    a.sameObjectTree b && (a.elemPlace matches .strided (_ + 1))
  | _, _ => catchall% false

inductive Conv.Shape where
  | same
  | toFixedArr (k : Nat) (he e : Ty)
  | toFixedFixed (k : Nat) (he e : Ty)
  | ofFixed (k : Nat) (he e : Ty)
  | unbox
  | box
  | fields (fs : List (Nat × Ty × Ty))
  | ofCtor (hn : Ty.Key) (wr : Rec)
  | sums (hn wn : Ty.Key)
  | viaLean

def Conv.Shape.op : Conv.Shape → Conversion.Op
  | .same => .retag
  | .toFixedArr .. | .toFixedFixed .. => .toFixed
  | .ofFixed .. => .ofFixed
  | .unbox => .unbox
  | .box => .box
  | .fields _ => .fields
  | .ofCtor .. => .ofCtor
  | .sums .. => .sum
  | .viaLean => .rebuild

def Conv.mismatch (hv want : Ty) : String := s!"a {hv.show} is used where a {want.show} is expected"

def Conv.matrix (hv want : Ty) : Except String Conv.Shape :=
  match want, hv with
  | .struct .., .obj | .arr _, .obj | .adt _, .obj | .sum _, .obj => pure .unbox
  | .sum wn, .sum hn => if wn.head == hn.head then pure (.sums hn wn) else throw (Conv.mismatch hv want)
  | .sum _, .adt _ | .sum _, .arr _ | .arr _, .sum _ | .arr _, .adt _ | .arr _, .arr _ => pure .viaLean
  | .adt _, _ => if hv.isScalar then throw (Conv.mismatch hv want) else pure .viaLean
  | .obj, _ => pure .box
  | _, .obj => catchall% pure .unbox
  | .struct wn wr, .struct hn hr =>
    if wn.head == hn.head then
      if wr.cidx == hr.cidx && wr.leanHdr == hr.leanHdr && wr.fields.map (·.1) == hr.fields.map (·.1) then
        pure (.fields ((wr.fields.zip hr.fields).zipIdx.map fun (((_, wt), (_, ht)), i) => (i, ht, wt)))
      else pure .viaLean
    else throw (Conv.mismatch hv want)
  | .struct wn wr, .adt hn => if wn.head == hn.head then pure (.ofCtor hn wr) else throw (Conv.mismatch hv want)
  | _, _ => catchall% throw s!"{Conv.mismatch hv want} (no conversion between these layouts)"

def Conv.shape (hv want : Ty) : Except String Conv.Shape :=
  if Ty.sameRep hv want then pure .same else
  if hv == want then throw s!"inconsistent storage for {hv.show}" else
  let rest : Except String Conv.Shape := match hv.fixed?, want with
    | some (k, he), .arr e => pure (.ofFixed k he e)
    | _, _ => Conv.matrix hv want
  match want.fixed? with
  | some (k, e) =>
    match hv with
    | .arr he => pure (.toFixedArr k he e)
    | _ =>
      match hv.fixed? with
      | some (k', he) => if k == k' then pure (.toFixedFixed k he e) else rest
      | none => rest
  | none => rest

def Conversion.exact : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, s, d =>
    match Conv.shape s d with
    | .ok .same | .ok .unbox | .ok .box => true
    | .ok (.fields fs) => fs.all fun (_, h, w) => Conversion.exact n h w
    | .ok (.toFixedArr _ h w) | .ok (.toFixedFixed _ h w) | .ok (.ofFixed _ h w) => Conversion.exact n h w
    | .ok .viaLean =>
      match s, d with
      | .arr h, .arr w => Conversion.exact n h w
      | _, _ => catchall% false
    | .ok (.ofCtor ..) | .ok (.sums ..) | .error _ => false

def Conversion.lossless (src dst : Ty) : Bool := Conversion.exact 256 src dst

end Hpl

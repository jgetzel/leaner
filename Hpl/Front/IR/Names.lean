module

public import Gear.Bits
public import Hpl.Front.IR.Ext
open Gear

public section

namespace Hpl

def AdtInfo.spine (a : AdtInfo) (lean : Bool := false) : List (Nat × List Nat) :=
  let r := a.ctors.filterMap fun c =>
    let (hdr, fields) := c.placement
    if (if lean then c.leanHdr else hdr).objs == 0 then none else
    some (c.cidx, fields.filterMap fun f => match (if lean then f.lean else f.ours), f.ty with
      | .obj i, .adt m => if m == a.name then some i else none
      | _, _ => none)
  if r.any (!·.2.isEmpty) && r.all (·.2.all (· < 64)) then r else []

def Ty.spine (adts : List AdtInfo) (t : Ty) (imp : List (Nat × List Nat)) : List (Nat × List Nat) :=
  match t with
  | .adt n => ((adts.find? (·.name == n)).map (·.spine)).getD []
  | .obj => imp
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .int .. | .struct .. | .arr .. | .sum .. | .u128 .. => []

def spineCopyName (owned : Bool) (rec : List (Nat × List Nat)) : Lean.Name :=
  rec.foldl (fun n (c, rs) => .num (.num n c) (Bits.maskOf rs)) (if owned then `_hpl_copy_spine_owned else `_hpl_copy_spine)

def spineCopy? (n : Lean.Name) : Option (Bool × List (Nat × List Nat)) :=
  let rec go : Lean.Name → List (Nat × Nat) → Option (Bool × List (Nat × Nat))
    | .num (.num p c) m, acc => go p ((c, m) :: acc)
    | .str .anonymous "_hpl_copy_spine", acc => some (false, acc)
    | .str .anonymous "_hpl_copy_spine_owned", acc => some (true, acc)
    | _, _ => none
  (go n []).map fun (o, cm) => (o, cm.map fun (c, m) => (c, (List.range 64).filter fun i => (m >>> i) &&& 1 == 1))

def isCopy (f : Lean.Name) : Bool := copyPrim f || (spineCopy? f).any (!·.1)

end Hpl

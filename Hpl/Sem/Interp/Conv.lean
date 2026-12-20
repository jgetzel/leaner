module

public import Hpl.Sem.Interp
public import Hpl.Sem.WP

public section

namespace Hpl.Interp.Conv

def rd (b : ByteArray) (off n : Nat) : UInt64 :=
  (List.range n).foldl (fun acc i => acc ||| ((b.get! (off + i)).toUInt64 <<< (8 * i).toUInt64)) 0

def isArrTy : Ty → Bool
  | .arr _ => true
  | _ => false

def isSmallTy : Ty → Bool
  | .bool | .u8 | .u16 | .u32 => true
  | _ => catchall% false

def bitsOV (t : Ty) (b : UInt64) : OV :=
  match t with
  | .f64 => .f64 (Float.ofBits b).toBits
  | .f32 => .f32 (Float32.ofBits b.toUInt32).toBits
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.obj) | t@(.int) | t@(.struct ..) | t@(.arr _) | t@(.adt _) | t@(.sum _) | t@(.u128) => .int (mask t b)

def su (t : Ty) (v : Val) : Option OV :=
  match t, v with
  | .f64, .f64 x => some (.f64 x.toBits)
  | .f32, .f32 x => some (.f32 x.toBits)
  | t, .int n => if t.isWord = true ∧ mask t n = n then some (.int n) else none
  | _, _ => catchall% none

def objAt (h : Array Cell) : Val → Option Obj
  | .ref a => match h[a]? with
    | some c => if c.freed = false then some c.obj else none
    | none => none
  | _ => none

def uv (n : Nat) (h : Array Cell) (t : Ty) (u : Val) : Option OV :=
  match t with
  | .struct _ { fields := fs, .. } => match n, u with
    | n + 1, .struct vs =>
      if vs.size = fs.length then
        (fs.zip vs.toList).mapM (fun p => uv n h p.1.2 p.2) |>.map .struct
      else none
    | _, _ => none
  | .arr e => match n with
    | n + 1 => match objAt h u with
      | some (.arr xs) => if isArrTy e then xs.toList.mapM (uv n h e) |>.map .arr else none
      | some (.sarr _ xs) => if isArrTy e then none else xs.toList.mapM (uv n h e) |>.map .arr
      | _ => none
    | 0 => none
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.adt _) | t@(.sum _) | t@(.u128) => su t u

def lvField (lv : Ty → Val → Option OV) (size : Nat) (objs : Array Val) (data : ByteArray) (p : Slot × Ty) : Option OV :=
  match p.1 with
  | .obj j => if j < objs.size then lv p.2 (objs.getD j (.box 0)) else none
  | .usize j => if (j - size) * 8 + 8 ≤ data.size then some (bitsOV .usize (rd data ((j - size) * 8) 8)) else none
  | .scalar w off _ =>
    if (w - size) * 8 + off + p.2.bytes ≤ data.size ∧ p.2.isScalar = true then some (bitsOV p.2 (rd data ((w - size) * 8 + off) p.2.bytes))
    else none

def ls (h : Array Cell) (t : Ty) (v : Val) : Option OV :=
  if isSmallTy t then match v with
    | .box m => if (mask t m.toUInt64).toNat = m then some (.int m.toUInt64) else none
    | _ => none
  else if t.isScalar then match objAt h v with
    | some (.ctor 0 os data) => if os.size = 0 ∧ data.size = t.bytes then some (bitsOV t (rd data 0 t.bytes)) else none
    | _ => none
  else none

def lv (n : Nat) (h : Array Cell) (t : Ty) (v : Val) : Option OV :=
  match t with
  | .struct _ r => match n with
    | n + 1 => match v with
      | .box m => if m = r.cidx ∧ r.leanHdr.objs = 0 ∧ r.leanHdr.usize = 0 ∧ r.leanHdr.ssize = 0 ∧ r.fields.isEmpty = true then some (.struct []) else none
      | v => match objAt h v with
        | some (.ctor tag objs data) =>
          if tag = r.cidx ∧ objs.size = r.leanHdr.objs ∧ data.size = r.leanHdr.usize * 8 + r.leanHdr.ssize then
            r.fields.mapM (lvField (lv n h) r.leanHdr.objs objs data) |>.map .struct
          else none
        | _ => none
    | 0 => none
  | .arr e => match n with
    | n + 1 => match objAt h v with
      | some (.arr xs) => xs.toList.mapM (lv n h e) |>.map .arr
      | _ => none
    | 0 => none
  | t@(.bool) | t@(.u8) | t@(.u16) | t@(.u32) | t@(.u64) | t@(.usize) | t@(.f64) | t@(.f32) | t@(.obj) | t@(.int) | t@(.adt _) | t@(.sum _) | t@(.u128) => ls h t v

def Conf (h : Array Cell) (v : Val) (t : Ty) : Prop := ∃ n o, lv n h t v = some o

def Slot.bytes (size : Nat) : Slot × Ty → Option (Nat × Nat)
  | (.obj _, _) => none
  | (.usize j, _) => some ((j - size) * 8, 8)
  | (.scalar w off _, t) => some ((w - size) * 8 + off, t.bytes)

def Disj (size : Nat) (p q : Slot × Ty) : Prop :=
  match p.1, q.1 with
  | .obj i, .obj j => i ≠ j
  | .obj _, _ | _, .obj _ => True
  | _, _ => ∀ a b c d, Slot.bytes size p = some (a, b) → Slot.bytes size q = some (c, d) → a + b ≤ c ∨ c + d ≤ a

inductive Frag : Ty → Prop
  | scalar {t : Ty} : t.isScalar = true → Frag t
  | struct {nm : Ty.Key} {r : Rec} :
    (∀ j ft, (.obj j, ft) ∈ r.fields → j < r.leanHdr.objs) → (∀ j ft, (.obj j, ft) ∈ r.fields → Frag ft) →
    (∀ j ft, (.usize j, ft) ∈ r.fields → (j - r.leanHdr.objs) * 8 + 8 ≤ r.leanHdr.usize * 8 + r.leanHdr.ssize ∧ ft = .usize) →
    (∀ w off st ft, (.scalar w off st, ft) ∈ r.fields → (w - r.leanHdr.objs) * 8 + off + ft.bytes ≤ r.leanHdr.usize * 8 + r.leanHdr.ssize ∧ ft.isScalar = true) →
    r.fields.Pairwise (Disj r.leanHdr.objs) → Frag (.struct nm r)
  | arr {e : Ty} : Frag e → e.strided = false → Frag (.arr e)

def Ext (h h' : Array Cell) : Prop := ∀ (a : Nat) (c : Cell), h[a]? = some c → h'[a]? = some c

abbrev Good {α} (r : Except Err (α × St)) (P : α → St → Prop) : Prop := WP.Res (fun e => e = .fuel) P r

inductive IntFlat : Ty → Prop
  | int {t : Ty} : t.isWord = true → IntFlat t
  | struct {nm : Ty.Key} {r : Rec} : (∀ p ∈ r.fields, IntFlat p.2) → IntFlat (.struct nm r)

end Hpl.Interp.Conv

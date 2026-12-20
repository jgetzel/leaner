module

public import Std.Data.HashMap.Basic

public section

namespace Gear.Layout

structure Data where
  ptr : Nat
  word : Nat
  maxAlign : Nat
  wide : Bool
  deriving BEq, Hashable, Repr, Inhabited

def Data.lp64 : Data := { ptr := 8, word := 8, maxAlign := 16, wide := true }

def Data.ilp32 : Data := { ptr := 4, word := 4, maxAlign := 8, wide := false }

def Data.prim (d : Data) (size : Nat) : Nat × Nat := (size, max 1 (min size d.maxAlign))

inductive Class where
  | ptr
  | word
  | scalar
  deriving BEq, Hashable, Repr, Inhabited

structure Field where
  cls : Class
  size : Nat
  align : Nat
  deriving BEq, Hashable, Repr, Inhabited

def Field.ptr (d : Data) : Field := { cls := .ptr, size := d.ptr, align := d.ptr }

def Field.word (d : Data) : Field := { cls := .word, size := d.word, align := d.word }

def Field.scalar (sa : Nat × Nat) : Field := { cls := .scalar, size := sa.1, align := sa.2 }

inductive Order where
  | declared
  | byClassThenAlignDesc
  deriving BEq, Hashable, Repr, Inhabited

structure Placed where
  offsets : List Nat
  size : Nat
  align : Nat
  deriving BEq, Hashable, Repr, Inhabited

def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

def pack (fs : List Field) : List Nat × Nat × Nat :=
  let (os, sz, al) := fs.foldl (fun (os, sz, al) f =>
    let o := roundUp sz f.align
    (os.push o, o + f.size, max al f.align)) ((#[] : Array Nat), 0, 1)
  (os.toList, sz, al)

private def classified (fs : List Field) : List (Field × Nat) :=
  let ix := fs.zipIdx
  let of (c : Class) := ix.filter (·.1.cls == c)
  of .ptr ++ of .word ++ (of .scalar).mergeSort (fun a b => a.1.align ≥ b.1.align)

def order : Order → List Field → List Nat
  | .declared, fs => List.range fs.length
  | .byClassThenAlignDesc, fs => (classified fs).map (·.2)

def unpermute (perm : List Nat) (os : List Nat) (n : Nat) : List Nat :=
  ((perm.zip os).foldl (fun a (i, o) => a.setIfInBounds i o) (Array.replicate n 0)).toList

def place (o : Order) (fs : List Field) : Placed :=
  let (os, sz, al) := match o with
    | .declared => pack fs
    | .byClassThenAlignDesc =>
      let (fields, perm) := (classified fs).unzip
      let (os, sz, al) := pack fields
      (unpermute perm os fs.length, sz, al)
  { offsets := os, size := roundUp sz al, align := al }

def areaStart (fs : List Field) : Nat :=
  (pack (fs.filter (·.cls != .scalar))).2.1

def cell (fs : List Field) : Placed :=
  let (fields, perm) := (classified fs).unzip
  let (heads, scal) := fields.partition (·.cls != .scalar)
  let (hos, hsz, hal) := pack heads
  let (sos, ssz, sal) := pack scal
  { offsets := unpermute perm (hos ++ sos.map (hsz + ·)) fs.length, size := hsz + ssz, align := max hal sal }

def union (ps : List Placed) : Field :=
  let al := ps.foldl (fun m p => max m p.align) 1
  let sz := ps.foldl (fun m p => max m p.size) 0
  { cls := .scalar, size := roundUp sz al, align := al }

def tagged (tag : Field) (ps : List Placed) : Placed := place .declared [tag, union ps]

end Gear.Layout

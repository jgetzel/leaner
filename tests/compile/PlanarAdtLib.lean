structure Props where
  lo : Option UInt32
  hi : Option UInt32

mutual
inductive HK where
  | empty
  | lit (c : UInt32)
  | cls (s : Array (UInt32 × UInt32))
  | cat (hs : Array H)
inductive H where
  | mk (kind : HK) (props : Props) (ids : Array UInt64)
end

def H.kind : H → HK | .mk k _ _ => k

namespace PlanarAdtLib

def sumFst (a : Array (UInt32 × UInt32)) : UInt32 := go 0 0 where
  go (i : Nat) (acc : UInt32) : UInt32 :=
    if h : i < a.size then go (i + 1) (acc * 131 + a[i].1) else acc

def sumSnd (a : Array (UInt32 × UInt32)) : UInt32 := go 0 0 where
  go (i : Nat) (acc : UInt32) : UInt32 :=
    if h : i < a.size then go (i + 1) (acc * 131 + a[i].2) else acc

partial def render (h : H) (col : Nat) : String :=
  match h.kind with
  | HK.empty => "empty"
  | .lit c => s!"lit {c}"
  | .cls s => s!"cls {sumFst s} {sumSnd s}"
  | .cat hs => "cat" ++ String.join (hs.toList.map fun h => "\n" ++ "".pushn ' ' col ++ render h (col + 2))

def describe (h : H) : String :=
  match h.kind with
  | .cls s => s!"cls {sumFst s} {sumSnd s}"
  | _ => "other"

end PlanarAdtLib

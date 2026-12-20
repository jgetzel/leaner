module

public import Hpl.Front.IR.Ty
import Hpl.Front.Subset

public section

namespace Hpl

inductive Sc where
  | bool | u8 | u16 | u32 | u64 | usize | char | f64 | f32
  deriving Inhabited, BEq, DecidableEq

def Sc.all : List Sc := [.bool, .u8, .u16, .u32, .u64, .usize, .char, .f64, .f32]

def Sc.ty : Sc → Ty
  | .bool => .bool | .u8 => .u8 | .u16 => .u16 | .u32 | .char => .u32
  | .u64 => .u64 | .usize => .usize | .f64 => .f64 | .f32 => .f32

def Sc.leanName : Sc → Lean.Name
  | .char => `Char
  | s => s.ty.leanName

def Sc.wrap : Sc → String
  | .bool => "BBool" | .u8 => "BU8" | .u16 => "BU16" | .u32 => "BU32" | .u64 => "BU64"
  | .usize => "BUSize" | .char => "BChar" | .f64 => "BFloat" | .f32 => "BFloat32"

def Sc.tag : Sc → Char
  | .bool => 'b' | .u8 => '1' | .u16 => '2' | .u32 => '4' | .u64 => '8' | .usize => 'z' | .char => 'h' | .f64 => 'd' | .f32 => 'f'

def Sc.ofTag? (c : Char) : Option Sc := Sc.all.find? (·.tag == c)

def Sc.ofConst? (signed : Bool) (c : Lean.Name) : Option Sc :=
  match Sc.all.find? (·.leanName == c) with
  | some s => some s
  | none =>
    if !signed then none
    else if c == `Int8 then some .u8 else if c == `Int16 then some .u16
    else if c == `Int32 then some .u32 else if c == `Int64 then some .u64
    else if c == `ISize then some .usize else none

end Hpl

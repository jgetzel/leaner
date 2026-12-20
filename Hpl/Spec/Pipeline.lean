module

public import Hpl.Spec.PassCache
public import Hpl.Spec.Flags
public import Hpl.Base.Options
public import Hpl.Sem.Lib

public section

namespace Hpl.Pipeline
open Lean Hpl Hpl.Driver

structure Outside where
  lean : NameSet := {}
  hpli : NameSet := {}
  copies : Bool := false
  fromC : NameSet := {}

def Outside.map (f : Name → Name) (o : Outside) : Outside :=
  { o with lean := o.lean.toList.foldl (·.insert <| f ·) {}, hpli := o.hpli.toList.foldl (·.insert <| f ·) {}, fromC := o.fromC.toList.foldl (·.insert <| f ·) {} }

structure Cfg where
  unbox : Bool := true
  lower : Option Nat := none
  flags : Flags := {}
  layout : Hpl.Options.LayoutPolicy := {}
  facts : PassCache.Facts
  pre : Pre
  outside : Outside := {}
  wantFacts : Bool := true
  defer : List String := []
  joins : Std.HashMap Name (Option (List (Bool × Bool))) := {}
  lib : LibTable
  p0 : List Decl := []
  facts0 : PassCache.Facts := {}

inductive StageRole where
  | plain | placeElab | argproj | closure | cse | unbox
  deriving DecidableEq, Repr, ToJson

structure Snap where
  name : String
  role : StageRole := .plain
  pos : Option Nat := none
  phase : Phase := {}
  prog : Program

end Hpl.Pipeline

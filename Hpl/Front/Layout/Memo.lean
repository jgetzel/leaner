module

public import Hpl.Front.IR.Ty
public import Lean.Expr

public section

namespace Hpl.Layout

inductive SumWhy where
  | recursive
  | recField (holder : Lean.Name)
  | size (bytes limit : Nat)
  | anyField
  | unknownField
  | unavailable (why : String)

def SumWhy.text : SumWhy → String
  | .recursive => "recursive"
  | .recField n => s!"field of recursive {n}"
  | .size b limit => s!"size={b}>{limit}"
  | .anyField => "lcAny field"
  | .unknownField => "unknown field"
  | .unavailable why => why

inductive SumDecision where
  | byValue
  | kept (why : SumWhy)

abbrev SumDecisions := Array (Ty.Lean × SumDecision)

structure Result where
  rep : Option (Option Ty)
  sum? : Option SumDecision := none

structure Entry where
  lay : Option Ty
  why : String := ""
  stride : Bool := false
  unknown : Bool := false
  scc : Bool := false
  sum? : Option SumDecision := none
  deriving Inhabited

structure Memo where
  entries : Std.HashMap Lean.Expr Entry := {}
  adts : Std.HashMap Ty.Key AdtInfo := {}
  deriving Inhabited

structure OfState extends Memo where
  adtsWithReplay : Option (Std.HashMap Ty.Key AdtInfo) := none

def OfState.allAdts (s : OfState) : Std.HashMap Ty.Key AdtInfo := s.adtsWithReplay.getD s.adts

def OfState.register (s : OfState) (a : AdtInfo) : OfState :=
  { s with
    adts := s.adts.insert a.name a
    adtsWithReplay := s.adtsWithReplay.map (·.insert a.name a) }

def OfState.replay (s : OfState) (rows : Array (Ty.Key × AdtInfo)) : OfState :=
  let adts := s.allAdts
  let merged := rows.foldl (fun m (k, v) => m.insertIfNew k v) adts
  if merged.size == adts.size then s else { s with adtsWithReplay := some merged }

end Hpl.Layout

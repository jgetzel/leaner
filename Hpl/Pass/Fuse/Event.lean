module

public import Hpl.Front.IR.Expr

public section

namespace Hpl.Fuse
open Lean (Name)

inductive Why where
  | blank
  | text (s : String)
  | listMismatch (s : String)
  | builder
  | noList
  | noArray
  | returnsOther
  | zReturnsOther
  | resultUsesArray
  | consumerUsesArray
  | earlyExit
  | listLayout
  | calls (callee : Name)
  | effect (op : Option Name) (closure : Bool)
  | missingTail (callee : Name)
  | tail (callee : Name) (why : Why)
  | notMap (push : Why)
  | fromArray (first second : Why)
  | reversedPush (rev push : Why)
  | threeWays (rev push guarded : Why)
  deriving DecidableEq, Hashable, Repr

def Why.isBlank : Why → Bool
  | .blank => true
  | _ => false

def Why.rename (f : Name → Name) : Why → Why
  | .calls g => .calls (f g)
  | .effect op closure => .effect (op.map f) closure
  | .missingTail g => .missingTail (f g)
  | .tail g w => .tail (f g) (w.rename f)
  | .notMap w => .notMap (w.rename f)
  | .fromArray a b => .fromArray (a.rename f) (b.rename f)
  | .reversedPush a b => .reversedPush (a.rename f) (b.rename f)
  | .threeWays a b c => .threeWays (a.rename f) (b.rename f) (c.rename f)
  | w => w

inductive Outcome where
  | kept (why : Why)
  | unpaired
  | fused (worker : Option Name) (counted : Bool := false)
  | inPlace (x : Var)
  | joined (x : Var)
  | sliced (x : Var)
  deriving BEq, Hashable

def Outcome.rename (f : Name → Name) : Outcome → Outcome
  | .kept w => .kept (w.rename f)
  | .fused g counted => .fused (g.map f) counted
  | o => o

structure Site where
  caller : Name
  origin : Name := caller
  x : Var
  producer : Name
  consumer : Option Name
  outcome : Outcome
  deriving BEq, Hashable

inductive Event where
  | site (s : Site)
  | read (caller producer : Name) (consumer : Option Name) (outcome : Outcome)
  | noRead (caller : Name)
  | zip (caller producer worker : Name)
  | forward (caller fn producer step : Name)
  | bounded (caller fn producer : Name)
  | fuelOut
  deriving BEq, Hashable

def Event.atSite (caller : Name) (x : Var) (producer : Name) (consumer : Option Name) (outcome : Outcome) : Event :=
  .site { caller, x, producer, consumer, outcome }

def Event.rename (f : Name → Name) (e : Event) (origin : Name → Name := id) : Event :=
  match e with
  | .site s => .site { s with caller := f s.caller, origin := f (origin s.origin), producer := f s.producer,
                              consumer := s.consumer.map f, outcome := s.outcome.rename f }
  | .read c p g o => .read (f c) (f p) (g.map f) (o.rename f)
  | .noRead c => .noRead (f c)
  | .zip c p w => .zip (f c) (f p) (f w)
  | .forward c g p a => .forward (f c) (f g) (f p) (f a)
  | .bounded c g p => .bounded (f c) (f g) (f p)
  | .fuelOut => .fuelOut

end Hpl.Fuse

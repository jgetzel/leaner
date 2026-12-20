module

public import Hpl.Front.IR.Decl
public import Lean.Expr
import Gear.CText

@[expose] public section

namespace Hpl

structure SpecInst where
  args : Array (Option (Ty × Lean.Expr))
  opened : Array Bool
  free : Bool
  deriving BEq, Hashable

structure SpecKey where
  head : Lean.Name
  inst : Option SpecInst := none
  deriving BEq, Hashable

def SpecInst.tag (i : SpecInst) : String := "k" ++ Gear.CText.hex16 (hash i)

def SpecInst.isTag (s : String) : Bool :=
  match s.toList with
  | 'k' :: cs => cs.length == 16 && cs.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  | _ => false

structure SpecFacts where
  owned : List Nat := []
  lent : List Nat := []
  nofree : Bool := false
  uniq : List Nat := []
  deriving BEq, Hashable, ReflBEq, LawfulBEq

def SpecFacts.isEmpty (f : SpecFacts) : Bool := f.owned.isEmpty && f.lent.isEmpty && !f.nofree && f.uniq.isEmpty

def SpecFacts.tag (f : SpecFacts) : String := "_hpl_f" ++ Gear.CText.hex16 (hash f)

def SpecFacts.made (f : SpecFacts) : Made := .facts f.uniq

def Decl.keyed? (d : Decl) : Option (Lean.Name × List Nat) := match d.made with
  | (b, .facts us) :: _ => some (b, us)
  | _ => none

def SpecFacts.name (f : SpecFacts) (n : Lean.Name) : Lean.Name :=
  if f.isEmpty then n else .str n f.tag

def SpecKey.name (k : SpecKey) (role : Made) : Lean.Name :=
  match k.inst with
  | some i => .str (role.name k.head) i.tag
  | none => role.name k.head

end Hpl

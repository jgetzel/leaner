module

public section

namespace Gear

class Spell (α : Type) where
  all : List α
  name : α → String

def Spell.names (α : Type) [Spell α] : List String := (Spell.all : List α).map Spell.name

def Spell.find? {α : Type} [Spell α] (s : String) : Option α := (Spell.all : List α).find? (Spell.name · == s)

end Gear

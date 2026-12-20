namespace Hpl
namespace Place

structure TL where
  ty : Nat
  lay : Nat
  facts : Nat := 0
  hint : Option Nat := none
  key : Nat := 0

def TL.produced (t : TL) (lay : Nat) : TL := { ty := t.ty, lay, facts := t.facts }

def TL.relay (t : TL) (lay : Nat) : TL := { t with lay }

end Place

def plantedRelaid (t : Place.TL) : Place.TL := { t with lay := 0 }

def plantedProduced (t : Place.TL) : Place.TL := t.produced 0

def plantedRelay (t : Place.TL) : Place.TL := t.relay 0

def plantedWant (t : Place.TL) : Place.TL := { t with hint := some 1 }

end Hpl

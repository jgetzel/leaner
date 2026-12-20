module

public import Hpl.Front.Rep

@[expose] public section

namespace Hpl.Rep

def keyless (t : Place.TL) : Place.TL :=
  { t.withObject none with key := .anyTy }

def forgetKeys (d : Decl) : Decl :=
  { d.mapTL (fun _ => keyless) with ret := keyless d.ret }

def OwnKeysSpec : Prop :=
  ∀ p : Program,
    (Program.ownKeys p).decls.map forgetKeys = p.decls.map forgetKeys ∧
    let types (d : Decl) := d.ret :: (d.params ++ d.body.binders).map (·.2)
    ∀ ds ∈ p.decls.zip (Program.ownKeys p).decls,
      ∀ ts ∈ (types ds.1).zip (types ds.2),
        ts.2.key.hasVar = false ∧ (ts.2.facts.object = none ∨ ts.2.facts.object = ts.1.facts.object)

end Hpl.Rep

module

public import Hpl.Check.PlaceDiag
public import Hpl.Pass.PlaceSub

public section

namespace Hpl.Place

def PlaceDiagSpec : Prop :=
  ∀ (G : Types) (h w : LTy), G.apart h w = true → G.le h w = false ∧ G.le w h = false

end Hpl.Place

module

public import Hpl.Front.IR
import Hpl.Front.IRUtil

public section

namespace Hpl.DeclEq

deriving instance BEq for Lit
deriving instance BEq for CatLeaf
deriving instance BEq for Expr
private instance : BEq Code := ⟨Code.beqWith (· == ·)⟩
local instance : BEq Place.TL := ⟨Place.TL.beq⟩
deriving instance BEq for Decl.BodyFacts, Decl.JoinDriver, Decl.ParDriver, Decl.SlotPlan, Decl.Facts
deriving instance BEq for Decl

end Hpl.DeclEq

module

public import Hpl.Back.C
public import Gear.Codec
import Gear.Codec.Derive

public section

namespace Hpl.Codec.CTree
open Gear.Codec
open Hpl Hpl.Codec

derive_codec C.Dim C.Ty

derive_codec C.Lit C.BinOp C.Rd C.Fx C.Expr

derive_codec C.Callee C.Stmt

derive_codec C.Scope C.Inl C.Attr C.Link C.Fn C.Item C.LinkCond C.LinkCfg C.Knob C.Guard C.FnMacro C.MacroStep C.Replacement C.Macro C.Pp

mutual
def _root_.Hpl.C.Top.codecPut : C.Top → ByteArray → ByteArray
  | .item i compact => putTag 0 ≫ Codec.put i ≫ Codec.put compact
  | .include h => putTag 1 ≫ Codec.put h
  | .legacy t xs rs gs => putTag 2 ≫ Codec.put t ≫ Codec.put xs ≫ Codec.put rs ≫ Codec.put gs
  | .typedef t x => putTag 3 ≫ Codec.put t ≫ Codec.put x
  | .comment s => putTag 4 ≫ Codec.put s
  | .structDef tag ts xs => putTag 5 ≫ Codec.put tag ≫ Codec.put ts ≫ Codec.put xs
  | .ext t x => putTag 6 ≫ Codec.put t ≫ Codec.put x
  | .asmProto l r x ps lbl => putTag 7 ≫ Codec.put l ≫ Codec.put r ≫ Codec.put x ≫ Codec.put ps ≫ Codec.put lbl
  | .ifs arms els => putTag 8 ≫ C.Top.codecPutArms arms ≫ C.Top.codecPuts els
  | .define m => putTag 9 ≫ Codec.put m
  | .attrMacro m as => putTag 10 ≫ Codec.put m ≫ Codec.put as
  | .error m => putTag 11 ≫ Codec.put m
  | .knob k d => putTag 12 ≫ Codec.put k ≫ Codec.put d
  | .fnMacro m b => putTag 13 ≫ Codec.put m ≫ Codec.put b
  | .valueMacro x e => putTag 14 ≫ Codec.put x ≫ Codec.put e
  | .includeMacro k => putTag 15 ≫ Codec.put k
  | .vector t x b a m => putTag 16 ≫ Codec.put t ≫ Codec.put x ≫ Codec.put b ≫ Codec.put a ≫ Codec.put m
  | .decl t xs => putTag 17 ≫ Codec.put t ≫ Codec.put xs
def _root_.Hpl.C.Top.codecPutsGo : List C.Top → ByteArray → ByteArray
  | [] => id
  | t :: ts => C.Top.codecPut t ≫ C.Top.codecPutsGo ts
def _root_.Hpl.C.Top.codecPuts (ts : List C.Top) : ByteArray → ByteArray := putNat ts.length ≫ C.Top.codecPutsGo ts
def _root_.Hpl.C.Top.codecPutArmsGo : List (C.Pp × List C.Top) → ByteArray → ByteArray
  | [] => id
  | (p, b) :: as => Codec.put p ≫ C.Top.codecPuts b ≫ C.Top.codecPutArmsGo as
def _root_.Hpl.C.Top.codecPutArms (as : List (C.Pp × List C.Top)) : ByteArray → ByteArray := putNat as.length ≫ C.Top.codecPutArmsGo as
end

@[inline] def _root_.Hpl.C.Top.codecGetK (rec : Dec C.Top) (n t : Nat) : Dec C.Top :=
  match t with
  | 0 => do return .item (← Codec.get n) (← Codec.get n)
  | 1 => do return .include (← Codec.get n)
  | 2 => do let t ← Codec.get n; let xs ← Codec.get n; let rs ← Codec.get n; return .legacy t xs rs (← Codec.get n)
  | 3 => do let t ← Codec.get n; return .typedef t (← Codec.get n)
  | 4 => do return .comment (← Codec.get n)
  | 5 => do let tag ← Codec.get n; let ts ← Codec.get n; return .structDef tag ts (← Codec.get n)
  | 6 => do let t ← Codec.get n; return .ext t (← Codec.get n)
  | 7 => do let l ← Codec.get n; let r ← Codec.get n; let x ← Codec.get n; let ps ← Codec.get n; return .asmProto l r x ps (← Codec.get n)
  | 8 => do let arms ← getList (getPair (Codec.get n) (getList rec)); return .ifs arms (← getList rec)
  | 9 => do return .define (← Codec.get n)
  | 10 => do let m ← Codec.get n; return .attrMacro m (← Codec.get n)
  | 11 => do return .error (← Codec.get n)
  | 12 => do let k ← Codec.get n; return .knob k (← Codec.get n)
  | 13 => do let m ← Codec.get n; return .fnMacro m (← Codec.get n)
  | 14 => do let x ← Codec.get n; return .valueMacro x (← Codec.get n)
  | 15 => do return .includeMacro (← Codec.get n)
  | 16 => do
    let t ← Codec.get n
    let x ← Codec.get n
    let b ← Codec.get n
    let a ← Codec.get n
    return .vector t x b a (← Codec.get n)
  | 17 => do let t ← Codec.get n; return .decl t (← Codec.get n)
  | _ => Dec.fail

def _root_.Hpl.C.Top.codecGet : Nat → Dec C.Top
  | 0 => Dec.fail
  | n + 1 => getTag >>= fun t => C.Top.codecGetK (C.Top.codecGet n) n t

instance : Codec C.Top := ⟨C.Top.codecPut, C.Top.codecGet⟩

derive_codec C.DeclOut C.Global C.CUnit

end Hpl.Codec.CTree

module

import Gear.Codec.Derive
import Gear.CText
public import Hpl.Front.IR.Decl
public import Hpl.Front.Layout.Memo
import Gear.Cache
import Hpl.Front.Codec
open Gear

public section

namespace Hpl.Codec
open Gear.Codec
open Hpl Lean

derive_codec Lean.LevelMVarId Lean.Level

def binderTag : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

def binderOf : Nat → Dec BinderInfo
  | 0 => pure .default | 1 => pure .implicit | 2 => pure .strictImplicit | 3 => pure .instImplicit | _ => Dec.fail

def putData : DataValue → ByteArray → ByteArray
  | .ofString s => putTag 0 ≫ Codec.put s
  | .ofBool b => putTag 1 ≫ Codec.put b
  | .ofName n => putTag 2 ≫ Codec.put n
  | .ofNat k => putTag 3 ≫ Codec.put k
  | .ofInt i => putTag 4 ≫ Codec.put i
  | .ofSyntax _ => putTag 5

def getData (n : Nat) : Dec DataValue := getTag >>= fun t => match t with
  | 0 => do return .ofString (← Codec.get n)
  | 1 => do return .ofBool (← Codec.get n)
  | 2 => do return .ofName (← Codec.get n)
  | 3 => do return .ofNat (← Codec.get n)
  | 4 => do return .ofInt (← Codec.get n)
  | _ => Dec.fail

instance : Codec DataValue := ⟨putData, getData⟩

def putExpr : Lean.Expr → ByteArray → ByteArray
  | .bvar i => putTag 0 ≫ Codec.put i
  | .fvar f => putTag 1 ≫ Codec.put f.name
  | .mvar m => putTag 2 ≫ Codec.put m.name
  | .sort l => putTag 3 ≫ Codec.put l
  | .const c ls => putTag 4 ≫ Codec.put c ≫ Codec.put ls
  | .app f a => putTag 5 ≫ putExpr f ≫ putExpr a
  | .lam n t b bi => putTag 6 ≫ Codec.put n ≫ putExpr t ≫ putExpr b ≫ putTag (binderTag bi)
  | .forallE n t b bi => putTag 7 ≫ Codec.put n ≫ putExpr t ≫ putExpr b ≫ putTag (binderTag bi)
  | .letE n t v b nd => putTag 8 ≫ Codec.put n ≫ putExpr t ≫ putExpr v ≫ putExpr b ≫ Codec.put nd
  | .lit (.natVal k) => putTag 9 ≫ Codec.put k
  | .lit (.strVal s) => putTag 10 ≫ Codec.put s
  | .mdata m e => putTag 11 ≫ Codec.put m.entries ≫ putExpr e
  | .proj s i e => putTag 12 ≫ Codec.put s ≫ Codec.put i ≫ putExpr e

def getExpr : Nat → Dec Lean.Expr
  | 0 => Dec.fail
  | n + 1 => getTag >>= fun t => match t with
    | 0 => do return Lean.Expr.bvar (← Codec.get n)
    | 1 => do return Lean.Expr.fvar ⟨← Codec.get n⟩
    | 2 => do return Lean.Expr.mvar ⟨← Codec.get n⟩
    | 3 => do return Lean.Expr.sort (← Codec.get n)
    | 4 => do let c ← Codec.get n; return Lean.Expr.const c (← Codec.get n)
    | 5 => do let f ← getExpr n; return Lean.Expr.app f (← getExpr n)
    | 6 => do let x ← Codec.get n; let t ← getExpr n; let b ← getExpr n; return Lean.Expr.lam x t b (← getTag >>= binderOf)
    | 7 => do let x ← Codec.get n; let t ← getExpr n; let b ← getExpr n; return Lean.Expr.forallE x t b (← getTag >>= binderOf)
    | 8 => do let x ← Codec.get n; let t ← getExpr n; let v ← getExpr n; let b ← getExpr n; return Lean.Expr.letE x t v b (← Codec.get n)
    | 9 => do return Lean.Expr.lit (Lean.Literal.natVal (← Codec.get n))
    | 10 => do return Lean.Expr.lit (Lean.Literal.strVal (← Codec.get n))
    | 11 => do let m ← Codec.get n; return Lean.Expr.mdata ⟨m⟩ (← getExpr n)
    | 12 => do let s ← Codec.get n; let i ← Codec.get n; return Lean.Expr.proj s i (← getExpr n)
    | _ => Dec.fail

instance : Codec Lean.Expr := ⟨putExpr, getExpr⟩

end Hpl.Codec

namespace Hpl.Import.RtStore
open Lean

structure Delta where
  drops : Array (Ty.Lean × DropTy) := #[]
  adts : Array (Ty.Key × AdtInfo) := #[]
  exprs : Array (Ty.Key × Lean.Expr) := #[]
  ldata : Array (Name × Place.LData) := #[]
  linst : Array (Ty.Lean × Place.LTy) := #[]
  rows : Array (Ty.Lean × Hpl.Layout.Result) := #[]

structure Entry where
  decl : Hpl.Decl
  exts : Array ExtFn
  prims : Array Name
  paps : Array Name
  inline : Bool
  cold : Bool
  delta : Delta
  facts : Array (Name × PassCache.NameFact)

end Hpl.Import.RtStore

namespace Hpl.Codec
open Gear.Codec
derive_codec Layout.SumWhy Layout.SumDecision Layout.Result PassCache.NameFact Import.RtStore.Delta Import.RtStore.Entry
end Hpl.Codec

namespace Hpl.Import.RtStore
open Lean

def read (k b : ByteArray) : Option Entry := do
  let v ← Cache.hit? k b
  let e ← Codec.decode v
  if Codec.encode e == v then some e else none

def blob (k : ByteArray) (e : Entry) : ByteArray :=
  let body := Cache.entry k (Codec.encode e)
  Cache.header (hash body).toNat ++ body

def readBlob (k b : ByteArray) : Option Entry := do
  guard (b.size ≥ 8)
  let body := b.extract 8 b.size
  guard (b.extract 0 8 == Cache.header (hash body).toNat)
  read k body

def canon (e : Entry) : Option Entry :=
  (Codec.decode (Codec.encode e) : Option Entry).filter (Codec.encode · == Codec.encode e)

def file (dir : System.FilePath) (k : ByteArray) : System.FilePath :=
  let h := CText.hex16 (hash k)
  dir / "rt" / (h.take 2).toString / s!"{(h.drop 2).toString}{CText.hex16 (hash (k.push 0))}"

structure Tables where
  rows : Std.HashMap Ty.Lean Hpl.Layout.Result := {}
  facts : Std.HashMap Name PassCache.NameFact := {}

end Hpl.Import.RtStore

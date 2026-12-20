import Leaner.Annot.Expect
import Hpl.Base.Options
import Hpl.Pass.Soa
import Hpl.Pass.Acc
import Hpl.Front.TargetIR
import Hpl.Back.EmitC.ArrOp
import Hpl.Pass.Unbox.Conv
import Hpl.Pass.Narrow
import Hpl.Pass.Version
import Hpl.Pass.Hoist
import Hpl.Pass.NestHoist
import Hpl.Pass.Imply
import Hpl.Pass.Elems
import Hpl.Pass.Facts

open Hpl

namespace Usize32Ir

def pair : Ty := .struct (.lean .natTy) (Layout.planar (Layout.structRec 0 [(.usize 0, .usize), (.usize 1, .usize), (.scalar 2 0 .u32, .u32)]))

def wordOf (t : Target.Target) : Nat := ({ target := some t } : Flags).word

def usizeUnit (w : Nat) : List Nat :=
  (Acc.late w).filterMap fun o => match o.one with
    | .int .usize n => if o.ty == `USize then some n else none
    | _ => none

def literal (n : Nat) : Program :=
  { decls := [{ name := `f, formals := [], ret := Place.TL.usize, body := .let 0 Place.TL.usize false (.lit (.int .usize n)) (.ret 0) }] }

@[expect elab]
def planarComment (t : Target.Target) : Bool :=
  match EmitC.ArrOp.Env.of? t.layout (.arr pair) with
  | some env => (EmitC.ArrOp.head env).any fun | .comment c => c.contains s!"f1:size_t@{t.layout.word}" | _ => false
  | none => false

#guard Target.all.all fun t => wordOf t == t.bits
#guard Target.all.all fun t => t.layout.word * 8 == t.bits
#guard Target.all.all fun t => Ty.usize.maxOn t.bits == 2 ^ t.bits - 1 && Ty.u64.maxOn t.bits == 2 ^ 64 - 1 && Ty.u32.maxOn t.bits == 2 ^ 32 - 1
#guard Target.all.all fun t => Ty.usize.wrapOn t.bits (2 ^ 64 - 1) == 2 ^ t.bits - 1 && Ty.usize.wrapOn t.bits (2 ^ t.bits + 5) == 5
#guard Target.all.all fun t => (Ty.usize.bytesOn t.layout.word) * 8 == t.bits
#guard Target.all.all fun t => (Soa.planes t.layout.word pair).map (·.2.2.2) == [0, t.layout.word, 2 * t.layout.word]
#guard Target.all.all fun t => (usizeUnit t.bits).contains (2 ^ t.bits - 1) && (usizeUnit t.bits).all (· < 2 ^ t.bits)
#guard Target.all.all fun t => (Target.check32 t (literal (2 ^ 32 - 1))).isEmpty && (Target.check32 t (literal (2 ^ 32))).isEmpty == (t.bits == 64)
#guard Target.all.all fun t => (Target.check32 t (literal (2 ^ 64 - 1))).isEmpty == (t.bits == 64)
#guard Target.all.all planarComment
#guard Target.all.all fun t => match Unbox.Conv.litAt t.bits {} .usize (.nat (2 ^ 64 + 2 ^ 33 + 5)) with
  | some (.lit (.int .usize n)) => n == (2 ^ 33 + 5) % 2 ^ t.bits
  | _ => false

def addDecl : Decl :=
  { name := `add, formals := [{ x := 0, tl := .nat }, { x := 1, tl := .nat }], ret := .nat, body := .let 2 .nat false (.prim `Nat.add [0, 1]) (.ret 2) }

def narrowsAt (bits b : Nat) : Bool :=
  (Narrow.solveOnce { bits } addDecl [(0, b), (1, b)]).decl.body.any fun | .let _ _ _ (.arith ..) _ => true | _ => false

def decDecl : Decl :=
  { name := `g, formals := [{ x := 0, tl := .internal }], ret := .internal,
    body := .dec 0 (.ret 0) }

def keepsDec (bits b : Nat) : Bool :=
  (toString (repr (Imply.decl bits { decDecl with formals := decDecl.formals.map ({ · with bound := some b }) }).body)).contains "dec"

def scalarLit (bits n : Nat) : Bool :=
  let cx : Elems.Input := { bits, sums := fun _ => none, fields := fun _ => .top, pf := fun _ => [], exts := {} }
  ((Elems.expr0 cx 0 (.lit (.nat n))).run {}).2.env.contains 0

#guard Target.all.all fun t => narrowsAt t.bits (2 ^ (t.bits - 2) - 1) && !narrowsAt t.bits (2 ^ (t.bits - 2))
#guard narrowsAt 64 (2 ^ 40) && !narrowsAt 32 (2 ^ 40) && narrowsAt 32 (2 ^ 20)
#guard Target.all.all fun t => (Version.bounds t.bits).all (· ≤ Narrow.smallMaxOn t.bits) && (Version.bounds t.bits).head? == some (2 ^ (t.bits - 2)) && Version.sizeB t.bits ≤ Narrow.smallMaxOn t.bits
#guard Version.bounds 64 == [2 ^ 62, 2 ^ 31, 2 ^ 20] && Version.sizeB 64 == 2 ^ 61
#guard Target.all.all fun t => (Hoist.reservePushes t.bits - 1) * Hoist.reserveLimit t.bits < 2 ^ t.bits
#guard Hoist.reservePushes 64 == 2 ^ 24 && Hoist.reserveLimit 64 == 2 ^ 40
#guard Target.all.all fun t => !keepsDec t.bits (Narrow.smallMaxOn t.bits) && keepsDec t.bits (Narrow.smallMaxOn t.bits + 1)
#guard Target.all.all fun t => scalarLit t.bits (Narrow.smallMaxOn t.bits) && !scalarLit t.bits (Narrow.smallMaxOn t.bits + 1)
#guard Target.all.all fun t => (Check.Facts.natOf { bits := t.bits } none (.lit (.nat (Narrow.smallMaxOn t.bits)))).isSome && (Check.Facts.natOf { bits := t.bits } none (.lit (.nat (Narrow.smallMaxOn t.bits + 1)))).isNone
#guard Target.all.all fun t => Check.Facts.maskMax t.bits .usize == 2 ^ t.bits - 1 && Check.Facts.maskMax t.bits .u64 == 2 ^ 64 - 1

end Usize32Ir

module

public import Hpl.Base.Target
public import Hpl.Base.Fail
public import Hpl.Front.IR.Decl

public section

namespace Hpl.Target

def boxTagged (bits : Nat) : Ty → Bool
  | .bool | .u8 => true
  | .u16 => tags bits 16
  | .u32 => tags bits 32
  | .u64 | .usize | .f64 | .f32 | .obj | .int | .struct .. | .arr .. | .adt .. | .sum .. | .u128 => false

private def litName (n : Nat) : Lean.Name := (Made.natLit n).name (Made.natLits.name .anonymous)

private def bigOn (bits n : Nat) : Bool := Narrow.smallMaxOn bits < n && n < 2 ^ 63

private def litsIn (bits : Nat) (c : Code) : StateM (List Nat) Code := Code.rewriteM (Code.Hooks.toRewrite { «let» := fun _ x t ct e _ k => match e with
    | .lit (.nat n) =>
      if bigOn bits n then do
        modify fun s => if s.contains n then s else s ++ [n]
        return .let x t false (.call (litName n) []) (← k)
      else return .let x t ct e (← k)
    | _ => return .let x t ct e (← k) }) () c

def lowerLits (bits : Nat) (p : Program) : Program := Id.run do
  let mut lits : List Nat := []
  let mut ds : List Decl := []
  for d in p.decls do
    let (b, ls) := (litsIn bits d.body).run lits
    lits := ls
    ds := ds ++ [{ d with body := b }]
  let mk (n : Nat) : Decl := { name := litName n, made := [(Made.natLits.name .anonymous, .natLit n), (.anonymous, .natLits)], formals := [], ret := Place.TL.nat, body := .let 0 Place.TL.nat false (.lit (.nat n)) (.ret 0), internal := true, once := true }
  return p.withDecls (ds ++ (lits.filter fun n => !p.declMap.contains (litName n)).map mk)

private def bigStatic (bits : Nat) : SVal → Bool
  | .scalar n => Narrow.smallMaxOn bits < n
  | .ctor _ fs | .clo _ _ _ fs => fs.attach.any fun ⟨f, _⟩ => bigStatic bits f
  | .str _ => false

private def why32 (word : Nat) (d : Decl) : Option String :=
  let go (c : Code) : Option String := Code.walk (ρ := Unit) (fun _ _ fc => match fc with
    | .let x t _ e k =>
      if t.lay matches .int then some s!"x_{x} is in hpl's 63-bit Int word"
      else match e with
        | .lit (.static s) => if bigStatic word s then some s!"x_{x} is a static value with a tagged scalar of 2^{word - 1} or more" else k ()
        | .lit (.nat n) => if bigOn word n && !(d.once && d.made.head?.any (·.2 == .natLit n)) then some s!"x_{x} is the Nat literal {n}, a tagged scalar only on a wider word than {word} bits" else k ()
        | .lit (.int .usize n) => if 2 ^ word ≤ n then some s!"x_{x} is the USize literal {n}, past the target's {word}-bit word" else k ()
        | .lit (.boxed .usize n) => if 2 ^ word ≤ n.toNat then some s!"x_{x} is the boxed USize literal {n}, past the target's {word}-bit word" else k ()
        | .lit (.bool _) | .lit (.int ..) | .lit (.f64 _) | .lit (.f32 _) | .lit (.erased) | .lit (.str _) | .lit (.boxed ..) | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .conv .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .reset .. | .reuse .. | .wide .. => k ()
    | .jp _ ps _ b k => if ps.any (·.2.lay matches .int) then some "a join point parameter is in hpl's 63-bit Int word" else (b ()).orElse fun _ => k ()
    | .cases _ alts d => (alts.findSome? (·.2 ())).orElse fun _ => d.bind (· ())
    | .inc _ _ k | .dec _ k => k ()
    | .jmp .. | .ret _ | .unreachable => none) () c
  if d.params.any (·.2.lay matches .int) || d.ret.lay matches .int then some "a parameter or the result is in hpl's 63-bit Int word" else go d.body

def check32 (t : Target) (p : Program) : List (Lean.Name × String) :=
  if t.bits == 64 then [] else p.decls.filterMap fun d => (why32 t.bits d).map (d.name, ·)

def refusal32? (t : Target) (p : Program) : Option Fail :=
  match check32 t p with
  | [] => none
  | bad => some (.target (bad.map fun (g, w) => (toString g, w)) t.name)

end Hpl.Target

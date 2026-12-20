module

public import Hpl.Front.Rep
public import Hpl.Front.CodeKit
public import Gear.Fix
open Gear

public section

namespace Hpl.TyCheck

open Std (HashMap HashSet)

namespace Old

inductive Loc where
  | obj (i : Nat)
  | usize (i : Nat)
  | scalar (words off : Nat)
  deriving BEq, Hashable, Repr, Inhabited

inductive Ty where
  | bool | u8 | u16 | u32 | u64 | usize | f64 | f32 | obj
  | int
  | struct (name : String) (cidx size usize ssize : Nat) (fields : List (Loc × Ty))
  | arr (elem : Ty)
  | adt (name : String)
  | sum (name : String)
  | u128
  deriving Inhabited, Repr

mutual
def tyEq : Ty → Ty → Bool
  | .struct n c s u ss fs, .struct n' c' s' u' ss' fs' =>
    n == n' && c == c' && s == s' && u == u' && ss == ss' && fieldsEq fs fs'
  | .arr a, .arr b => tyEq a b
  | .adt a, .adt b | .sum a, .sum b => a == b
  | .bool, .bool | .u8, .u8 | .u16, .u16 | .u32, .u32 | .u64, .u64 | .usize, .usize | .f64, .f64 | .f32, .f32 | .obj, .obj
  | .int, .int | .u128, .u128 => true
  | .bool .., _ | .u8 .., _ | .u16 .., _ | .u32 .., _ | .u64 .., _ | .usize .., _ | .f64 .., _ | .f32 .., _ | .obj .., _ | .int .., _ | .struct .., _ | .arr .., _ | .adt .., _ | .sum .., _ | .u128 .., _ => false
def fieldsEq : List (Loc × Ty) → List (Loc × Ty) → Bool
  | [], [] => true
  | (l, t) :: fs, (l', t') :: fs' => l == l' && tyEq t t' && fieldsEq fs fs'
  | _, _ => false
end

instance : BEq Ty := ⟨tyEq⟩

mutual
def hashOf : Ty → UInt64
  | .bool => 0 | .u8 => 1 | .u16 => 2 | .u32 => 3 | .u64 => 4 | .usize => 5 | .f64 => 6 | .f32 => 7 | .obj => 8 | .int => 9
  | .struct n c s u ss fs =>
    mixHash (mixHash (mixHash (mixHash (mixHash (mixHash 10 (hash n)) (hash c)) (hash s)) (hash u)) (hash ss)) (hashFields 7 fs)
  | .arr e => mixHash 11 (hashOf e)
  | .adt n => mixHash 12 (hash n)
  | .sum n => mixHash 13 (hash n)
  | .u128 => 14
def hashFields (r : UInt64) : List (Loc × Ty) → UInt64
  | [] => r
  | (l, t) :: fs => hashFields (mixHash r (mixHash (hash l) (hashOf t))) fs
end

def «show» : Ty → String
  | .bool => "Bool" | .u8 => "UInt8" | .u16 => "UInt16" | .u32 => "UInt32" | .u64 => "UInt64"
  | .usize => "USize" | .f64 => "Float" | .f32 => "Float32" | .obj => "object" | .int => "Int" | .u128 => "UInt128"
  | .struct n .. => n
  | .arr e => s!"Array ({«show» e})"
  | .adt n | .sum n => n

def fixed? : Ty → Option (Nat × Ty)
  | .struct n _ sz us ss fs => match fs with
    | (.obj _, e) :: _ => if sz = 0 ∧ us = 0 ∧ ss = 0 ∧ n.startsWith "~A" = true then some (fs.length, e) else none
    | _ => none
  | _ => none

def isProd (n : String) : Bool := ["Prod ", "MProd ", "PProd ", "Hpl.Internal.Prod "].any (n.startsWith ·)

def head (n : String) : String := (n.takeWhile (· != ' ')).toString

def leanText (n : String) : Option String :=
  if n.startsWith "~cell:" then none else some (if n.endsWith " ~lean" then (n.dropEnd 6).toString else n)

def packC (ls : List (Nat × Nat)) : Nat × Nat :=
  let (sz, al) := ls.foldl (fun (sz, al) (s, a) => ((sz + a - 1) / a * a + s, max al a)) (0, 1)
  ((sz + al - 1) / al * al, al)

def bytes : Ty → Nat
  | .bool | .u8 => 1 | .u16 => 2 | .u32 | .f32 => 4 | .u64 .. | .usize .. | .f64 .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => 8

def scalarSize : Ty → Nat
  | .u16 => 2 | .u32 | .f32 => 4 | .u64 | .usize | .f64 => 8 | .bool .. | .u8 .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => 1

def isObj : Ty → Bool
  | .obj | .int | .arr _ | .adt _ => true
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .struct .. | .sum .. | .u128 .. => false

def isScalar : Ty → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 => true
  | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => false

def isWord : Ty → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize => true
  | .f64 .. | .f32 .. | .obj .. | .int .. | .struct .. | .arr .. | .adt .. | .sum .. | .u128 .. => false

def holds : Ty → Bool
  | .obj | .int | .arr _ | .adt _ => true
  | .struct _ _ _ _ _ fs => fs.any (holds ·.2)
  | .sum _ => true
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .u128 .. => false

def tupOnly : Ty → Bool
  | .struct n .. => n.startsWith "~T:"
  | _ => false

def isCell : Ty → Bool
  | .adt n => n.startsWith "~cell:"
  | _ => false

def leaves : Ty → List Ty
  | .struct _ _ _ _ _ fs => fs.flatMap (leaves ·.2)
  | t => [t]

def strided (t : Ty) : Bool := t matches .struct .. && (leaves t).all isObj

def ptrElem : Ty → Bool
  | .obj | .adt _ | .int | .arr _ => true
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .struct .. | .sum .. | .u128 .. => false

def hasArr : Ty → Bool
  | .arr _ => true
  | .struct _ _ _ _ _ fs => fs.any (hasArr ·.2)
  | .bool .. | .u8 .. | .u16 .. | .u32 .. | .u64 .. | .usize .. | .f64 .. | .f32 .. | .obj .. | .int .. | .adt .. | .sum .. | .u128 .. => false

def leanObj (t : Ty) : Bool := t == .obj || isCell t || (match t with | .arr el => ptrElem el | _ => false)

def same (a b : Ty) : Bool := tyEq a b || ((a matches .bool | .u8) && (b matches .bool | .u8))

structure Adt where
  ctors : List (List Ty)
  byValue : List (List Ty)

abbrev Held := HashMap (Bool × String) (HashSet String)

def heldAdd (h : Held) (acc : HashSet String) (t : Ty) : HashSet String :=
  match t with
  | .struct n _ _ _ _ fs => fs.foldl (fun a f => heldAdd h a f.2) (acc.insert n)
  | .arr e => heldAdd h acc e
  | .sum n => (h.getD (true, n) {}).fold (·.insert ·) acc
  | .adt n => (h.getD (false, n) {}).fold (·.insert ·) acc
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => acc
termination_by t

def heldTotal (h : Held) : Nat := h.fold (fun k _ s => k + s.size) 0

def heldRound (adts : HashMap String Adt) (h : Held) : Held :=
  adts.fold (init := h) fun h n a =>
    let h := h.insert (false, n) (a.ctors.foldl (fun s c => c.foldl (fun s f => heldAdd h s f) s) (h.getD (false, n) {}))
    h.insert (true, n) (a.byValue.foldl (fun s fs => fs.foldl (heldAdd h) s) (h.getD (true, n) {}))

def heldFix (adts : HashMap String Adt) (fuel : Nat) (h : Held) : Held :=
  let round (h : Held) : Fix.Step Held := let h' := heldRound adts h; if heldTotal h' == heldTotal h then .stop h else .next h'
  (Fix.iterate round fuel h).settled.1

def heldStructs (adts : HashMap String Adt) : Held := heldFix adts (2 * adts.size + 1) {}

def holdsStructIn (h : Held) (ns : List String) (t : Ty) : Bool :=
  match t with
  | .struct n _ _ _ _ fs => ns.contains n || fs.any (holdsStructIn h ns ·.2)
  | .arr e => holdsStructIn h ns e
  | .sum n => ns.any (h.getD (true, n) {}).contains
  | .adt n => ns.any (h.getD (false, n) {}).contains
  | .bool | .u8 | .u16 | .u32 | .u64 | .usize | .f64 | .f32 | .obj | .int | .u128 => false
termination_by t

def holdsArr (adts : HashMap String Adt) (t : Ty) (fuel := adts.size + 1) : Bool :=
  match t, fuel with
  | .arr _, _ => true
  | .struct _ _ _ _ _ fs, fuel => fs.any (holdsArr adts ·.2 fuel)
  | .sum n, fuel + 1 => (adts[n]?.map fun a => a.byValue.any (·.any (holdsArr adts · fuel))).getD false
  | .sum _, 0 | .bool .., _ | .u8 .., _ | .u16 .., _ | .u32 .., _ | .u64 .., _ | .usize .., _ | .f64 .., _ | .f32 .., _ | .obj .., _ | .int .., _ | .adt .., _ | .u128 .., _ => false
termination_by (fuel, t)

def layout (adts : HashMap String Adt) (t : Ty) (fuel := adts.size + 1) : Option (Nat × Nat) :=
  match t, fuel with
  | .bool, _ | .u8, _ => some (1, 1) | .u16, _ => some (2, 2) | .u32, _ | .f32, _ => some (4, 4) | .u128, _ => some (16, 16)
  | .u64, _ | .usize, _ | .f64, _ | .obj, _ | .int, _ | .arr _, _ | .adt _, _ => some (8, 8)
  | .struct _ _ _ _ _ fs, fuel => (fs.mapM (layout adts ·.2 fuel)).map packC
  | .sum n, fuel + 1 => do
    let a ← adts[n]?
    let ps ← a.byValue.mapM fun fs => (fs.mapM (layout adts · fuel)).map packC
    let (us, ua) := ps.foldl (fun (s, al) (s', a') => (max s s', max al a')) (0, 1)
    pure (packC [(8, 8), ((us + ua - 1) / ua * ua, ua)])
  | .sum _, 0 => none
termination_by (fuel, t)

end Old

def renderSlot : Slot → Old.Loc
  | .obj i => .obj i
  | .usize i => .usize i
  | .scalar w o _ => .scalar w o

def slotTys : Ty → Bool
  | .struct _ r => r.fields.all fun | (.scalar _ _ st, t) => st == t | _ => true
  | _ => true

def scalarWords (r : Rec) (w : Nat) : Bool := r.fields.all fun | (.scalar w' _ _, _) => w' == w | _ => true

def slotSizes (r : Rec) : Bool := r.fields.all fun | (.scalar _ _ st, t) => st.layoutOn? .lp64 {} == t.layoutOn? .lp64 {} | _ => true

def recPairs : Ty → List (String × Bool)
  | .struct k r =>
    let h := r.leanHdr
    [("fixedForm", (k matches .fixed ..) == (r.lean matches .array)), ("words", scalarWords r (h.objs + h.usize)),
     ("structOrder", r.order matches .c _), ("place", r.place == (h, r.fields.map (·.1))),
     ("cAbi", match r.order with
       | .c (some a) => a.members.length == r.fields.length && r.lean matches .ctor _ && !r.planar
       | .c none | .lean | .hpl => true)]
  | _ => []

def adtMismatches (adts : List AdtInfo) : List String :=
  adts.flatMap fun a =>
    let order : Order := if a.byValue || a.name matches .cell _ then .lean else .hpl
    a.ctors.flatMap fun c =>
      [("ctorForm", c.lean matches .ctor _),
       ("order", c.order == order),
       ("slotSize", slotSizes c),
       ("words", scalarWords c (c.leanHdr.objs + c.leanHdr.usize))].filterMap fun (n, ok) =>
        if ok then none else some s!"ty-check\t{n}\t{a.name.render}\t{c.cidx}"

def keyMismatches (adts : HashMap Ty.Key AdtInfo) (roots : List Ty) : List String :=
  let (_, out) := roots.foldl (fun acc t => Ty.fold adts {} (fun (seen, out) u => match u with
    | .struct k r => match seen[k]? with
      | some p => if p == r.plc then (seen, out) else (seen, if out.contains k then out else out.push k)
      | none => (seen.insert k r.plc, out)
    | _ => (seen, out)) acc t) (({} : HashMap Ty.Key Rec.Plc), (#[] : Array Ty.Key))
  out.toList.map fun k => s!"ty-check\tkeyPlc\t{k.render}"

def render : Ty → Old.Ty
  | .bool => .bool | .u8 => .u8 | .u16 => .u16 | .u32 => .u32 | .u64 => .u64 | .usize => .usize | .f64 => .f64 | .f32 => .f32
  | .obj => .obj | .int => .int | .u128 => .u128
  | .struct k r =>
    let h := r.leanHdr
    .struct k.render r.cidx h.objs h.usize h.ssize (r.fields.attach.map fun ⟨f, _⟩ => (renderSlot f.1, render f.2))
  | .arr e => .arr (render e)
  | .adt k => .adt k.render
  | .sum k => .sum k.render

def renderAdts (adts : HashMap Ty.Key AdtInfo) : HashMap String Old.Adt :=
  adts.fold (init := {}) fun m k a =>
    m.insert k.render { ctors := a.ctors.map (·.fields.map (render ·.2)), byValue := a.vals.map (·.map render) }

def renderSet (s : HashSet Ty.Key) : HashSet String := s.fold (·.insert ·.render) {}

def renderHeld (h : Ty.Held) : Old.Held := h.fold (init := {}) fun m (b, k) s => m.insert (b, k.render) (renderSet s)

def exprTys : Expr → List Ty
  | .conv c _ => [c.src, c.dst].filter (· != .obj)
  | .op (.arr _ t) _ | .lit (.int t _) | .lit (.boxed t _) | .wide (.toWord t) _ => [t]
  | .proj s _ => [s.ty]
  | .ctor _ _ _ _ fs | .reuse _ _ _ _ _ _ fs => fs.map (·.1.ty)
  | _ => catchall% []

def declTys (d : Decl) : List Ty :=
  d.params.map (·.2.lay) ++ [d.ret.lay] ++ d.wants.toList.map (·.2) ++ d.ret.want.toList ++ (d.params ++ d.body.binders).filterMap (·.2.thint) ++ d.body.collect fun
    | .let _ t _ e _ => t.lay :: exprTys e
    | .jp _ ps _ _ _ => ps.map (·.2.lay)
    | .jmp .. | .cases .. | .ret .. | .unreachable | .inc .. | .dec .. => []

def argTys : CArg → List Ty
  | .val _ t _ | .arr _ t _ _ | .sarr _ t _ | .ref _ t _ | .out _ t _ | .cell _ t _ | .ring _ t _ _ => [t]
  | .unit _ | .str _ | .fn .. => []

def retTys : CRet → List Ty
  | .val t _ => [t]
  | .io r => retTys r
  | .outs r os => (r.map (·.1)).toList ++ os.map (·.2.1)
  | .unit | .inplace _ | .fn _ => []

def hintMismatches (p : Program) : List String :=
  p.decls.flatMap fun d => ((d.params ++ d.body.binders).map (fun (x, t) => (s!"x_{x}", t)) ++ [("ret", d.ret)]).filterMap fun (x, t) =>
    if let some kind := t.key.binderIssue? then some s!"ty-check\t{kind}\t{d.name}\t{x}\t{t.key.render}"
    else if t.want.any (·.tupOnly) then some s!"ty-check\twantTuple\t{d.name}\t{x}"
    else if t.thint.any (!·.tupOnly) then some s!"ty-check\tthintLayout\t{d.name}\t{x}"
    else if t.want.isSome && t.thint.isSome then some s!"ty-check\twantAndThint\t{d.name}\t{x}" else none

def programRoots (p : Program) : List Ty :=
  p.decls.flatMap declTys ++ p.adts.flatMap (fun a => a.fieldTys ++ a.byValueTys) ++
    p.exts.flatMap (fun e => e.ret :: e.params.map (·.ty) ++ match e.kind with | .hpl _ ps r => r :: ps | _ => []) ++ p.cstructs

def cRoots (p : Program) : List Ty :=
  p.exts.flatMap (fun e => match e.kind with | .cffi _ _ args ret _ => args.flatMap argTys ++ retTys ret | .standard _ | .inline _ | .lean _ | .hpl .. | .const .. | .static .. => []) ++
    p.callbacks.flatMap (fun cb => (cb.state.map (·.1)).toList ++ cb.args.flatMap argTys ++ retTys cb.ret ++ [cb.rty, cb.lret] ++ cb.lps.map (·.ty))

def programTys (p : Program) : Array Ty :=
  let adts := p.adtMap
  let seen : HashSet Ty := (programRoots p).foldl (fun s t => Ty.fold adts {} (fun s u => s.insert u) s t) {}
  seen.toArray

def sorted (s : HashSet String) : List String := s.toList.mergeSort (· < ·)

def keyPairs (k : Ty.Key) : List (String × Bool) :=
  [("head", k.head.render == Old.head k.render), ("prod", k.prod == Old.isProd k.render)]

def adtKeyPairs (k : Ty.Key) : List (String × Bool) :=
  keyPairs k ++ [("leanType", (k.leanType?.map (·.render)) == Old.leanText k.render)]

def structKeyPairs (k : Ty.Key) : List (String × Bool) :=
  keyPairs k ++ [("untuple", match k with
    | .fixed .. | .lb => true
    | k => (k.untuple.leanType?.map (·.render)) == some (if k.render.startsWith "~T:" then (k.render.drop 3).toString else k.render))]

def mismatches (p : Program) : List String := Id.run do
  let adts := p.adtMap
  let oadts := renderAdts adts
  let tys := programTys p
  let hNew := Ty.heldStructs adts
  let hOld := Old.heldStructs oadts
  let ks := (tys.toList.filterMap fun | .struct n .. => some n | _ => none).eraseDups
  let mut out := #[]
  let mut byText : HashMap String Ty := {}
  for t in tys do
    let o := render t
    let pairs : List (String × Bool) := [
      ("isObj", t.isObj == Old.isObj o), ("isScalar", t.isScalar == Old.isScalar o), ("isWord", t.isWord == Old.isWord o),
      ("holds", t.holds == Old.holds o), ("tupOnly", t.tupOnly == Old.tupOnly o), ("isCell", t.isCell == Old.isCell o),
      ("leaves", t.leaves.map render == Old.leaves o), ("strided", t.strided == Old.strided o), ("ptrElem", t.ptrElem == Old.ptrElem o),
      ("hasArr", t.hasArr == Old.hasArr o), ("leanObj", t.leanObj == Old.leanObj o), ("sizeAlign", t.layoutOn? .lp64 adts == Old.layout oadts o),
      ("bytes", t.bytes == Old.bytes o), ("scalarSize", !t.isScalar || (t.layoutOn? .lp64 adts).map (·.1) == some (Old.scalarSize o)),
      ("holdsArr", t.holdsArr adts == Old.holdsArr oadts o),
      ("heldAdd", sorted (renderSet (Ty.heldAdd hNew {} t)) == sorted (Old.heldAdd hOld {} o)),
      ("holdsStructIn", ks.all fun k => t.holdsStructIn hNew [k] == Old.holdsStructIn hOld [k.render] o),
      ("sameRep", [Ty.bool, .u8, .u16, .obj, t].all fun u => Ty.sameRep t u == Old.same o (render u) && Ty.sameRep u t == Old.same (render u) o),
      ("hash", Ty.hashOf t == Old.hashOf o), ("show", t.show == Old.show o),
      ("fixed", (t.fixed?.map fun (k, e) => (k, render e)) == Old.fixed? o), ("slotTy", slotTys t)] ++ recPairs t ++
      (match t with
        | .struct k .. => structKeyPairs k
        | .adt k | .sum k => adtKeyPairs k
        | _ => catchall% [])
    for (n, ok) in pairs do
      unless ok do out := out.push s!"ty-check\t{n}\t{(repr t).pretty 1000000}"
    let txt := (repr o).pretty 1000000
    match byText[txt]? with
    | some u => unless u == t do out := out.push s!"ty-check\tinjective\t{txt}"
    | none => byText := byText.insert txt t
  return out.toList ++ hintMismatches p ++ adtMismatches p.adts ++ keyMismatches adts (programRoots p ++ cRoots p)

end Hpl.TyCheck

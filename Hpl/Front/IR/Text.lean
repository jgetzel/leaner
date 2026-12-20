module

public import Hpl.Front.IR
public import Gear.Text
public import Gear.Codec
import Gear.Text.Derive
import Hpl.Front.Codec

public section

namespace Hpl.IRText
open Gear.Text
open Hpl

derive_text Ty.Bound

def seqs : List (String → String) → String → String
  | [] => fun s => s
  | p :: ps => seq p (seqs ps)

def paren (atom : Bool) (p : String → String) : String → String := if atom then seqs [lit "(", p, lit ")"] else p

def leanHead (h : Lean.Name) (us : List Nat) : String → String :=
  seq (putName h) (if us.isEmpty then fun s => s else lit (".{" ++ ", ".intercalate (us.map toString) ++ "}"))

mutual
def leanPut (atom : Bool) : Ty.Lean → String → String
  | .app h us [] => leanHead h us
  | .app h us (a :: as) => paren atom (seq (leanHead h us) (leanArgs (a :: as)))
  | .nat k => lit (toString k)
  | .arrow d c => paren atom (seqs [leanPut true d, lit " -> ", leanPut false c])
  | .mdata d t => seqs [lit ("[mdata " ++ quote d ++ " "), leanPut false t, lit "]"]
  | .other s => lit ("~O" ++ quote s)
  | .sized k t => seq (lit s!"~A{k}:") (leanPut true t)
  | .bounded b t => seqs [lit "~B", Text.put b, lit ":", leanPut true t]
  | .var i => lit s!"#{i}"
def leanArgs : List Ty.Lean → String → String
  | [] => fun s => s
  | a :: as => seqs [lit " ", leanPut true a, leanArgs as]
end

def atomStart (c : UInt8) : Bool := c == 40 || isDigit c || c == 35 || c == 126 || c == 91 || compStart c

def levels : Dec (List Nat) := fun b i => if at? b i ".{" then (do sym ".{"; sepBy nat "}") b i else .ok ([], i)

def leanArgsGo (g : Dec Ty.Lean) : Nat → List Ty.Lean → Dec (List Ty.Lean)
  | 0, acc => pure acc.reverse
  | k + 1, acc => do
    if atomStart (← peekByte) then leanArgsGo g k ((← g) :: acc) else pure acc.reverse

def leanGet : Nat → Nat → Dec Ty.Lean
  | 0, _ => Dec.fail "less nesting"
  | n + 1, 0 => do
    let t ← leanGet n 1
    if ← try? "->" then return .arrow t (← leanGet n 0) else return t
  | n + 1, 1 => do
    let c ← peekByte
    if compStart c && !isDigit c then
      let h ← getName
      let us ← levels
      return .app h us (← leanArgsGo (leanGet n 2) (← fuel) [])
    else leanGet n 2
  | n + 1, _ => do
    let c ← peekByte
    if c == 40 then do sym "("; let t ← leanGet n 0; sym ")"; return t
    if isDigit c then return .nat (← nat)
    if ← try? "#" then return .var (← nat)
    if ← try? "~A" then do let k ← nat; sym ":"; return .sized k (← leanGet n 2)
    if ← try? "~B" then do let b ← Text.get n; sym ":"; return .bounded b (← leanGet n 2)
    if ← try? "~O" then return .other (← str)
    if ← try? "[mdata" then do let d ← str; let t ← leanGet n 0; sym "]"; return .mdata d t
    if compStart c then return .app (← getName) (← levels) []
    Dec.fail "a Lean type"

def leanOf (atom : Bool) : Dec Ty.Lean := do leanGet (3 * (← fuel)) (if atom then 2 else 0)

instance : Text Ty.Lean := ⟨leanPut true, fun _ => leanOf true⟩

def keyPut (atom : Bool) : Ty.Key → String → String
  | .lean t => leanPut atom t
  | .tuple k => seq (lit "~T:") (keyPut true k)
  | .cell k => seq (lit "~cell:") (keyPut true k)
  | .fixed n e => seq (lit s!"~fixed{n}:") (keyPut true e)
  | .lb => lit "~lb"

def keyGet : Nat → Bool → Dec Ty.Key
  | 0, _ => Dec.fail "less nesting"
  | n + 1, atom => do
    if ← try? "~T:" then return .tuple (← keyGet n true)
    if ← try? "~cell:" then return .cell (← keyGet n true)
    if ← try? "~fixed" then do let k ← nat; sym ":"; return .fixed k (← keyGet n true)
    if ← try? "~lb" then return .lb
    return .lean (← leanOf atom)

def keyOf (atom : Bool) : Dec Ty.Key := do keyGet (← fuel) atom

instance : Text Ty.Key := ⟨keyPut true, fun _ => keyOf true⟩

derive_text Gear.Layout.Data LeanForm CAbi Order

def plcPut (p : Rec.Plc) : String → String := seqs [lit "(plc ", Text.put p.order, lit " ", Text.put p.planar, lit ")"]

def plcGet (n : Nat) : Dec Rec.Plc := do
  sym "("; sym "plc"
  let o : Order ← Text.get n
  let p : Bool ← Text.get n
  sym ")"
  match Gear.Codec.decode (Gear.Codec.encode (o, p)) with
  | some r => pure r
  | none => Dec.fail "a placement"

instance : Text Rec.Plc := ⟨plcPut, plcGet⟩

def slotPutWith {α : Type} (p : α → String → String) : Slot.Of α → String → String
  | .obj i => lit s!"o{i}"
  | .usize i => lit s!"u{i}"
  | .scalar w o t => seq (lit s!"s{w}+{o}:") (p t)

def slotGetWith {α : Type} (g : Dec α) : Dec (Slot.Of α) := fun b i =>
  let i := skip b i
  match byteAt b i with
  | 111 => (nat b (i + 1)).map fun (k, j) => (.obj k, j)
  | 117 => (nat b (i + 1)).map fun (k, j) => (.usize k, j)
  | 115 => (do let w ← nat; sym "+"; let o ← nat; sym ":"; return Slot.Of.scalar w o (← g)) b (i + 1)
  | _ => .error ⟨i, "a slot o<i>, u<i> or s<w>+<o>:<type>"⟩

instance {α : Type} [Text α] : Text (Slot.Of α) := ⟨slotPutWith Text.put, fun n => slotGetWith (Text.get n)⟩

def paramsPut : List Nat → String → String
  | [] => fun s => s
  | p :: ps => lit (" (params " ++ ", ".intercalate ((p :: ps).map toString) ++ ")")

mutual
def tyPut : Ty → String → String
  | .bool => lit "Bool" | .u8 => lit "UInt8" | .u16 => lit "UInt16" | .u32 => lit "UInt32" | .u64 => lit "UInt64"
  | .usize => lit "USize" | .f64 => lit "Float" | .f32 => lit "Float32" | .obj => lit "object" | .int => lit "Int" | .u128 => lit "UInt128"
  | .struct k r => seqs [lit "(struct ", keyPut true k, lit " ", recPut r, lit ")"]
  | .arr e => seqs [lit "(Array ", tyPut e, lit ")"]
  | .adt k => seqs [lit "(adt ", keyPut true k, lit ")"]
  | .sum k => seqs [lit "(sum ", keyPut true k, lit ")"]
def recPut : Rec.Of Ty → String → String
  | ⟨l, fs, p, ps⟩ => seqs [Text.put l, lit " ", plcPut p, lit " ", fieldsPut fs, paramsPut ps]
def fieldsPut : List (Slot.Of Ty × Ty) → String → String
  | [] => lit "[]"
  | f :: fs => seqs [lit "[", fieldPut f, fieldsRest fs, lit "]"]
def fieldsRest : List (Slot.Of Ty × Ty) → String → String
  | [] => fun s => s
  | f :: fs => seqs [lit ", ", fieldPut f, fieldsRest fs]
def fieldPut : Slot.Of Ty × Ty → String → String
  | (s, t) => seqs [lit "(", slotPut s, lit ", ", tyPut t, lit ")"]
def slotPut : Slot.Of Ty → String → String
  | .obj i => lit s!"o{i}"
  | .usize i => lit s!"u{i}"
  | .scalar w o t => seq (lit s!"s{w}+{o}:") (tyPut t)
end

def paramsGet : Dec (List Nat) := do
  if ← try? "(params" then sepBy nat ")" else pure []

def tyGet : Nat → Dec Ty
  | 0 => Dec.fail "less nesting"
  | n + 1 => do
    let (p, c) ← head
    match p, c with
    | false, "Bool" => pure .bool | false, "UInt8" => pure .u8 | false, "UInt16" => pure .u16 | false, "UInt32" => pure .u32
    | false, "UInt64" => pure .u64 | false, "USize" => pure .usize | false, "Float" => pure .f64 | false, "Float32" => pure .f32
    | false, "object" => pure .obj | false, "Int" => pure .int | false, "UInt128" => pure .u128
    | true, "struct" => do
      let k ← keyOf true
      let l ← Text.get n
      let pl ← plcGet n
      let fs ← getList (getPair (slotGetWith (tyGet n)) (tyGet n))
      let ps ← paramsGet
      close
      pure (.struct k ⟨l, fs, pl, ps⟩)
    | true, "Array" => do let e ← tyGet n; close; pure (.arr e)
    | true, "adt" => do let k ← keyOf true; close; pure (.adt k)
    | true, "sum" => do let k ← keyOf true; close; pure (.sum k)
    | _, _ => Dec.fail "a layout"

instance : Text Ty := ⟨tyPut, fun _ => do tyGet (← fuel)⟩

instance : Text Rec := ⟨recPut, fun _ => do
  let n ← fuel
  let l ← Text.get n
  let pl ← plcGet n
  let fs ← getList (getPair (slotGetWith (tyGet n)) (tyGet n))
  let ps ← paramsGet
  pure ⟨l, fs, pl, ps⟩⟩

derive_text SVal

derive_text Lit AdtInfo CArg CRet

derive_text Place.LTy

derive_text AOp Boundary.Site Conversion.Edge Conversion.Op Conversion.End Conversion

derive_text Src Place.LField Place.LData Place.ObjectFacts Place.Facts

def tlPut (t : Place.TL) : String → String :=
  let extra := [opt "ty" (text t.ty) (text (Place.LTy.ofLay t.lay)), opt "facts" (text t.facts) (text ({} : Place.Facts)),
    opt "hint" (text t.hint) (text (none : Option Ty)), opt "inferred" (text t.inferred.isSome) (text false)]
  seqs [leanPut false t.key, lit " @", tyPut t.lay, if extra.all Option.isNone then fun s => s else seq (lit " ") (fields extra)]

def tlGet (n : Nat) : Dec Place.TL := do
  let key ← leanOf false
  sym "@"
  let lay ← Text.get n
  if !(← peek "{") then return { ty := .ofLay lay, lay, key }
  sym "{"
  let (ty, f) ← fieldOpt true "ty" (Text.get n)
  let (facts, f) ← fieldOpt f "facts" (Text.get n)
  let (hint, f) ← fieldOpt f "hint" (Text.get n)
  let (inferred, _) ← fieldOpt f "inferred" (Text.get n)
  sym "}"
  let facts : Place.Facts := facts.getD {}
  if facts.object.isSome && lay != .obj then Dec.fail "object layout for object facts"
  let annotation ← match hint.getD none, inferred.getD false with
    | some h, true => pure (Place.Hint.inferred h)
    | some h, false => pure (.stated h)
    | none, true => Dec.fail "inferred annotation without a hint"
    | none, false => pure .absent
  return { ty := ty.getD (.ofLay lay), lay, facts, annotation, key }

instance : Text Place.TL := ⟨tlPut, tlGet⟩

derive_text Ty.Data

def varPut (x : Var) : String → String := lit s!"x_{x}"

def varGet : Dec Var := do sym "x_"; nat

def operandPut (a : Operand) : String → String :=
  seq (varPut a.var) (match a.cast with
    | some t => seq (lit "!") (Text.put t)
    | none => fun s => s)

def operandGet (n : Nat) : Dec Operand := do
  let x ← varGet
  if (← fun b i => .ok (byteAt b i == 33, i)) then do sym "!"; return { var := x, cast := some (← Text.get n) }
  return { var := x }

instance : Text Operand := ⟨operandPut, operandGet⟩

derive_text ExtKind Mode ExtParam CatLeaf ExtFn ArithOp LateOp FuseOp LbOp DropWin DropOp CatOp Cont ExclW ExclOp FlatSig CloTarget CloOp HplOp WideOp Conv.Mode Conv Expr JpSrc JpContract Code

derive_text Made.Fusion Made

derive_text Baked.Ref Baked.Obj Baked

derive_text Decl.WriteAuthority Decl.WriteOp Decl.Write

derive_text Decl.Global Decl.BodyFacts Decl.JoinDriver Decl.ParDriver Decl.SlotPlan Decl.Facts

derive_text ShapeFact CbLib Callback DropField DropCtor DropTy TypeRow HeadSlot HeadCtor HeadInd TypeHead

structure Line where
  depth : Nat
  text : String

def render (ls : List Line) : String := String.join (ls.map fun l => "".pushn ' ' (2 * l.depth) ++ l.text ++ "\n")

def operands (xs : List Operand) : String := String.join (xs.map fun a => " " ++ text a)

def param (p : Var × Place.TL) : String := s!"x_{p.1} : {text p.2}"

mutual
def codeLines (d : Nat) : Code → List Line
  | .let x t ct e k => ⟨d, s!"let {if ct then "cast " else ""}{param (x, t)} := {text e}"⟩ :: codeLines d k
  | .jp j ps jc b k =>
    ⟨d, s!"jp j_{j} ({", ".intercalate (ps.map param)}){if text jc == text ({} : JpContract) then "" else " " ++ text jc} :="⟩ ::
      (codeLines (d + 1) b ++ codeLines d k)
  | .jmp j xs => [⟨d, s!"jmp j_{j}{operands xs}"⟩]
  | .cases x alts dflt => ⟨d, s!"cases {text x}"⟩ :: (altLines d alts ++ dfltLines d dflt)
  | .ret x => [⟨d, s!"ret {text x}"⟩]
  | .unreachable => [⟨d, "unreachable"⟩]
  | .inc x n k => ⟨d, s!"inc x_{x}{if n == 1 then "" else s!" {n}"}"⟩ :: codeLines d k
  | .dec x k => ⟨d, s!"dec x_{x}"⟩ :: codeLines d k
def altLines (d : Nat) : List (Nat × Code) → List Line
  | [] => []
  | (n, a) :: as => ⟨d, s!"| {n} =>"⟩ :: (codeLines (d + 1) a ++ altLines d as)
def dfltLines (d : Nat) : Option Code → List Line
  | none => []
  | some a => ⟨d, "| _ =>"⟩ :: codeLines (d + 1) a
end

structure Ln where
  no : Nat
  depth : Nat
  text : ByteArray

abbrev P := Except String

def Ln.run {α : Type} (l : Ln) (g : Dec α) : P α :=
  match (do let x ← g; ws; pure x) l.text 0 with
  | .ok (x, j) => if j ≥ l.text.size then .ok x else .error s!"line {l.no}: {Err.render l.text ⟨j, "the end of the line"⟩}"
  | .error e => .error s!"line {l.no}: {e.render l.text}"

def Ln.is (l : Ln) (w : String) : Bool := at? l.text 0 w

def lines (s : String) : P (Array Ln) :=
  (s.splitOn "\n").zipIdx.foldlM (init := #[]) fun acc (t, i) => do
    let b := t.toUTF8
    let k := span (· == 32) b 0
    if k ≥ b.size || at? b k "--" then return acc
    if k % 2 == 1 then throw s!"line {i + 1}: indentation is not a multiple of two spaces"
    return acc.push { no := i + 1, depth := k / 2, text := b.extract k b.size }

def paramGet : Dec (Var × Place.TL) := do
  let x ← varGet
  sym ":"
  return (x, ← val)

def joinGet : Dec JoinId := do sym "j_"; nat

def operandsGo : Nat → List Operand → Dec (List Operand)
  | 0, acc => pure acc.reverse
  | k + 1, acc => do if ← peek "x_" then operandsGo k ((← val) :: acc) else pure acc.reverse

def letGet : Dec (Var × Place.TL × Bool × Expr) := do
  sym "let"
  let ct ← try? "cast "
  let (x, t) ← paramGet
  sym ":="
  return (x, t, ct, ← val)

def jpGet : Dec (JoinId × List (Var × Place.TL) × JpContract) := do
  sym "jp"
  let j ← joinGet
  sym "("
  let ps ← sepBy paramGet ")"
  let jc ← if ← peek "{" then val else pure {}
  sym ":="
  return (j, ps, jc)

def incGet : Dec (Var × Nat) := do
  sym "inc"
  let x ← varGet
  if ← atEnd then return (x, 1) else return (x, ← nat)

mutual
def codeAt : Nat → Array Ln → Nat → Nat → P (Code × Nat)
  | 0, _, _, i => .error s!"line {i}: nesting too deep"
  | n + 1, ls, d, i => do
    let some l := ls[i]? | throw s!"end of text: expected code at indentation {d}"
    if l.depth != d then throw s!"line {l.no}: expected code at indentation {d}, found indentation {l.depth}"
    if l.is "let " then
      let (x, t, ct, e) ← l.run letGet
      let (k, j) ← codeAt n ls d (i + 1)
      return (.let x t ct e k, j)
    if l.is "jp " then
      let (j, ps, jc) ← l.run jpGet
      let (b, i1) ← codeAt n ls (d + 1) (i + 1)
      let (k, i2) ← codeAt n ls d i1
      return (.jp j ps jc b k, i2)
    if l.is "jmp " then
      let (j, xs) ← l.run do sym "jmp"; let j ← joinGet; pure (j, ← operandsGo (← fuel) [])
      return (.jmp j xs, i + 1)
    if l.is "cases " then
      let x ← l.run do sym "cases"; val
      let (alts, dflt, j) ← altsAt n ls d (i + 1) []
      return (.cases x alts dflt, j)
    if l.is "ret " then return (.ret (← l.run do sym "ret"; val), i + 1)
    if l.is "unreachable" then do l.run (sym "unreachable"); return (.unreachable, i + 1)
    if l.is "inc " then
      let (x, c) ← l.run incGet
      let (k, j) ← codeAt n ls d (i + 1)
      return (.inc x c k, j)
    if l.is "dec " then
      let x ← l.run do sym "dec"; varGet
      let (k, j) ← codeAt n ls d (i + 1)
      return (.dec x k, j)
    throw s!"line {l.no}: expected let, jp, jmp, cases, ret, unreachable, inc or dec"
def altsAt : Nat → Array Ln → Nat → Nat → List (Nat × Code) → P (List (Nat × Code) × Option Code × Nat)
  | 0, _, _, i, _ => .error s!"line {i}: nesting too deep"
  | n + 1, ls, d, i, acc => do
    match ls[i]? with
    | some l =>
      if l.depth != d || !l.is "| " then return (acc.reverse, none, i)
      if l.is "| _ =>" then
        l.run do sym "|"; sym "_"; sym "=>"
        let (a, j) ← codeAt n ls (d + 1) (i + 1)
        return (acc.reverse, some a, j)
      let k ← l.run do sym "|"; let k ← nat; sym "=>"; pure k
      let (a, j) ← codeAt n ls (d + 1) (i + 1)
      altsAt n ls d j ((k, a) :: acc)
    | none => return (acc.reverse, none, i)
end

structure Fld (σ : Type) where
  name : String
  put : σ → String
  get : σ → Dec σ

def Fld.of {σ α : Type} (name : String) (put : α → String → String) (get : Dec α) (view : σ → α) (set : σ → α → σ) : Fld σ :=
  ⟨name, fun s => put (view s) "", fun s => do return set s (← get)⟩

def Fld.txt {σ α : Type} [Text α] (name : String) (view : σ → α) (set : σ → α → σ) : Fld σ := Fld.of name Text.put val view set

def vars : (List Var → String → String) × Dec (List Var) := (putList varPut, getList varGet)

def varPairs (α : Type) [Text α] : (List (Var × α) → String → String) × Dec (List (Var × α)) :=
  (putList (putPair varPut Text.put), getList (getPair varGet val))

def Fld.vs {σ : Type} (name : String) (view : σ → List Var) (set : σ → List Var → σ) : Fld σ := Fld.of name vars.1 vars.2 view set

def Fld.vp {σ α : Type} [Text α] (name : String) (view : σ → List (Var × α)) (set : σ → List (Var × α) → σ) : Fld σ :=
  Fld.of name (varPairs α).1 (varPairs α).2 view set

def fieldLines {σ : Type} (fs : List (Fld σ)) (d : Nat) (x base : σ) : List Line :=
  fs.filterMap fun f => let v := f.put x; if v == f.put base then none else some ⟨d, f.name ++ " := " ++ v⟩

def fieldsAt {σ : Type} (ls : Array Ln) (d : Nat) : List (Fld σ) → Nat → σ → P (σ × Nat)
  | [], i, s => pure (s, i)
  | f :: fs, i, s => do
    match ls[i]? with
    | some l =>
      if l.depth == d && l.is (f.name ++ " := ") then
        let s ← l.run do sym f.name; sym ":="; f.get s
        fieldsAt ls d fs (i + 1) s
      else fieldsAt ls d fs i s
    | none => pure (s, i)

def formalField {α : Type} (name : String) (put : List α → String → String) (get : Dec (List α))
    (view : Decl → List α) (varOf : α → Var) (set : Decl.Param → α → Decl.Param) : Fld Decl where
  name
  put d := put (view d) ""
  get d := do
    let values ← get
    let mut formals := d.formals
    let mut seen := []
    for v in values do
      if seen.contains (varOf v) then Dec.fail s!"one entry per parameter in {name}"
      seen := varOf v :: seen
      let some i := formals.findIdx? (·.x == varOf v) | Dec.fail s!"a parameter in {name}"
      formals := formals.modify i (set · v)
    return { d with formals }

private def writeField : Fld Decl where
  name := "writes"
  put d := (varPairs Decl.Write).1 d.writes.rows ""
  get d := do
    let some writes := Decl.Writes.ofRows? (← (varPairs Decl.Write).2) | Dec.fail "one write per operation"
    return { d with writes }

private def releaseField : Fld Decl where
  name := "frees"
  put d := vars.1 d.frees ""
  get d := do
    let some releases := Decl.Releases.ofRows? ((← vars.2).map (·, none)) | Dec.fail "one entry per binder in frees"
    return { d with releases }

private def spineField : Fld Decl where
  name := "freesSp"
  put d := (varPairs Decl.ReleaseSpine).1 (d.releases.rows.filterMap fun (x, sp) => sp.map (x, ·)) ""
  get d := do
    let mut releases := d.releases
    for (x, sp) in ← (varPairs Decl.ReleaseSpine).2 do
      unless releases.isExclusive x && (releases.spine? x).isNone do Dec.fail "one spine per exclusive release in frees"
      releases := releases.addExclusive x (some sp)
    return { d with releases }

def beforeShapes : List (Fld Decl) :=
  [.txt "tvars" (·.tvars) ({ · with tvars := · }), formalField "borrowed" vars.1 vars.2 (·.borrowed) id (fun p _ => { p with borrowed := true }),
   formalField "lent" vars.1 vars.2 (·.lent) id (fun p _ => { p with lent := true }), .txt "retHead" (·.retHead) ({ · with retHead := · }),
   formalField "pmodes" (varPairs Mode).1 (varPairs Mode).2 (·.pmodes) Prod.fst (fun p v => { p with mode := some v.2 }), .txt "rmode" (·.rmode) ({ · with rmode := · }),
   .txt "noAlloc" (·.noAlloc) ({ · with noAlloc := · }), .txt "nonblocking" (·.nonblocking) ({ · with nonblocking := · }),
   .txt "cold" (·.cold) ({ · with cold := · }), .txt "fused" (·.fused) ({ · with fused := · }),
   .txt "mapLoop" (·.mapLoop) ({ · with mapLoop := · }), .txt "internal" (·.internal) ({ · with internal := · }),
   .txt "cinline" (·.cinline) ({ · with cinline := · }), .txt "ccold" (·.ccold) ({ · with ccold := · }),
   .txt "entry" (·.entry) ({ · with entry := · }), .txt "once" (·.once) ({ · with once := · }),
   .txt "baked" (·.baked) ({ · with baked := · }), .txt "global" (·.global) ({ · with global := · }),
   writeField, releaseField,
   .vs "resets" (·.resets) ({ · with resets := · }), spineField,
   formalField "assumed" vars.1 vars.2 (·.assumed) id (fun p _ => { p with assumed := true }),
   formalField "acomps" (varPairs (List Bool)).1 (varPairs (List Bool)).2 (·.acomps) Prod.fst (fun p v => { p with acomps := some v.2 }),
   .txt "xrmode" (·.xrmode) ({ · with xrmode := · })]

def afterShapes : List (Fld Decl) :=
  [formalField "bounds" (varPairs Nat).1 (varPairs Nat).2 (·.bounds) Prod.fst (fun p v => { p with bound := some v.2 }), .txt "voids" (·.voids) ({ · with voids := · }),
   formalField "uncopyable" vars.1 vars.2 (·.uncopyable) id (fun p _ => { p with uncopyable := true }), .txt "made" (·.made) ({ · with made := · }),
   .txt "facts" (·.facts) ({ · with facts := · })]

def declBase (name : Lean.Name) (params : List (Var × Place.TL)) (ret : Place.TL) (body : Code) : Decl := { name, formals := params.map Decl.Param.plain, ret, body }

def declFields : List (Fld Decl) :=
  beforeShapes ++ [.vp "shapes" (·.shapes) ({ · with shapes := · })] ++ afterShapes

def declLines (d : Decl) : List Line :=
  ⟨0, s!"def {text d.name}{String.join (d.params.map fun p => s!" ({param p})")} : {text d.ret}"⟩ ::
    (fieldLines declFields 1 d (declBase d.name d.params d.ret d.body) ++ codeLines 1 d.body)

def headGet : Dec (Lean.Name × List (Var × Place.TL) × Place.TL) := do
  sym "def"
  let name ← getName
  let ps ← (fun b i => do
    let rec go : Nat → List (Var × Place.TL) → Dec (List (Var × Place.TL))
      | 0, acc => pure acc.reverse
      | k + 1, acc => do if ← try? "(" then do let p ← paramGet; sym ")"; go k (p :: acc) else pure acc.reverse
    go (b.size - i + 1) [] b i)
  sym ":"
  return (name, ps, ← val)

private abbrev ObjectRows := Std.HashMap Var Place.ObjectFacts

private def mergeObject (x : Var) (a b : Place.ObjectFacts) : P Place.ObjectFacts := do
  if a.objs.any (fun n => b.objs.any (· != n)) || a.dropKey.any (fun k => b.dropKey.any (· != k)) then
    throw s!"conflicting object facts for x_{x}"
  return (Place.ObjectFacts.of (a.objs <|> b.objs) (a.dropKey <|> b.dropKey)).getD a

private def shapeRow : Dec (Sum ShapeFact Place.ObjectFacts) := do
  if ← try? "(anyCtor" then
    let n ← nat
    close
    return .inr (.slots n none)
  if ← try? "(dropTy" then
    let k ← val
    close
    return .inr (.dropTy k)
  return .inl (← val)

private def shapesAt (ls : Array Ln) (i : Nat) : P (List (Var × ShapeFact) × ObjectRows × Nat) := do
  let some l := ls[i]? | return ([], {}, i)
  unless l.depth == 1 && l.is "shapes := " do return ([], {}, i)
  let rows ← l.run do sym "shapes"; sym ":="; getList (getPair varGet shapeRow)
  let mut shapes := #[]
  let mut objects : ObjectRows := {}
  for (x, row) in rows do
    match row with
    | .inl f => shapes := shapes.push (x, f)
    | .inr o =>
      let o ← match objects[x]? with
        | some old => mergeObject x old o
        | none => pure o
      objects := objects.insert x o
  return (shapes.toList, objects, i + 1)

private def attachObjects (rows : ObjectRows) (d : Decl) : P Decl := do
  if rows.isEmpty then return d
  let bind (x : Var) (t : Place.TL) : StateT ObjectRows P Place.TL := do
    let some o := (← get)[x]? | return t
    unless t.lay == .obj do throw s!"object facts for x_{x} with layout {t.lay.show}"
    modify (·.erase x)
    let o ← match t.facts.object with
      | some old => liftM (mergeObject x old o)
      | none => pure o
    return t.withObject (some o)
  let (formals, rows) ← (d.formals.mapM fun (p : Decl.Param) => do return { p with tl := ← bind p.x p.tl }).run rows
  let (body, rows) ← (d.body.mapVarsM { bind := fun _ x t => do return (x, ← bind x t) }).run rows
  if let (x, _) :: _ := rows.toList then throw s!"object facts for unbound x_{x}"
  return { d with formals, body }

def declAt (ls : Array Ln) (i : Nat) : P (Decl × Nat) := do
  let some l := ls[i]? | throw "end of text: expected def"
  unless l.depth == 0 && l.is "def " do throw s!"line {l.no}: expected def at indentation 0"
  let (name, params, ret) ← l.run headGet
  let (d, j) ← fieldsAt ls 1 beforeShapes (i + 1) (declBase name params ret .unreachable)
  let (shapes, rows, j) ← shapesAt ls j
  let (d, j) ← fieldsAt ls 1 afterShapes j d
  let (body, j) ← codeAt (2 * ls.size + 2) ls 1 j
  return (← attachObjects rows { d with body, shapes }, j)

structure Sec (σ : Type) where
  lines : σ → σ → List Line
  get : Array Ln → Nat → σ → P (σ × Nat)

def itemsAt {α : Type} [Text α] (ls : Array Ln) : Nat → Nat → List α → P (List α × Nat)
  | 0, i, acc => pure (acc.reverse, i)
  | k + 1, i, acc => do
    match ls[i]? with
    | some l => if l.depth == 1 then itemsAt ls k (i + 1) ((← l.run val) :: acc) else pure (acc.reverse, i)
    | none => pure (acc.reverse, i)

def Sec.list {σ α : Type} [Text α] (name : String) (view : σ → List α) (set : σ → List α → σ) : Sec σ where
  lines x _ := if (view x).isEmpty then [] else ⟨0, name⟩ :: (view x).map fun a => ⟨1, text a⟩
  get ls i s := do
    match ls[i]? with
    | some l =>
      if l.depth == 0 && l.text.data == name.toUTF8.data then
        let (xs, j) ← itemsAt ls ls.size (i + 1) []
        return (set s xs, j)
      else return (s, i)
    | none => return (s, i)

def Sec.fld {σ : Type} (f : Fld σ) : Sec σ where
  lines x base := fieldLines [f] 0 x base
  get ls i s := fieldsAt ls 0 [f] i s

def progSecs : List (Sec ProgramData) :=
  [.fld (.txt "entry?" (·.entry?) ({ · with entry? := · })), .list "exts" (·.exts) ({ · with exts := · }),
   .list "flats" (·.flats) ({ · with flats := · }), .list "adts" (·.adts) ({ · with adts := · }),
   .list "cstructs" (·.cstructs) ({ · with cstructs := · }), .list "callbacks" (·.callbacks) ({ · with callbacks := · }),
   .list "unboxed" (·.unboxed) ({ · with unboxed := · }), .list "taken" (·.taken) ({ · with taken := · }),
   .list "extAs" (·.extAs) ({ · with extAs := · }), .list "drops" (·.drops) ({ · with drops := · }),
   .list "ldata" (·.ldata) ({ · with ldata := · }), .list "types" (·.types) ({ · with types := · }),
   .list "heads" (·.heads) ({ · with heads := · }), .list "keyData" (·.keyData) ({ · with keyData := · }),
   .list "casts" (·.casts) ({ · with casts := · }), .list "generated" (·.generated) ({ · with generated := · }),
   .list "libraryRoots" (·.libraryRoots) ({ · with libraryRoots := · })]

def progLines (p : Program) : List Line :=
  progSecs.flatMap (·.lines p.toProgramData { decls := [] }) ++ p.decls.flatMap declLines

def secsAt {σ : Type} (ls : Array Ln) : List (Sec σ) → Nat → σ → P (σ × Nat)
  | [], i, s => pure (s, i)
  | c :: cs, i, s => do let (s, i) ← c.get ls i s; secsAt ls cs i s

def declsAt (ls : Array Ln) : Nat → Nat → List Decl → P (List Decl)
  | 0, _, acc => pure acc.reverse
  | k + 1, i, acc => if i ≥ ls.size then pure acc.reverse else do
    let (d, j) ← declAt ls i
    declsAt ls k j (d :: acc)

def declText (d : Decl) : String := render (declLines d)

def programText (p : Program) : String := render (progLines p)

def declOf (s : String) : P Decl := do
  let ls ← lines s
  let (d, j) ← declAt ls 0
  if let some l := ls[j]? then throw s!"line {l.no}: text after the function"
  return d

def programOf (s : String) : P Program := do
  let ls ← lines s
  let (p, i) ← secsAt ls progSecs 0 { decls := [] }
  Program.ofData { p with decls := ← declsAt ls ls.size i [] }

def same {α : Type} [Gear.Codec.Codec α] (a b : α) : Bool := (Gear.Codec.encode a).data == (Gear.Codec.encode b).data

def declRoundTrip (d : Decl) : Option String :=
  match declOf (declText d) with
  | .ok d' => if same d d' then none else some s!"{d.name}: the parsed text differs from the function:\n{declText d'}"
  | .error e => some s!"{d.name}: {e}"

def programRoundTrip (p : Program) : Option String :=
  match programOf (programText p) with
  | .ok p' => if same p p' then none else some "the parsed program differs from the program"
  | .error e => some e

end Hpl.IRText

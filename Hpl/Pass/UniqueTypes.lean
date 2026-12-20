module

public import Hpl.Pass.RCDefs
public import Hpl.Base.Diag
public import Std.Data.TreeMap.Basic
public import Std.Data.TreeSet.Basic

public section

set_option autoImplicit false

namespace Hpl.Unique

open Std

abbrev VarSet := HashSet Var
abbrev LiveSet := TreeSet Var

inductive OriginId where
  | call | global | alias | join | field | param | retained | oobPath | captured | elem | closure
  deriving Inhabited, DecidableEq, Repr

def OriginId.text : OriginId → String
  | .call => "call"
  | .global => "global"
  | .alias => "alias"
  | .join => "join"
  | .field => "field"
  | .param => "param"
  | .retained => "retained"
  | .oobPath => "oob-path"
  | .captured => "captured"
  | .elem => "elem"
  | .closure => "closure"

private def visibleName (name : Option Lean.Name) : Option String := do
  let n ← name
  guard (!n.isAnonymous)
  let value := n.toString
  guard (!value.startsWith "_")
  return value

inductive Reason where
  | text (s : String)
  | name (n : Lean.Name)
  | number (n : Nat)
  | binder (x : Var) (name : Option Lean.Name)
  | source (name : Option Lean.Name)
  | site (fn : Lean.Name) (node : Nat)
  | append (left right : Reason)
  deriving Inhabited, DecidableEq

instance : Append Reason := ⟨Reason.append⟩
instance : Coe String Reason := ⟨Reason.text⟩
instance : Coe Lean.Name Reason := ⟨Reason.name⟩
instance : Coe Nat Reason := ⟨Reason.number⟩

scoped syntax:max "reason!" interpolatedStr(term) : term
macro_rules
  | `(reason! $s) => do s.expandInterpolatedStr (← `(Reason)) (← `(id (α := Reason)))

def Reason.write (out : String) : Reason → String
  | .text s => out ++ s
  | .name n => out ++ n.toString
  | .number n => out ++ toString n
  | .binder x n => match visibleName n with
    | some s => out ++ s
    | none => out ++ "x_" ++ toString x
  | .source n => out ++ (visibleName n).getD ""
  | .site fn node => out ++ fn.toString ++ "@" ++ toString node
  | .append a b => b.write (a.write out)

instance : ToString Reason := ⟨Reason.write ""⟩

def Reason.same (a b : Reason) : Bool := decide (a = b) || toString a == toString b

structure Origin where
  id : OriginId
  node : Nat
  what : Reason
  ref : Reason := ""
  arg : Reason := ""
  deriving Inhabited, DecidableEq

def Origin.same (a b : Origin) : Bool :=
  a.node == b.node && a.id == b.id && a.what.same b.what && a.ref.same b.ref && a.arg.same b.arg

abbrev Spine := List (Nat × List Nat)

def objectSpine? (data : Ty.Datas) (key : Ty.Lean) : Option Spine := do
  let cs ← data.ctors? key
  let r := cs.zipIdx.filterMap fun (fs, i) =>
    let objs := fs.filterMap fun (s, k) => match s with | .obj j => some (j, k) | _ => none
    if objs.isEmpty then none else some (i, objs.filterMap fun (j, k) => if k.spine? == key.spine? then some j else none)
  return if r.any (!·.2.isEmpty) && r.all (·.2.all (· < 64)) then r else []

def reuseMode (data : Ty.Datas) (t : Place.TL) : Mode :=
  let spine := if t.lay == .obj then (objectSpine? data t.key).filter (!·.isEmpty) else none
  { unique := true, spine := spine.toList }

inductive St where
  | uniq (sp : Option Spine) (fs : List (Nat × St))
  | pend (parent : Var) (i : Nat) (sp : Option Spine) (fs : List (Nat × St)) (o : Origin)
  | sh (o : Origin)
  deriving Inhabited



def spineSt (rec : Spine) : St := .uniq (some rec) []

def recSlot (rec : Spine) (c : Option Nat) (i : Nat) : Bool :=
  match c with
  | some c => ((rec.lookup c).getD []).contains i
  | none => !rec.isEmpty && rec.all (·.2.contains i)

mutual
def spineOk (rec : List (Nat × List Nat)) : St → Bool
  | .uniq sp fs =>
    let slots := rec.flatMap (·.2)
    match sp with
    | some [] => true
    | some r => let ok := spineOkL rec fs; r == rec && slots.all fun i => (ok.lookup i).all id
    | none => let ok := spineOkL rec fs; slots.all fun i => (ok.lookup i).any id
  | .pend .. | .sh _ => false
def spineOkL (rec : List (Nat × List Nat)) : List (Nat × St) → List (Nat × Bool)
  | [] => []
  | (i, s) :: r => (i, spineOk rec s) :: spineOkL rec r
end

inductive Obs where
  | tgt (result : Var) | dec | res | excl
  deriving BEq, Hashable

inductive Seen where
  | uniq (sp : Option Spine)
  | shared
  | both
  deriving Inhabited, BEq

def Seen.join : Seen → Seen → Seen
  | .uniq a, .uniq b => .uniq (if a == b then a else none)
  | .shared, .shared => .shared
  | _, _ => .both

structure Fact where
  fn : Lean.Name
  node : Nat
  var : Nat
  st : String
  name : String := ""
  kind : String := ""
  why : String := ""
  origin : Option OriginId := none
  originNode : Nat := 0
  deriving Inhabited

abbrev Retains := HashMap Lean.Name (List Bool)

structure Rules where
  liveAfter : Bool := true
  retains : Bool := true
  projShared : Bool := true
  joinCut : Bool := true
  ensures : Bool := true
  deriving Hashable

structure Base where
  p : Program
  d : Decl
  borrowed : VarSet := .ofList d.borrowed
  rc : RC.Ctx
  declOf : HashMap Lean.Name Decl := {}
  extOf : HashMap Lean.Name ExtFn := {}
  liveAt : HashMap Nat LiveSet := {}
  jparams : HashMap JoinId (List (Var × Place.TL)) := {}
  jborrow : HashMap JoinId (List Bool) := {}
  lends : HashMap Var (List Var) := {}
  jlive : HashMap JoinId VarSet := {}
  jbody : HashMap JoinId (Code × Nat) := {}
  names : HashMap Var Lean.Name := {}
  keys : HashMap Var Ty.Lean := {}

class Scoped (C : Type) where
  base : C → Base
  mapBase : (Base → Base) → C → C

structure Walk.S (σ : Type) where
  st : HashMap Var σ := {}
  calls : Array (Lean.Name × Nat × σ) := #[]
  rets : Array σ := #[]
  diags : Array Diag := #[]

class Holds (S : Type) (σ : outParam Type) where
  toS : S → Walk.S σ
  mapS : (Walk.S σ → Walk.S σ) → S → S

abbrev Walk.Jumps (σ : Type) := Array (Nat × HashMap Var σ)

abbrev Walk.M (C S σ : Type) := ReaderT C (StateT S (StateM (HashMap JoinId (Walk.Jumps σ))))

def Walk.M.exec {C S σ α : Type} (m : Walk.M C S σ α) (c : C) (s : S) : α × S := ((m c).run s).run' {}

structure Ctx extends Base where
  userBorrow : List Var
  retains : Retains
  tagged : VarSet := {}
  data : Ty.Datas := {}
  shaped : Thunk (HashSet Ty.Key) := Ty.leanShaped p.adtMap
  shares : Thunk Ty.Shares := Ty.Shares.of p.adts
  inferWidth : Option Nat := none
  inferP : HashMap Lean.Name (List (Option St)) := {}
  inferR : HashMap Lean.Name (Option St) := {}
  nbRoot : HashMap Lean.Name Lean.Name := {}
  wantFacts : Bool := true
  word : Nat := 64
  tags : HashMap Var Nat := {}

instance : Scoped Ctx := ⟨Ctx.toBase, fun f c => { c with toBase := f c.toBase }⟩

def Ctx.decl? (c : Ctx) (g : Lean.Name) : Option Decl := c.declOf[g]?

inductive Failure where
  | argument (callee : Lean.Name) (index : Nat) (binding : Option Var) (cause : Diag)
  | result (callee : Lean.Name)

structure S extends Walk.S St where
  notes : Array Diag := #[]
  facts : Array Fact := #[]
  seen : HashMap (Obs × Var) Seen := {}
  failures : Array Failure := #[]
  offers : Array (Var × Lean.Name × Nat) := #[]

instance : Holds S St := ⟨S.toS, fun f s => { s with toS := f s.toS }⟩


abbrev M := Walk.M Ctx S St

def namesOf (d : Decl) : HashMap Var Lean.Name := d.names.foldr (fun (x, n) m => m.insert x n) {}

def Base.name? (c : Base) (x : Var) : Option Lean.Name := if c.names.isEmpty then c.d.names.lookup x else c.names[x]?

section
variable {C S σ : Type} [Scoped C] [Holds S σ]

def nm (c : C) (x : Var) : Reason := .binder x ((Scoped.base c).name? x)

def site (c : C) (n : Nat) : Reason := .site (Scoped.base c).d.name n

def tracked (c : C) (x : Var) : Bool := (Scoped.base c).rc.objs.contains x

def srcName (c : C) (x : Var) : Option String :=
  visibleName ((Scoped.base c).name? x)

def setSt (x : Var) (v : σ) : Walk.M C S σ Unit := modify (Holds.mapS fun s => { s with st := s.st.insert x v })

end

def org (id : OriginId) (node : Nat) (what : Reason) : Origin := { id, node, what }

def cutAt (o : Origin) : List Nat → List (Nat × St) → List (Nat × St)
  | [], fs => fs
  | i :: is, fs =>
    let set (s : St) := if fs.any (·.1 == i) then fs.map fun (j, f) => if j == i then (j, s) else (j, f) else fs ++ [(i, s)]
    match is, fs.lookup i with
    | _ :: _, some (.uniq sp gs) => set (.uniq sp (cutAt o is gs))
    | _, _ => set (.sh o)

def path (cs : List Bool) : List (List Nat × Bool) :=
  match cs with
  | [] => []
  | [b] => [([], b)]
  | [a, b] => [([0], a), ([1], b)]
  | a :: rest => ([0], a) :: (path rest).map fun (p, b) => (1 :: p, b)

def at? (s : St) : List Nat → Option St
  | [] => some s
  | i :: is => match s with
    | .uniq _ fs => (fs.lookup i).bind (at? · is)
    | _ => none

def demands (m : Mode) : Bool := m.unique || m.comps.any id || !m.fields.isEmpty

def flatComps (cs : List Bool) : Bool := cs.length == 2 && cs.any id

def isStruct : Ty → Bool
  | .struct .. => true
  | _ => false

structure ModeCx where
  adts : List AdtInfo
  keys : Ty.Datas
  components : Place.ParamComponents
  inferable : Lean.Name → Bool
  entryInferable : Lean.Name → Bool
  exported : Lean.Name → Bool
  projs : Decl → Var → List Nat
  rneed : HashMap Lean.Name (List Nat)
  tps : HashSet (Lean.Name × Var)
  wfs : Lean.Name → Var → List Nat := fun _ _ => []
  xfs : Lean.Name → Var → List Nat := fun _ _ => []

structure Inferred where
  fn : Lean.Name
  params : List (Nat × Option String)
  ret : Option String
  deriving Inhabited

structure Result where
  diags : List Diag
  notes : List Diag
  inferred : List Inferred
  facts : List Fact
  nb : List (Lean.Name × Lean.Name) := []
  na : List (Lean.Name × Lean.Name) := []
  naBig : List Diag := []
  deriving Inhabited

end Hpl.Unique

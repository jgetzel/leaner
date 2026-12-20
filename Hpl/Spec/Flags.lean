module

public import Gear.Spell
public import Lean.Data.Json.FromToJson.Basic
import Gear.Spell.Derive

public section

namespace Hpl

inductive Knob where
  | acc | accEarly | accLate | argproj | borrow | callpat | cellstruct | clone | consteval | cse | csimplogical
  | dead | drop | eagerReuse | elems | extract | fixed | flatclo | floatin | fold | fuse | guard | gword | hoist | imply
  | inferUnique | inline | inout | int | intrange | jpBorrow | jpctr | jpfields | keepFields | kjp
  | late | lb | libcall | loopconv | namerules | narrow | native | nest | nesthoist | «open» | par | paramReset | pool
  | projBorrow | projUniq | range | rebox | recfield | refcell | restrict | reuse | revprefix | rtlib
  | sink | slice | slot | slotmove | smallwords | soa | stagger | strarr | stride | strlist | strrun | sum
  | sumprod | take | trmc | tuple | unique | unshare | untyped | version | walks
  deriving DecidableEq, Hashable, Repr, Inhabited, Lean.ToJson

inductive Exp where
  | inplacePerm | parRt | taskRt | wfStrict
  deriving DecidableEq, Hashable, Repr, Inhabited, Lean.ToJson

derive_spell Knob Exp

inductive OptLevel where
  | full | o1 | o0
  deriving DecidableEq, Hashable, Repr, Inhabited, Lean.ToJson

inductive Attr where
  | noAlloc | nonblocking | par | unique | layout | strictLayout
  deriving DecidableEq, Hashable, Repr, Inhabited, Lean.ToJson

def Knob.layout : List Knob := [.int, .sum, .cellstruct, .recfield, .sumprod, .stride]

def Knob.affectsParCheck : Knob → Bool
  | .eagerReuse | .elems | .fold | .inout | .keepFields | .pool | .restrict | .slot | .slotmove | .stagger => false
  | _ => true

def Attr.keeps : Attr → List Knob
  | .noAlloc => [.borrow, .clone, .flatclo, .inferUnique, .libcall, .paramReset, .projBorrow, .projUniq, .range, .reuse, .unique, .version]
  | .nonblocking => [.inferUnique, .inline, .narrow, .range, .version]
  | .par => Gear.Spell.all.filter Knob.affectsParCheck
  | .unique => [.inferUnique, .libcall, .namerules, .unshare]
  | .layout => []
  | .strictLayout => [.flatclo, .libcall]

def OptLevel.o1Off : List Knob := [.callpat, .argproj, .accEarly, .strrun, .inline, .guard, .kjp, .hoist, .extract, .cse]

def OptLevel.off (l : OptLevel) (as : List Attr) : List Knob :=
  let skip : List Knob := match l with
    | .full => []
    | .o1 => .consteval :: if as.isEmpty then OptLevel.o1Off else []
    | .o0 => Gear.Spell.all
  if as.isEmpty || skip.isEmpty then skip else
    let keep := Knob.layout ++ as.flatMap Attr.keeps
    skip.filter (!keep.contains ·)

def OptLevel.uniform (l : OptLevel) (as : List Attr) : Bool := l == .o0 && as.isEmpty

inductive Target.Target where
  | x86_64Linux | aarch64Linux | armv7Linux | wasm32Wasi
  deriving DecidableEq, Hashable, Repr, Inhabited

derive_spell Target.Target

instance : Lean.ToJson Target.Target := ⟨fun t => .str t.name⟩

structure Flags where
  disabled : List Knob := []
  exp : List Exp := []
  level : OptLevel := .full
  soaAll : Bool := false
  strictLayout : Bool := false
  allowBoxed : Bool := false
  strict : Bool := false
  checkOwn : Bool := false
  target : Option Target.Target := none
  deriving DecidableEq, Hashable, Repr, Inhabited, Lean.ToJson

def Flags.lowOpt (f : Flags) : Bool := f.level != .full

structure Phase where
  raw : Bool := false
  counted : Bool := false
  intWord : Bool := false
  facts : Bool := false
  narrowed : Bool := false
  deriving DecidableEq, Hashable, Repr, Inhabited

end Hpl

import Leaner.Annot.Expect
import Hpl.Driver.RepReport
import Hpl.Driver.TyCheck

open Hpl

@[expect elab]
def indexOf (rs : List (Option (Option Ty))) : Rep.Index :=
  Program.repIndex { decls := [], types := rs.map fun r => { key := .natTy, rep := r } }

def decision (rs : List (Option (Option Ty))) := (indexOf rs).lookup .natTy

#guard decision [] matches .missing
#guard decision [none] matches .undecided
#guard decision [some none] matches .lean
#guard decision [some (some .usize)] matches .layout .usize
#guard decision [some none, some none] matches .lean
#guard decision [some none, none] matches .conflict
#guard decision [none, some none] matches .conflict
#guard decision [some (some .obj), some none, some none] matches .conflict
#guard decision [some (some .bool), some (some .u8)] matches .conflict

def flatTy (r : Rec) : Ty := .arr (.struct (.lean .natTy) r)
def flat := Layout.structRec 0 [(.obj 0, .obj)]
def strided := Layout.planar flat

#guard flatTy flat == flatTy strided
#guard decision [some (some (flatTy flat)), some (some (flatTy strided))] matches .conflict
#guard decision [some (some (flatTy strided)), some (some (flatTy flat))] matches .conflict
#guard decision [some (some (flatTy flat)), some (some (flatTy flat))] matches .layout _
#guard RepReport.Ix.cls (indexOf []) false .nat == "untabled"
#guard RepReport.Ix.cls (indexOf [none]) false .nat == "undecided"
#guard RepReport.Ix.cls (indexOf [some none]) false .nat == "lean"
#guard RepReport.Ix.cls (indexOf [some none, none]) false .nat == "conflict"

namespace RepReplay

def a := Ty.Key.lean (.const `A)
def b := Ty.Key.lean (.const `B)
def root : Ty := .arr (.struct (.lean .natTy) (Layout.structRec 0 [(.obj 0, .sum a)]))
def first : AdtInfo := { name := a, ctors := [Layout.leanRec 0 [(.obj 0, .adt b)]], deep := false, byValue := true }
def child (r : Rec) : AdtInfo := { name := b, ctors := [r], deep := true }
def link := Layout.hplRec 1 [(.obj 0, .sum a), (.scalar 1 0 .u8, .u8)]
def records : RepReport.Adts := Std.HashMap.ofList [(a, first), (b, child link)]

def test (rhs : RepReport.Adts) (t : Option (Option Ty) := some (some root)) :=
  let mkRows (r : RepReport.Decision) := Std.HashMap.ofList [(Ty.Lean.natTy, r)]
  (RepReport.orderRows [.natTy] (mkRows (some (some root), records)) (mkRows (t, rhs))).map (·.kind)

#guard test records == ["repReplay"]
#guard test (records.insert .lb first) == ["repReplay"]
#guard test (records.erase b) == ["repReplay", "repOrder"]
#guard test (records.insert b (child (Layout.planar link))) == ["repReplay", "repOrder"]
#guard test (records.insert b (child (Layout.leanRec 1 link.fields))) == ["repReplay", "repOrder"]
#guard test (records.insert b (child { link with fields := [(.obj 0, .sum a), (.scalar 1 0 .bool, .u8)] })) == ["repReplay", "repOrder"]
#guard test (records.insert a { first with byValue := false }) == ["repReplay", "repOrder"]
#guard test (records.insert b { child link with deep := false }) == ["repReplay", "repOrder"]
#guard test records (some none) == ["repReplay", "repOrder"]
#guard test records none == ["repReplay", "repIncomplete"]
#guard (RepReport.recordIssue? {} {} root).map Prod.fst == some "repIncomplete"


def withKey (k : Ty.Lean) : Program :=
  let t := Place.TL.stated k .obj
  { decls := [{ name := `typed, formals := [{ x := 1, tl := t }], ret := t,
                body := .jp 0 [(2, t)] {} (.let 3 t false (.var 2) (.ret 3)) (.jmp 0 [1]) }] }

def param : Ty.Lean := .arrow (.app ``Array [] [.var 0]) (.var 1)
#guard RepReport.Ix.cls {} false (.stated param .obj) == "open"
#guard (RepReport.detailRows {} "final" true (withKey param)).length == 4
#guard (TyCheck.mismatches (withKey param)).isEmpty
#guard (TyCheck.mismatches (withKey (.sized 2 .natTy))).isEmpty
#guard (TyCheck.mismatches (withKey (.app ``Prod [] [param, .other "opaque"]))).length == 4
#guard RepReport.Ix.cls {} false (.stated (.bounded (.bits 64) (.mdata "x" .natTy)) .obj) == "lossy"

end RepReplay

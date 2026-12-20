module

public import Hpl.Front.IR.Decl

public section

namespace Hpl.PassCache
open Lean

structure Facts where
  tab : List (Name × NameFact) := []
  locals : List Name := []
  origins : List (Name × Name) := []
  localOrigins : Option (List Name) := none

structure Facts.Index where
  tab : Std.HashMap Name NameFact
  locals : NameSet
  origins : Std.HashMap Name Name
  localOrigins : Thunk NameSet

def Facts.index (f : Facts) : Facts.Index :=
  let locals := NameSet.ofList f.locals
  { tab := Std.HashMap.ofList f.tab, origins := Std.HashMap.ofList f.origins, locals
    localOrigins := Thunk.mk fun _ => (f.localOrigins.map NameSet.ofList).getD locals }

def Facts.Index.find? (f : Facts.Index) (n : Name) : Option NameFact := f.tab[n]?

def NameFact.unknown : NameFact := { div := true, noinline := true, present := true }

def Facts.Index.get (f : Facts.Index) (n : Name) : NameFact := (f.find? n).getD .unknown

def Facts.Index.source? (f : Facts.Index) (d : Decl) : Option NameFact :=
  let root := d.origin
  f.find? (f.origins.getD root root)

def Facts.Index.total (f : Facts.Index) (n : Name) : Bool := (f.find? n).any (·.total)

def Facts.Index.init (f : Facts.Index) (n : Name) : Bool := (f.find? n).any (·.init)

def Facts.Index.noinline (f : Facts.Index) (n : Name) : Bool := (f.find? n).any (·.noinline)

def Facts.Index.mayDiverge (f : Facts.Index) (n : Name) : Bool := (f.get n).div

def NameFact.inheritFlags (fact : NameFact) (base : NameFact) : NameFact :=
  { fact with div := fact.div || base.div, noinline := fact.noinline || base.noinline }

def Facts.Index.derived? (f : Facts.Index) (d : Decl) : Option NameFact :=
  if d.made.isEmpty && !f.origins.contains d.name then none else
  let fact := d.made.foldl (init := f.tab.getD d.name {}) fun fact (n, _) =>
    (f.find? n).elim fact fact.inheritFlags
  some (fact.inheritFlags ((f.source? d).getD .unknown))

def Facts.Index.declMayDiverge (f : Facts.Index) (d : Decl) : Bool :=
  match f.derived? d with
  | some fact => fact.div
  | none => f.mayDiverge d.name

def Facts.Index.forDecls (f : Facts.Index) (decls : List Decl) : Facts.Index :=
  let tab := decls.foldl (init := f.tab) fun tab d =>
    (f.derived? d).elim tab (tab.insert d.name)
  { f with tab }

def Facts.get (f : Facts) (n : Name) : NameFact := f.index.get n

def Facts.mayDiverge (f : Facts) (n : Name) : Bool := f.index.mayDiverge n

end Hpl.PassCache

namespace Hpl.Driver
open Lean Hpl

structure Pre where
  fexts : List ExtFn
  vexts : List ExtFn
  hexts : List ExtFn
  bexts : List ExtFn
  sexts : List ExtFn := []
  planar : List (String × Bool)
  hplNames : List Name := []
  refinedBase : List (Name × Name) := []
  lateCopies : List (Name × Name) := []
  lateInstCopies : List (Name × Array (Name × Array (Option Ty))) := []
  csimpAlternatives : List (Name × Name) := []
  csimpCopies : List (Name × Name) := []
  csimpMade : List (Name × Name) := []
  csimpLoops : Array Name := #[]
  csimpSkip : List Name := []
  csimps : List (Name × Name) := []
  rtHpl : Bool := false
  bignum : String := ""
  rtPlatform : String := ""
  rtMissing : List (String × String) := []
  bake : Bool := false
  bakeAux : List Decl := []
  bakeExts : List ExtFn := []
  bakeWhy : List (Name × String) := []
  clos : List (Name × String × Nat) := []
  tcConsts : List Name := []
  primitiveDefs : List Name := []

def Pre.helperExts (pre : Pre) : List ExtFn :=
  pre.fexts ++ pre.vexts ++ pre.hexts ++ pre.bexts ++ pre.sexts

def Pre.supplied (pre : Pre) : List ExtFn := pre.helperExts ++ pre.bakeExts

end Hpl.Driver

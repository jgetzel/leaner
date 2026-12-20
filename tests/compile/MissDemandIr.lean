module

import Leaner.Annot.Expect
meta import all Hpl.Driver.Mid
meta import Hpl.Base.Options

meta section

open Hpl Hpl.Mid

@[expect elab]
def front : Mid.Front := {
  modName := `Example, mainMangle := "", pkgPrefix := "", facts := {}
  pre := { fexts := [], vexts := [], hexts := [], bexts := [], planar := [] }
  p0 := { decls := [] } }

def report : Options.OutOpts := { report := some ("Example.lean", false) }
def silent : Mid.Demand := ⟨false, false, [], false⟩
def reporting : Mid.Demand := ⟨true, true, [], false⟩
def checking : Mid.Demand := ⟨false, true, [], true⟩

#guard front.demand {} == silent
#guard front.demand { explain := true, repReport := true, only := ["miss"] } == silent
#guard front.demand { report with only := ["fn", "box"] } == silent
#guard front.demand report == reporting
#guard front.demand { report with only := ["miss"] } == reporting
#guard front.demand { report := some ("Example.lean", true), only := ["fn", "miss"] } == reporting
#guard front.demand { expectWrite := true } == ⟨false, true, [], false⟩

def attrs : Mid.Front := { front with expectAttrs := #[⟨1, "f", [("alloc", 0)]⟩] }
def file : Mid.Front := { front with expectFile := some ("limits", .ok "f miss=0") }

#guard attrs.demand {} == checking
#guard file.demand { report with only := ["fn"] } == checking
#guard file.demand report == ⟨true, true, [], true⟩
#guard attrs.demand { expectWrite := true } == ⟨false, true, [], false⟩

def marked : Mid.Front := { front with fusedAttr := [`f] }
def fused : Decl := { name := `g, formals := [{ x := 0, tl := .internal }], ret := .internal, body := .ret 0, fused := true }
def both : Mid.Front := { front with fusedAttr := [`f,`g], p0 := { decls := [fused] } }

#guard marked.demand {} == ⟨false, false, [`f], true⟩
#guard both.demand {} == ⟨false, false, [`g,`f], true⟩
#guard both.demand report == ⟨true, true, [`g,`f], true⟩
#guard both.demand { expectWrite := true } == ⟨false, true, [`g,`f], true⟩

def replay (f : Front) (opts : Options.OutOpts) : Option (Nat × Nat × Nat) := do
  let s := Stage.make (m := Id) .empty (fun _ => ()) Watch.none f.index { out := opts }
  let items : Array (String × Pipeline.Item) := #[
    ("fuse", .events (.fuse #[.atSite `f 5 `producer (some `consumer) (.kept .resultUsesArray)])),
    ("inline", .events (.inline .main #[.inlined `f `g 1])),
    ("inline-late", .events (.inline .late #[.inlined `g `h 2])),
    ("libcall-late", .events (.inline .libcall #[.inlined `g `h 2])),
    ("closure", .events (.closure #[.site `direct 3 (.kept (some `kept) .notCompiled)])),
    ("callpat", .events (.callpat #[⟨`kept, 2, `none, .kept .annotated, "foo"⟩]))]
  let .ok (_, a) := Id.run (((items.forM fun (l, i) => s.hooks.replay l #[i]).run {}).run) | none
  return (a.misses.size, a.inl.size, a.fuse.size)

#guard replay front {} == some (0,0,0)
#guard replay front report == some (3,0,0)
#guard replay front { report with only := ["miss"] } == some (3,0,0)
#guard replay marked {} == some (0,2,1)
#guard replay file {} == some (3,2,0)
#guard replay both { expectWrite := true } == some (3,2,1)

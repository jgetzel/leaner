import Leaner.Annot.Expect
import Hpl.Pass.Nest
open Gear
open Hpl

@[expect elab]
def loopD (n : Lean.Name) (made : List (Lean.Name × Made)) : Decl :=
  { name := n, formals := [{ x := 0, tl := (.usize) }], ret := (.usize), made,
    body := .cases 0 [(0, .ret 0)] (some (.let 1 (.usize) false (.call n [0]) (.ret 1))) }

def outerD (g : Lean.Name) : Decl :=
  { name := `outer, formals := [{ x := 0, tl := (.usize) }], ret := (.usize),
    body := .let 1 (.usize) false (.call g [0]) (.cases 1 [(0, .ret 1)] (some (.let 2 (.usize) false (.call `outer [1]) (.ret 2)))) }

def wrapD (n g : Lean.Name) (made : List (Lean.Name × Made)) : Decl :=
  { name := n, formals := [{ x := 0, tl := (.usize) }], ret := (.usize), made, body := .let 1 (.usize) false (.call g [0]) (.ret 1) }

def nested (ds : List Decl) : Array String := (Nest.program { decls := ds }).2

#guard (nested [outerD `k, loopD `k []]).size == 1
#guard (nested [outerD `k, loopD `k [(`f, .other "_hpl_k")]]).size == 1
#guard (nested [outerD `k, loopD `k [(`f, .slow)]]).isEmpty
#guard (nested [outerD `k, loopD `k [(`f._hpl_slow, .other "_hpl_k"), (`f, .slow)]]).isEmpty
#guard (loopD `k [(`f._hpl_slow, .other "_hpl_k"), (`f, .slow)]).isSlow
#guard !(loopD `k [(`f, .other "_hpl_k")]).isSlow

def fastK : List (Lean.Name × Made) := [(`X._hpl_fast, .other "_hpl_k"), (`X, .fast)]
def dispK : List (Lean.Name × Made) := [(`X, .other "_hpl_k")]

#guard (Fresh.versionedOf [wrapD `X._hpl_k `X._hpl_fast._hpl_k dispK, loopD `X._hpl_fast._hpl_k fastK] .fast).toList
  == [(`X._hpl_fast._hpl_k, `X._hpl_k)]
#guard (Fresh.versionedOf [wrapD `X `X._hpl_fast [], loopD `X._hpl_fast [(`X, .fast)]] .fast).toList
  == [(`X._hpl_fast, `X)]
#guard (nested [outerD `X._hpl_k, wrapD `X._hpl_k `X._hpl_fast._hpl_k dispK, loopD `X._hpl_fast._hpl_k fastK]).size == 2
#guard (nested [outerD `X._hpl_k, wrapD `X._hpl_k `X._hpl_c._hpl_k dispK,
  loopD `X._hpl_c._hpl_k [(`X._hpl_c, .other "_hpl_k"), (`X, .other "_hpl_c")]]).isEmpty

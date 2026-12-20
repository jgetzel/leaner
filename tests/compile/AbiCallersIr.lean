module

import Leaner.Annot.Expect
meta import all Hpl.Back.Abi
meta import Hpl.Front.Closed

meta section

open Hpl

@[expect elab]
def obj : Place.TL := .internal

def decl (name : Lean.Name) (body : Code) : Decl :=
  { name, formals := [{ x := 0, tl := obj }], ret := obj, body }

def use (g : Lean.Name) : Code := .let 2 obj false (.prim g [0]) (.ret 2)

def decls : List Decl := [
  decl `z (.jp 1 [] {} (use `external) (.cases 0 [(1, use `external)] (some (use `other)))),
  decl `ignored (.let 1 obj false (.call `external [0]) (.let 2 obj false (.pap `other "other" 1 []) (use `worker))),
  decl `a (.inc 0 1 (.dec 0 (use `external))),
  decl `z (use `external)]

def bad : Abi.Mismatch := ⟨`external, `worker, "arg", "obj", "u64"⟩
def missing : Abi.Mismatch := ⟨`other, `other, "-", "-", "no mono-phase LCNF of the callee in this environment"⟩
def misses := #[bad, missing, { bad with param := "result" }, { bad with ext := `uncalled }, bad]

#guard (Abi.mismatchCallers decls #[]).isEmpty
#guard (Abi.mismatchCallers decls misses).size == 3
#guard (Abi.mismatchCallers decls misses)[`external]? == some #[`z, `a, `z]
#guard (Abi.mismatchCallers decls misses)[`other]? == some #[`z]
#guard (Abi.mismatchCallers decls misses)[`uncalled]? == some #[]
#guard (Abi.mismatchLines decls #[]).isEmpty
#guard Abi.mismatchLines decls misses == #[
  "abi.mismatch\ta\tworker\targ\tobj\tu64",
  "abi.mismatch\ta\tworker\targ\tobj\tu64",
  "abi.mismatch\ta\tworker\tresult\tobj\tu64",
  "abi.mismatch\tz\tother\t-\t-\tno mono-phase LCNF of the callee in this environment",
  "abi.mismatch\tz\tworker\targ\tobj\tu64",
  "abi.mismatch\tz\tworker\targ\tobj\tu64",
  "abi.mismatch\tz\tworker\targ\tobj\tu64",
  "abi.mismatch\tz\tworker\targ\tobj\tu64",
  "abi.mismatch\tz\tworker\tresult\tobj\tu64",
  "abi.mismatch\tz\tworker\tresult\tobj\tu64"]

open Lean (Json)

def record (fn kind sym : String) (shapes : Array Json := #[]) : Json :=
  Json.mkObj [("fn", fn), ("kind", kind), ("sym", sym), ("shapes", Json.arr shapes)]

def element := Json.mkObj [("struct", "S")]

def arrayRecord (t : String) (planar : Bool) : Json :=
  let fields := [("arr", element), ("planar", Json.bool planar)]
  let layout := Json.mkObj (if planar then fields else ("stride", 2) :: fields)
  Json.mkObj [("type", t), ("layout", layout)]

def firstFile := [
  record "plain" "same" "plain",
  record "shared" "copy" "copyA",
  record "overridden" "copy" "fallback",
  record "special" "refined" "old" #["Bool"],
  record "other" "worker" "otherA",
  arrayRecord "a" true]

def secondFile := [
  record "plain" "copy" "ignored",
  record "shared" "copy" "copyB",
  record "overridden" "worker" "real",
  record "special" "refined" "new" #["Bool", "Nat"],
  record "special" "refined" "unavailable",
  record "other" "worker" "otherB",
  record "last" "same" "last",
  arrayRecord "b" false, arrayRecord "a" true]

def add (index : Abi.Index) (m : Lean.Name) (rows : List Json) : Abi.Index :=
  (index.addFile m s!"{m}.hpli" rows).toOption.getD {}

def withA := add {} `A firstFile
def withAB := add withA `B secondFile
def withBA := add (add {} `B secondFile) `A firstFile

def selected (i : Abi.Index) := i.selection fun n =>
  if n == `plain || n == `make then some `A else some `B

#guard withAB.records.size == 12
#guard (withAB.layouts.getD "a" #[]).map (·.module) == #[`A, `B]
#guard (withAB.layouts.getD "b" #[]).any (·.arrays.any (·.stride == some "S"))
#guard (selected withAB).same.contains "last"
#guard (selected withAB).same.contains "plain"
#guard (selected withBA).same.contains "plain"
#guard !(withAB.selection fun _ => some `B).same.contains "plain"
#guard (withAB.selection fun _ => some `A).workers["other"]?.bind (·.back?.map (·.sym)) == some "otherA"
#guard (withAB.addFile `C "C.hpli" []).toOption.any (fun i => (selected i).same.contains "plain")
#guard (selected withA).same.contains "plain"
#guard !(selected withAB).workers.contains "plain" && !(selected withBA).workers.contains "plain"
#guard (selected withAB).copyKeys.toList == ["shared"]
#guard (selected withAB).workers["shared"]?.map (·.map (·.sym)) == some #["copyA", "copyB"]
#guard (selected withBA).workers["shared"]?.map (·.map (·.sym)) == some #["copyA", "copyB"]
#guard (selected withAB).workers["overridden"]?.bind (·.back?.map (·.sym)) == some "real"
#guard (selected withBA).workers["overridden"]?.bind (·.back?.map (·.sym)) == some "real"
#guard (selected withAB).workers["other"]?.bind (·.back?.map (·.sym)) == some "otherB"
#guard (selected withAB).workers[Abi.refinedKey `special]?.bind (·.back?.map (·.sym)) == some "new"
#guard (selected withAB).shapes[`special]? == some (#[Lean.mkConst `Bool], Lean.mkConst `Nat)
#guard (selected withAB).planar.isEmpty && (selected withBA).planar.isEmpty

def sharedContract : Bool := Id.run do
  let worker (g : Lean.Name) (role : Made) : Decl :=
    { decl (role.name g) (.ret 0) with made := [(g, role)], internal := true }
  let program : Program := { decls := [worker `shared .hpl, worker `separate .hpl, worker `separate .refined] }
  let shapes (g : Lean.Name) (role : Made) : Option (Array Json) :=
    if (g == `shared && role == .hpl) || (g == `separate && role == .refined) then some #["Nat", "Nat"] else none
  let .ok (lines, exports) := Abi.interface program (fun _ => true) (fun n => .ok n.toString) (fun _ => "mono") shapes
    | return false
  let .ok rows := lines.toList.mapM Json.parse | return false
  let load := Abi.Index.addFile {} `Contracts "Contracts.hpli"
  let .ok raw := load rows | return false
  let index := raw.selection (fun _ => some `Contracts)
  let some alias := rows.find? (fun r => (r.getObjValAs? Bool "alias").toOption == some true) | return false
  let some base := rows.find? (fun r => (r.getObjValAs? String "fn").toOption == some "shared" &&
    (r.getObjValAs? String "kind").toOption == some "worker") | return false
  if (load [alias]).isOk || (load [base, alias.setObjVal! "mono" "other"]).isOk ||
      (load [base, alias.setObjVal! "fn" "other"]).isOk ||
      (load [base, (base.setObjVal! "kind" "refined").setObjVal! "ret" Json.null]).isOk then return false
  let .ok changed := load [base.setObjVal! "mono" "changed", alias] | return false
  unless (changed.selection fun _ => some `Contracts).workers[Abi.refinedKey `shared]?.bind (·.back?.map (·.mono)) == some "changed" do return false
  let some shared := index.workers["shared"]?.bind (·.back?) | return false
  let some refined := index.workers[Abi.refinedKey `shared]?.bind (·.back?) | return false
  let separateSym (key : String) := index.workers[key]?.bind (·.back?.map (·.sym))
  return exports.length == 3 && exports.lookup `shared._hpl == some shared.sym &&
    shared.sym == refined.sym && shared.mono == refined.mono && shared.params == refined.params && shared.ret == refined.ret &&
    shared.modes == refined.modes && shared.rmode == refined.rmode &&
    index.shapes[`shared]? == some (#[Lean.mkConst `Nat], Lean.mkConst `Nat) &&
    index.refinedSharesWorker `shared && !index.refinedSharesWorker `separate &&
    separateSym "separate" != separateSym (Abi.refinedKey `separate)

#guard sharedContract

def producer (fn kind sym ref : String) : Json :=
  Json.mkObj [("fn", fn), ("kind", kind), ("sym", sym), ("ret", Json.mkObj [("ty", ref)])]

def consumer (fn ref : String) : Json :=
  Json.mkObj [("fn", fn), ("kind", "worker"), ("sym", fn), ("params", Json.arr #[Json.mkObj [("ty", ref)]])]

def layoutsA := [arrayRecord "a" true, producer "make" "worker" "mk" "a", producer "either" "copy" "ca" "a"]
def layoutsB := [arrayRecord "b" false, consumer "read" "b", producer "either" "copy" "cb" "b"]
def layoutsAB := add (add {} `A layoutsA) `B layoutsB
def layoutsBA := add (add {} `B layoutsB) `A layoutsA

def choose (i : Abi.Index) (calls : List (String × Nat)) (final := true) : Abi.Selection :=
  (selected i).plan (.ofList calls) final

#guard [layoutsAB, layoutsBA].all fun i =>
  (choose i []).planar.isEmpty &&
  (choose i [("make", 1)]).planar[element.compress]? == some true &&
  (choose i [("read", 1)]).planar[element.compress]? == some false &&
  (choose i [("make", 1), ("read", 1)] false).planar.isEmpty &&
  (choose i [("make", 1), ("read", 1)]).planar[element.compress]? == some true &&
  (choose i [("read", 2), ("make", 1)]).planar[element.compress]? == some false &&
  (choose i [("read", 1), ("either", 2)]).planar[element.compress]? == some false &&
  (choose i [("make", 1), ("either", 2)]).planar[element.compress]? == some true

def closureUses : Code :=
  .let 1 obj false (.pap `small "small" 15 [0])
    (.let 2 obj false (.pap `large "large" 16 [])
      (.let 3 obj false (.lit (.static (.ctor 0 [.clo `outer "outer" 16 [.clo `inner "inner" 2 []]])))
        (use `direct)))

#guard Abi.interfaceSites false closureUses == [(`direct, none)]
#guard Abi.interfaceSites true closureUses == [(`small, some 15), (`inner, some 2), (`direct, none)]
#guard Closed.leanUses { decls := [] } (fun g => g == `small || g == `outer) closureUses ==
  [(`large, "closure", "large"), (`inner, "closure", "inner")]

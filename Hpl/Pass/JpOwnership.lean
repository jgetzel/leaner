module

public import Hpl.Pass.Ownership
public import Hpl.Pass.PassM
import Std.Data.TreeMap.AdditionalOperations

public section

namespace Hpl.JpOwnership

open Ownership RcCheck
open Gear (dedup)

private def transfer (cx : Cx) : Uses where
  read _ _ := pure ()
  take _ := debit cx

def joinSrc : Option JpSrc → Option JpSrc → Option JpSrc
  | none, b => b
  | a, none => a
  | some .imm, b => b
  | a, some .imm => a
  | some .own, _ | _, some .own => some .own
  | some (.lent a), some (.lent b) => some (.lent (dedup ((a ++ b).mergeSort (· ≤ ·))))
  | some (.lent a), some .call | some .call, some (.lent a) => some (.lent a)
  | some .call, some .call => some .call

def joinFree (j : JoinId) (a b : List (Var × Slots)) : Except String (List (Var × Slots)) := do
  let mut roots := tokMap a
  for (r, slots) in b do
    let mut all := roots.getD r []
    for (path, n) in slots do
      match all.lookup path with
      | some m =>
        if n != m then throw s!"jmp {j}: {v r} (part {path}) holds {n} reference(s) here and {m} at another jump to the join point"
      | none => all := (path, n) :: all
    roots := roots.insert r (all.mergeSort fun x y => compare x.1 y.1 != .gt)
  return roots.toList

def jumpNote (cx : Cx) (j : JoinId) (ys : List Var) (noted : Option Jump) : M Jump := do
  let what := s!"jmp {j}"
  let some info := (← get).jps[j]? | throw s!"{what}: no join point {j} in scope"
  let (e, _) ← jumpFacts cx (transfer cx) what info ys
  match noted with
    | none => pure e
    | some a =>
      let free ← match joinFree j a.free e.free with
        | .error why => throw why
        | .ok free => pure free
      return { srcs := (a.srcs.zip e.srcs).map fun (x, y) => joinSrc x y, smalls := a.smalls.filter e.smalls.contains, free }

def contractOf (counts : List Nat) (e : Jump) : JpContract :=
  { params := (counts.zip e.srcs).map fun (c, s) => (c, s.getD .imm), smalls := e.smalls, free := e.free }

def infer (cx : Cx) : Analysis (Analysis.T M Jump) Unit Jump Code where
  node _ _ fc := match fc with
    | .let x ty ct e (_, k) => do expr cx (transfer cx) x ty e; return .let x ty ct e (← k ())
    | .cases x alts d => do let (alts', d') ← cases cx (transfer cx) x alts d; return .cases x alts' d'
    | .ret x => pure (.ret x)
    | .unreachable => pure .unreachable
    | .jp j ps ct (_, b) (_, k) => do return .jp j ps ct (← b ()) (← k ())
    | .jmp j ys => pure (.jmp j ys)
    | .inc x n (_, k) => do
      give cx x n
      return .inc x n (← k ())
    | .dec x (_, k) => do
      debit cx x
      return .dec x (← k ())
  jump _ j ys noted := do return (some (← jumpNote cx j (ys.map (·.var)) noted), .jmp j ys)
  jp _ p k b := do
    let st ← getThe St
    let i := site st p
    unless p.ct.params.length == p.ps.length do throw s!"jp {p.j}: no reference counts for its {p.ps.length} parameter(s)"
    modifyThe St fun s => { s with jps := s.jps.insert p.j i }
    let (k', noted) ← k () none
    let paths := i.free.fold (init := 0) fun n x =>
      let root := st.vars[x]?.bind fun v => st.vars[v.root]?
      n + 2 + (root.map fun v => (lv cx v.ty).length).getD 0
    let fuel := 1 + paths + p.ps.length * (3 + p.ps.length + 2 * i.free.size)
    let r ← match noted with
      | none => pure (some (p.body, none))
      | some e0 => do
        let r ← Analysis.fix fuel true e0 some
          (fun e => do enter cx st.vars st.below i.free p.ps (contractOf p.ct.counts e))
          (fun e e' => pure (e'.getD e))
          (fun e' e => contractOf p.ct.counts e' == contractOf p.ct.counts e) (fun _ => none) b
        pure (r.map fun (body', e) => (body', some e))
    let some (body', e) := r | throw s!"jp {p.j}: what its jumps pass does not settle in {fuel} checks of its body"
    modifyThe St (jpRestore p.j st)
    return .jp p.j p.ps ((e.map (contractOf p.ct.counts)).getD (.ofCounts p.ct.counts)) body' k'

def contracts (c : Code) : List JpContract := c.collect fun
  | .jp _ _ ct _ _ => [ct]
  | _ => []

def withContracts (c : Code) : StateM (List JpContract) Code := Code.rewriteM (Code.Hooks.toRewrite { jp := fun _ j ps ct b k => do
    let ct' ← modifyGet fun l => (l.head?.getD ct, l.tail)
    let b' ← b
    return .jp j ps ct' b' (← k) }) () c

def decl (cx : Cx) (d : Decl) : Except String Decl := do
  unless d.body.any (fun | .jp .. => true | _ => false) do return d
  if hasReuse d.body then
    let c ← Ownership.run infer cx (counted d)
    return { d with body := ((withContracts d.body).run (contracts c)).1 }
  return { d with body := ← Ownership.run infer cx d }

def program (p : Program) (prior : Option Program := none) (frozenWord : Option Nat := none) : Except String Program := do
  let cx := cxOf p frozenWord
  let old := match prior with
    | some q => if sameContext cx (cxOf q frozenWord) then q.declMap else {}
    | none => {}
  let ds ← p.decls.mapM fun d =>
    if old[d.name]?.any (sameInput d) then pure d else
    (decl cx d).mapError fun why => s!"{d.name}: {why}"
  return p.withDecls ds

end Hpl.JpOwnership

namespace Hpl.Pipeline.Passes

private def contracts {Out : Type} (name : String) (word : Option Nat) (p : Program)
    (r : LogM (Step × Out)) : LogM (Step × Out) := do
  let (s, o) ← r
  match s with
  | .skip => pure (.skip, o)
  | .out q =>
    match JpOwnership.program q (some p) word with
    | .ok q => pure (.out q, o)
    | .error why => throw (.msg s!"leaner: after {name}: {why}")

def withJpContracts {In Out : Type} {pin pout : Phase} (P : Pass In Out pin pout) : Pass In Out pin pout :=
  { P with run := fun prm i p => contracts P.name none p (P.run prm i p) }

def withFrozenJpContracts {In Out : Type} (P : Pass In Out phC phC) : Pass In Out phC phC :=
  { P with
    Params := Nat × P.Params
    params := fun c t => (c.flags.word, P.params c t)
    run := fun (word, prm) i p => contracts P.name (some word) p (P.run prm i p) }

end Hpl.Pipeline.Passes

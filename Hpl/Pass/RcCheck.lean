module

public import Hpl.Pass.Ownership
import Hpl.Pass.Reuse
public import Hpl.Pass.Operands
import Std.Data.TreeMap.AdditionalOperations
open Gear (dedup)

public section

namespace Hpl.RcCheck

open Ownership
export Ownership (cxOf hasReuse)

def read (cx : Cx) (what : String) (x : Var) : M Unit := do
  unless ← live cx x do
    let i ← vi x
    let by_ := match i.src with
      | .lent ls => s!" (lent by {", ".intercalate (ls.map v)}, no longer alive)"
      | _ => ""
    throw s!"{what} reads {v x} after its last reference{by_}"

def take (cx : Cx) (what : String) (x : Var) : M Unit := do
  let i ← vi x
  if !tracked cx i then return
  let all := (← get).toks.getD i.root [(i.path, 0)]
  for (p, n) in all do
    if i.path.isPrefixOf p && n == 0 then
      throw s!"{what} takes a reference of {v x}{if p.length > i.path.length then s!" (part {p.drop i.path.length})" else ""}, which holds none"
  debit cx x

def spent (what : String) (keep : Var → List Nat → Bool) : M Unit := do
  for (r, s) in (← get).toks do
    for (p, n) in s do
      if n > 0 && !keep r p then throw s!"{v r}{if p.isEmpty then "" else s!" (part {p})"} still holds {n} reference(s) at {what}"

private def strict (cx : Cx) : Uses where
  read := read cx
  take := take cx

def srcText : Src → String
  | .own => "its own reference"
  | .call => "a value of the caller"
  | .imm => "a value without a count"
  | .lent ls => s!"a value lent by {", ".intercalate (ls.map v)}"

def fitSrc (c : Nat) : Option Src → Src → Bool
  | none, _ => true
  | some _, .own => c > 0
  | some .call, .call | some .call, .lent _ => true
  | some (.lent as), .lent ls => as.all ls.contains
  | some _, _ => false

def freeMiss (kept : Var → List Nat → Bool) (e : List (Var × Slots)) (c : Std.TreeMap Var Slots) :
    Option (Var × List Nat × Nat × Option Nat) :=
  e.findSome? fun (r, s) =>
    match c[r]? with
    | none => s.findSome? fun (p, n) => if n > 0 then some (r, p, n, some 0) else none
    | some s0 => s.findSome? fun (p, n) => match s0.lookup p with
      | some n0 => if kept r p && n != n0 then some (r, p, n, some n0) else none
      | none => some (r, p, n, none)

def fitWhy (what : String) (info : JInfo) (ys : List Var) (e : Jump) (kept : Var → List Nat → Bool) : Option String :=
  match (((info.params.zip ys).zip e.srcs).zip info.ct.params).find? fun q => !fitSrc q.2.1 q.1.2 q.2.2 with
  | some q =>
    some s!"{what} passes {v q.1.1.2} to parameter {v q.1.1.1.1} as {(q.1.2.map srcText).getD ""}, where the join point declares {srcText q.2.2}"
  | none => match info.ct.smalls.find? (!e.smalls.contains ·) with
    | some x => some s!"{what}: {v x} may hold a count here, where the join point declares it without one"
    | none => match freeMiss kept e.free (tokMap info.ct.free) with
      | some (r, p, n, n0) =>
        some s!"{what}: {v r}{if p.isEmpty then "" else s!" (part {p})"} holds {n} reference(s) here, where the join point declares {match n0 with | some n0 => toString n0 | none => "no such part"}"
      | none => none

def jump (cx : Cx) (j : JoinId) (ys : List Var) : M Unit := do
  let what := s!"jmp {j}"
  let some info := (← get).jps[j]? | throw s!"{what}: no join point {j} in scope"
  let r ← jumpFacts cx (strict cx) what info ys
  spent what r.2
  if let some why := fitWhy what info ys r.1 r.2 then throw why

def slotsFit (cx : Cx) (v0 : Std.TreeMap Var VI) (r : Var) (sl : Slots) : Bool :=
  decide (sl.map (·.1)).Nodup && v0[r]?.any fun i => sl.all fun q => (lv cx i.ty).contains q.1

def contractWhy (cx : Cx) (v0 : Std.TreeMap Var VI) (free : Std.HashSet Var) (ps : List (Var × Place.TL)) (ct : JpContract) :
    Option String :=
  let kept (x : Var) : Bool := free.contains x && v0.contains x
  let roots : List Var := free.toList.filterMap fun x => v0[x]?.map (·.root)
  let lenders : List Var := ct.params.flatMap fun m => match m.2 with | .lent ls => ls | _ => []
  if ct.params.length != ps.length then some s!"no contract for its {ps.length} parameter(s)"
  else if let some l := lenders.find? fun l => !(kept l || roots.contains l || ps.any (·.1 == l)) then
    some s!"its contract names the lender {v l}, which the body neither keeps nor takes as a parameter"
  else if let some x := ct.smalls.find? (!kept ·) then
    some s!"its contract declares {v x} without a count, which the body does not keep"
  else if let some e := ct.free.find? fun e => !(roots.contains e.1 && slotsFit cx v0 e.1 e.2) then
    some s!"its contract counts {v e.1}, which the body does not keep or which has no such parts"
  else if ¬ (ct.free.map (·.1)).Nodup then some "its contract counts a variable twice"
  else none

def code (cx : Cx) : Analysis (Analysis.T M Unit) Unit Unit Unit where
  node _ _ fc := match fc with
    | .let x ty _ e (_, k) => do expr cx (strict cx) x ty e; k ()
    | .cases x alts d => discard <| cases cx (strict cx) x alts d
    | .ret x => do
      take cx s!"ret {v x}" x
      spent s!"ret {v x}" fun _ _ => false
    | .unreachable | .jp .. | .jmp .. => pure ()
    | .inc x n (_, k) => do
      read cx s!"inc {v x}" x
      give cx x n
      k ()
    | .dec x (_, k) => do
      take cx s!"dec {v x}" x
      k ()
  jump _ j ys _ := do jump cx j (ys.map (·.var)); return (some (), ())
  jp _ p k b := do
    let st ← getThe St
    let i := site st p
    if let some why := contractWhy cx st.vars i.free p.ps p.ct then throw s!"jp {p.j}: {why}"
    modifyThe St fun s => { s with jps := s.jps.insert p.j i }
    if (← k () none).2.isSome then
      enter cx st.vars st.below i.free p.ps p.ct
      discard <| b () none
    modifyThe St (jpRestore p.j st)

private def tokDecsRet (T : List Var) (c : Code) : Bool := Code.walkP (fun T _ fc => match fc with
  | .dec x (.ret _, _) => T.contains x
  | .dec x (_, k) => T.contains x && k (T.erase x)
  | .let .. | .jp .. | .jmp .. | .cases .. | .ret _ | .unreachable | .inc .. => false) T c

abbrev Notes := List (String × String)

abbrev Held := Std.TreeMap Var (List (Operands.MoveSlot × Var))

def holds (pr : Held) (x : Var) (e : Expr) : Held :=
  if let some (a, i, op) := e.borrowedSlot? then
    pr.insert a ((.elem op i, x) :: pr.getD a [])
  else
    (Reuse.cellFields x e).foldl (fun pr (y, s, z) => match s with
      | .obj i => pr.insert y ((.field i, z) :: pr.getD y [])
      | .usize _ | .scalar .. => pr) pr

private def checkMoves (pr : Held) (what : String) (n : Nat) (y : Var)
    (mv : List (Nat × Operand)) : Except String Unit := do
  for (i, z) in mv do
    unless (pr.getD y []).contains (.field i, z.var) do
      throw s!"{what} moves {v z} as field {i}, which {v y} does not hold in field {i} on this path"
    unless i < n do throw s!"{what} moves field {i}"
  unless (dedup (mv.map (·.1))).length == mv.length do throw s!"{what} moves a field twice"

def lin (J : Std.TreeMap JoinId (List Var)) (pr : Held) (T D : List Var) (c : Code) : Except String Notes :=
  Code.walkP (γ := Except String Notes) (fun (J, pr, T, D) _ fc => match fc with
  | .let x _ _ e (k, fk) => do
    let what := s!"let {v x}"
    if D.contains x then throw s!"{what} binds the token {v x} again"
    match e with
    | .reset n y mv =>
      if D.contains y then throw s!"{what} := reset of the token {v y}"
      checkMoves pr s!"{what} := reset {n} {v y}" n y mv
      let ns ← fk (J, pr, x :: T, x :: D)
      return if mv.isEmpty then ns else ("moved fields", what) :: ns
    | .reuse w _ s u ss _ fs =>
      unless T.contains w do
        throw (if D.contains w then s!"{what} := reuse {v w}: the token is used already on this path"
          else s!"{what} := reuse {v w}: {v w} is not the token of a reset on this path")
      if let some (_, y) := fs.find? (D.contains ·.2) then throw s!"{what} := reuse {v w} stores the token {v y}"
      if s == 0 && u == 0 && ss == 0 then throw s!"{what} := reuse {v w} of a constructor with no fields"
      fk (J, holds pr x e, T.erase w, D)
    | .lit .. | .var .. | .call .. | .prim .. | .ctor .. | .proj .. | .conv .. | .pap .. | .ap .. | .arith .. | .natCmp .. | .mk .. | .field .. | .vmk .. | .vfield .. | .op .. | .wide .. =>
      if let some y := (Expr.vars e).find? D.contains then
        throw s!"{what} uses the token {v y} (only `reuse` and `dec` use a token)"
      if let .op (.drop (.moveout w)) xs := e then
        let y :: zs := xs | throw s!"{what} := moveout without a cell"
        let some mv := w.moves? zs | throw s!"{what} := moveout has inconsistent field counts"
        checkMoves pr s!"{what} := moveout {w.objs} {v y}" w.objs y mv
      if let .op (.excl (.take op _)) xs := e then
        let [z, _, a, i, _, _] := xs | throw s!"{what} := take without an array slot"
        unless (pr.getD a.var []).contains (.elem op i.var, z.var) do
          throw s!"{what} := take moves {v z}, which {v a} does not hold at index {v i} on this path"
      let ns ← fk (J, holds pr x e, T, D)
      return if tokDecsRet T k then ("a let before releases of tokens and a ret", what) :: ns else ns
  | .jp j ps _ (b, fb) (_, fk) => do
    if let some (p, _) := ps.find? (D.contains ·.1) then throw s!"jp {j} binds the token {v p} again"
    let (r, _, js) := readsBinds b
    let Tj := T.filter fun t => r.contains t || js.any fun j' => (J.getD j' []).contains t
    let ns ← fk (J.insert j Tj, pr, T, D)
    let nb ← fb (J.insert j Tj, pr, Tj, D)
    return (if Tj.isEmpty then [] else [("a token live across a jmp", s!"jp {j}: {", ".intercalate (Tj.map v)}")]) ++ ns ++ nb
  | .cases x alts d => do
    if D.contains x then throw s!"cases on the token {v x}"
    let na ← alts.mapM (·.2.2 (J, pr, T, D))
    let nd ← d.mapM (·.2 (J, pr, T, D))
    return na.flatten ++ nd.getD []
  | .inc x _ (_, fk) => do
    if D.contains x then throw s!"inc {v x}: of the token {v x}"
    fk (J, pr, T, D)
  | .dec x (_, fk) => do
    if T.contains x then fk (J, pr, T.erase x, D)
    else if D.contains x then throw s!"dec {v x}: the token is used already on this path"
    else fk (J, pr, T, D)
  | .jmp j ys => do
    if let some y := ys.map (·.var) |>.find? D.contains then throw s!"jmp {j} passes the token {v y}"
    let Tj := J.getD j []
    if let some t := T.find? (!Tj.contains ·) then throw s!"jmp {j}: the token {v t} is not used on this path"
    if let some t := Tj.find? (!T.contains ·) then throw s!"jmp {j}: its body uses the token {v t}, used already on this path"
    return []
  | .ret x => do
    if D.contains x then throw s!"ret {v x}: returns the token"
    if let some t := T.head? then throw s!"ret {v x}: the token {v t} is not used on this path"
    return []
  | .unreachable => return []) (J, pr, T, D) c

def check (cx : Cx) (d : Decl) : Except String Unit := do
  let reuse := hasReuse d.body
  if reuse || d.body.any (fun
    | .let _ _ _ (.op (.drop (.moveout _)) _) _ | .let _ _ _ (.op (.excl (.take ..)) _) _ => true
    | _ => catchall% false) then
    discard <| (lin {} {} [] [] d.body).mapError (s!"tokens: " ++ ·)
  if reuse then (Ownership.run code cx (counted d)).mapError (· ++ " (with its reuse undone)")
  else Ownership.run code cx d

def linNotes (p : Program) : Array (Lean.Name × String) :=
  p.decls.foldl (init := #[]) fun acc d =>
    if !hasReuse d.body then acc else match lin {} {} [] [] d.body with
      | .ok ns@(_ :: _) =>
        let kinds := dedup (ns.map (·.1))
        acc.push (d.name, "; ".intercalate (kinds.map fun k => s!"{k} ({((ns.find? (·.1 == k)).map (·.2)).getD ""})"))
      | _ => acc

def program (p : Program) : Array (Lean.Name × String) :=
  let cx := cxOf p
  p.decls.foldl (init := #[]) fun acc d => match check cx d with
    | .ok () => acc
    | .error m => acc.push (d.name, m)

end Hpl.RcCheck

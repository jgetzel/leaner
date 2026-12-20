import tests.compile.HookFlowLib
import Leaner.Annot.Expect
open Std (HashMap)

def liveIn (x : Nat) (jps : HashMap Nat Bool) (c : Code) : Bool :=
  let A : Analysis (StateT (HashMap Nat Bool) Id) Unit Bool Bool := {
    node := fun _ _ fc => match fc with
      | .lett _ e k => if e.contains x then return true else k ()
      | .cases y alts d => do
        if y == x then return true
        for a in alts do if ← a.2 () then return true
        match d with
        | some a => a ()
        | none => return false
      | .ret y => return y == x
      | .jp .. | .jmp .. => return false
      | .dec y k => if y == x then return true else k ()
    jump := fun _ _ ys e => pure (e, ys.contains x || e.getD false)
    jp := Analysis.back fun _ b => b }
  (Analysis.run A () c).run' jps

def reaches (fb : HashMap Nat Bool) (c : Code) : Bool :=
  let A : Analysis (StateT (HashMap Nat Bool) Id) Unit Bool Bool := {
    node := fun _ _ fc => match fc with
      | .lett _ _ k | .dec _ k => k ()
      | .cases _ alts d => do
        for a in alts do if ← a.2 () then return true
        match d with
        | some a => a ()
        | none => return false
      | .ret _ | .jp .. | .jmp .. => return false
    jump := fun _ _ _ e => pure (e, e.getD false)
    jp := Analysis.back fun _ b => b }
  (Analysis.run A () c).run' fb

@[expect run, flags "--hpli" "{dir}/hpli"]
def main (args : List String) : IO UInt32 := do
  let n := args.length
  let c : Code := .jp 1 [7] (.lett 2 [3 + n] (.ret 4)) (.lett 5 [] (.cases 9 [(0, .jmp 1 [7, 8 + n]), (1, .dec 6 (.ret 0))] none))
  let c2 : Code := .jp 2 [] (.ret (9 + n)) (.jp 1 [] (.jmp 2 []) (.lett 5 [] (.jmp 1 [7])))
  IO.println s!"{liveIn 3 {} c} {liveIn 8 {} c} {liveIn 4 {} c} {liveIn 9 {} c2} {liveIn 7 {} c2} {liveIn 6 {} c} {liveIn 11 {} c} {reaches {} c} {reaches (({} : HashMap Nat Bool).insert 1 true) c} {reaches {} c2}"
  return 0

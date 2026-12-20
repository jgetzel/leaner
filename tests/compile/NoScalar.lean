import Leaner.Annot.Expect
inductive Ex where
  | num : Nat → Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex

@[expect decl] def Ex.count : Ex → Nat
  | .num _ => 1
  | .add a b => a.count + b.count + 1
  | .mul a b => a.count + b.count + 1

@[expect decl] def build : Nat → Ex
  | 0 => .num 7
  | n + 1 => if n % 2 == 0 then .add (build n) (.num n) else .mul (build n) (build 0)

@[expect run,
  c "switch \\(lean_ptr_tag\\(x_[0-9]*\\)\\)" in "^Ex\\.count\\._hpl_acc\\._hpl_(slow|fast)$",
  noc "lean_obj_tag" in "^Ex\\.count\\._hpl_acc\\._hpl_(slow|fast)$"]
def main (args : List String) : IO Unit :=
  IO.println (build (args.length + 40)).count

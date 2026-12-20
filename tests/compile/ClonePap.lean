import Leaner.Annot.Expect
structure Ops where
  join : String → List String → String
  shw : List Nat → String
  cut : Nat → List Nat → List Nat

@[noinline, expect decl,
  explain "clone" "String.intercalate" "cloned" "calls String.intercalate._hpl_lib",
  record "clone" "_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine'._hpl_lib" "_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine" "cloned" "*",
  c "^static const hpl_cdesc [A-Za-z0-9_]*___k[0-9_]*d = .*, \\(void\\*\\)hpl_l_String_intercalate___hpl__lib___hpl__c0___hpl_in_tests_compile_ClonePap\\};",
  c "m_fun = \\(void\\*\\)hpl_l_String_intercalate___hpl__lib___hpl_in_tests_compile_ClonePap___boxed, \\.m_arity = 2, \\.m_num_fixed = 0," under "--runtime lean -Z no-unbox" × 1,
  variant "--runtime" "lean" "-Z" "no-unbox",
  samec under "! --decl mkOps --explain",
  herr "^clone\t_private\\.Init\\.Data\\.Format\\.Basic\\.0\\.Std\\.Format\\.spaceUptoLine'\\._hpl_lib\t_private\\.Init\\.Data\\.Format\\.Basic\\.0\\.Std\\.Format\\.spaceUptoLine\tcloned\t" under "! --decl mkOps --explain" × 2,
  herr "^csimp\tmkOps\tkept\t.*still calls .*List\\.take.* after Fuse$" under "! --decl mkOps --explain" × 1,
  herr "kept-lib.*depth" under "--explain" × 0,
  herr "^clone\t[^\t]*\t_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine'\tkept\tbeyond -Z clone-depth=4$" under "! --runtime lean -Z clone-depth=4 --explain -Z timings",
  herr "^kept-lib\t_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine'\tdepth\tbeyond -Z clone-depth=4$" under "! --runtime lean -Z clone-depth=4 --explain -Z timings",
  herr "^time\tkept-lib\tn=[0-9]+\t.*depth=[0-9]+" under "! --runtime lean -Z clone-depth=4 --explain -Z timings"]
def mkOps (b : Bool) (k : Nat) : Ops :=
  if b then { join := String.intercalate, shw := List.toString, cut := fun _ => List.take k }
  else { join := fun s xs => s ++ String.join xs, shw := fun xs => toString xs.length, cut := fun _ xs => xs }
@[noinline, expect decl] def deep (xs : List Nat) : String := toString (repr xs)

@[expect run]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  for o in [mkOps true (2 + z), mkOps (z == 0 && false) 1] do
    IO.println s!"{o.join ", " ["a", "bc", "", "d"]} {o.shw (List.range (5 + z))} {o.cut 0 [7, 8, 9]}"
  IO.println (deep (List.range (40 + z)))
  return 0

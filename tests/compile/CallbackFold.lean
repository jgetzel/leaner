import tests.compile.CallbackFoldLib
import Leaner.Annot.Expect

open CallbackFold

@[noinline] def collect (p : Page) (min : UInt64) : Array (UInt64 × ByteArray) :=
  foldPage p #[] fun acc k r => if k >= min then acc.push (k, r) else acc

@[noinline] def total (p : Page) (min : UInt64) : UInt64 :=
  foldPage p 0 fun acc k _ => if k >= min then acc + k else acc

@[expect run, flags "--strict" "--hpli" "{dir}/hpli",
  record "clone" "collect" "CallbackFold.foldPage._redArg" "cloned" "calls *",
  record "clone" "total" "CallbackFold.foldPage._redArg" "cloned" "calls *",
  c "= \\1\\(" in "^(collect|total)\\._hpl$"
    bind "CallbackFoldLib.hpli" "\"fn\":\"CallbackFold\\.foldPage\\._redArg\",\"kind\":\"refined\".*\"sym\":\"([^\"]*)\""
    under "-Z clone-depth=0" × 2,
  c "(= |return )hpl_l_CallbackFold_foldPage_go___redArg___hpl__lib_k[0-9a-f]+___hpl__cp__[0-9]+"
    in "^collect\\._hpl$",
  c "(= |return )hpl_l_CallbackFold_foldPage_go___redArg___hpl__lib_k[0-9a-f]+___hpl__cp__[0-9]+"
    in "^total\\._hpl$",
  hout " site (collect|total)\\._hpl#[0-9]+ call .* CallbackFold\\.foldPage\\.go\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_"
    under "--report --only site --decl collect --decl total" × 2,
  prof "\"event\":\"call\",\"fn\":\"collect\\._hpl\",\"kind\":\"call\".*\"count\":[1-9]",
  prof "\"event\":\"call\",\"fn\":\"total\\._hpl\",\"kind\":\"call\".*\"count\":[1-9]",
  prof "\"event\":\"call\",\"fn\":\"CallbackFold\\.foldPage\\.go\\._redArg\\._hpl_lib\\.k[0-9a-f]+\\._hpl_cp_.*\"count\":[1-9]" ≥ 2,
  prof "\"event\":\"conv\"" except "\"fn\":\"main\"" × 0,
  noc "CallbackFold_foldPage.*___hpl__lib" under "-Z clone-depth=0",
  noc "CallbackFold_foldPage_go___redArg___hpl__lib" under "-Z disable=clone"]
def main (args : List String) : IO Unit := do
  let n := (args.headD "1000").toNat!
  let p := Page.mk #[.branch #[1, 2, 3], .leaf ((Array.range n).map (·.toUInt64)) (Array.replicate n ByteArray.empty),
    .singleton 7 ByteArray.empty, .sequence #[8, 9] ByteArray.empty] #[]
  let xs := collect p args.length.toUInt64
  IO.println (xs.size, xs.foldl (fun z x => z + x.1) 0, total p args.length.toUInt64)

import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def stand : List String := ["slice_is_nat", "slice_to_nat", "split_on_aux", "float_of_nat", "ba_push", "fa_push", "fa_fill", "string_of_array", "arr_extract", "arr_reverse", "arr_append", "arr_cat", "arr_revpre", "arr_rotl"]

@[expect script "{dir}", msg "^ok: NoNative: "]
def main (args : List String) : IO UInt32 := finish "NoNative" do
  let d ← fresh args.head!
  let f := "tests/compile/Slice.lean"
  let live ← cc "tests/Harness/live.c" #[] (some (d / "live.o"))
  let lib := (← exec "lean" #["--print-prefix"]).out.trimAscii.toString ++ "/lib/lean/libmimalloc_paranoid.a"
  let refc := d / "Slice.ref.c"
  discard <| ok (← exec "lean" #["-c", refc.toString, (← stripped d f).toString]) "lean Slice"
  let h ← hplOk d "Slice" (← stripped d f).toString #["--runtime", "lean", "-Z", "disable=native,namerules"]
  linkOk #[← cc refc, live] (d / "Slice.ref") #[lib]
  linkOk #[← cc h.c, live] (d / "Slice") #[lib]
  let a ← runRaw d "Slice.ref" (d / "Slice.ref")
  let b ← runRaw d "Slice" (d / "Slice")
  must (a.out == b.out) s!"Slice: outputs differ under -Z disable=native,namerules\n{a.text}\n---\n{b.text}"
  let c ← IO.FS.readFile h.c
  must (!(stand.any fun s => has c s!"hpl_{s}(x_" || has c s!"hpl_{s}(NULL") && !(has c "___hpl__rep__" || has c "___hpl__cnt__" || has c "___hpl__cnte__")) s!"Slice: a stand-in or a name-keyed rule under -Z disable=native,namerules ({h.c})"
  return "Slice under -Z disable=native,namerules: no stand-in, outputs equal"

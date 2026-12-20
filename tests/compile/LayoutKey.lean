import Leaner.Annot.Expect
import Hpl.Base.Options
open Hpl Hpl.Options

@[expect elab]
def oldKey (off : List String) (unbox : Bool) : String :=
  ",".intercalate (off.filter (fun o => ["soa", "soa=all", "sum", "int", "stride", "cellstruct", "recfield", "sumprod"].contains o || o.startsWith "target=") ++ (if unbox then [] else ["no-unbox"])).mergeSort.eraseDups

def oldOff32 : List String := ["int", "intrange", "consteval"]

def oldPasses : List String :=
  ["acc", "acc-early", "acc-late", "argproj", "borrow", "callpat", "cellstruct", "clone", "consteval", "cse", "csimplogical",
   "dead", "drop", "eager-reuse", "elems", "extract", "fixed", "flatclo", "floatin", "fold", "fuse", "guard", "gword",
   "hoist", "imply", "infer-unique", "inline", "inout", "int", "intrange", "jp-borrow",
   "jpctr", "jpfields", "keep-fields", "kjp", "late", "lb", "libcall", "loopconv", "namerules", "narrow",
   "native", "nest", "nesthoist", "open", "par", "param-reset", "pool", "proj-borrow", "proj-uniq",
   "range", "rebox", "recfield", "refcell", "restrict", "reuse", "revprefix", "rtlib",
   "sink", "slice", "slot", "slotmove", "smallwords", "soa", "stagger", "strarr", "stride",
   "strlist", "strrun", "sum", "sumprod", "take", "trmc", "tuple", "unique", "unshare", "untyped", "version",
   "walks"]

#guard Knob.all.map Knob.name == oldPasses
#guard Exp.all.map Exp.name == ["inplace-perm", "par-rt", "task-rt", "wf-strict"]
#guard Runtime.all.map Runtime.name == ["leaner", "lean"]
#guard Alloc.all.map Alloc.name == ["mimalloc", "platform", "leaner"]
#guard UniqueMutant.all.map UniqueMutant.name == ["liveness", "borrow", "proj", "join", "elem", "ensure"]
#guard PermMutant.all.map PermMutant.name == ["noguard"]
#guard (Target.knobsOff 32).map Knob.name == oldOff32 && (Target.knobsOff 64).isEmpty

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let s := subsets xs; s ++ s.map (x :: ·)

def knobs : List String := ["soa", "sum", "int", "stride", "cellstruct", "recfield", "sumprod"]

def cases : List (List String × Bool × Option String × Bool) :=
  (subsets knobs).flatMap fun ks => [false, true].flatMap fun all =>
    [none, some "x86_64-linux", some "aarch64-linux", some "armv7-linux", some "wasm32-wasi"].flatMap fun t => [true, false].map fun u => (ks, all, t, u)

def oldOf (c : List String × Bool × Option String × Bool) : String :=
  let (ks, all, t, u) := c
  let t32 := t.any fun name => name == "armv7-linux" || name == "wasm32-wasi"
  oldKey (ks ++ (if all then ["soa=all"] else []) ++ (t.map ("target=" ++ ·)).toList ++ (if t32 then oldOff32 else [])) u

def newOf (c : List String × Bool × Option String × Bool) : Option String :=
  let (ks, all, t, u) := c
  let args := ["F.lean"] ++ (if ks.isEmpty then [] else ["-Z", "disable=" ++ ",".intercalate ks]) ++ (if all then ["-Z", "soa=all"] else []) ++
    (t.map fun t => ["--target", t]).getD [] ++ (if u then [] else ["-Z", "no-unbox"])
  (parse args).toOption.map fun o => (o.config []).layoutKey

#guard cases.length == 2560
#guard cases.all fun c => newOf c == some (oldOf c)

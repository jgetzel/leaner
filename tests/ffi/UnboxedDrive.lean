import Leaner.Annot.Expect
import Harness.Drive
open Harness.Base Harness.Drive System

def unboxedLines (t : String) : List String := (lns t).filter fun l =>
  match l.splitOn "\t" with
  | a :: b :: _ :: _ => a == "unboxed" && !b.isEmpty && b.all Char.isAlpha
  | _ => false

def keyedCopy (p : String) (l : String) : Bool :=
  match l.splitOn "\t" with
  | [a, b, c] =>
    a == "libret" && c == "Array (Ent)" && b.startsWith p && (b.drop p.length).length == 17 &&
      (b.drop p.length).startsWith "k" && ((b.drop p.length).drop 1).all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')
  | _ => false

@[expect script "{dir}", msg "^ok: Unboxed: "]
def main (args : List String) : IO UInt32 := finish "Unboxed" do
  let d ← fresh args.head!
  let hpl := ".lake/build/bin/leaner"
  discard <| ok (← exec "leanc" #["-c", "tests/shared/annot_stub.c", "-o", (d / "annot_stub.o").toString]) "leanc annot_stub.c"
  discard <| ok (← exec "leanc" #["-c", "tests/Harness/live.c", "-o", (d / "live.o").toString]) "leanc live.c"
  let lib := (← exec "lean" #["--print-prefix"]).out.trimAscii.toString ++ "/lib/lean/libmimalloc_paranoid.a"
  let objs := #[d / "live.o", d / "annot_stub.o"]
  let rc := d / "ref.c"
  discard <| ok (← exec "lean" #["-c", rc.toString, "tests/ffi/Unboxed.lean"]) "lean -c Unboxed"
  linkOk (#[← cc rc] ++ objs) (d / "ref") #[lib]
  let h ← hplOk d "hpl" "tests/ffi/Unboxed.lean" #["--runtime", "lean"]
  linkOk (#[← cc h.c] ++ objs) (d / "hplbin") #[lib]
  let hc ← IO.FS.readFile h.c
  emittedOnce "Unboxed" hc ["step", "stepAll", "last", "firstOf", "firstFor", "swap", "rename", "spawn", "frame"]
  let ref ← runRaw d "refr" (d / "ref")
  let hr ← runRaw d "hplr" (d / "hplbin")
  must (ref.code == hr.code && ref.out == hr.out) s!"Unboxed: outputs differ\n{ref.text}\n---\n{hr.text}"
  must (stripLive ref.etext == stripLive hr.etext) s!"Unboxed: stderr differs\n{ref.etext}\n---\n{hr.etext}"
  let t := h.text
  must (!(← grepQ d "error\\[|warning\\[" t)) s!"Unboxed: an @[unboxed] diagnostic on the accepted shapes"
  must (!(← pipeQ d t "grep -vE \"$2\" \"$1\" | grep -qE 'Ent|Duo|Named'" #["\\(wrapper for Lean's callers\\)$|\\(copy for Lean's callers; compiled callers run `[A-Za-z0-9_.]*\\._hpl_r`\\)$|\\(global in Lean's ABI\\)$"])) "Unboxed: a marked structure is converted outside a wrapper"
  must (← grepQ d "note: bounceAll: x_[0-9]*: box Array \\(Ent\\) for the result, in Lean's ABI \\(wrapper for Lean's callers\\)$" t) "Unboxed: no wrapper note for bounceAll"
  let ex ← exec hpl #["tests/ffi/Unboxed.lean", "-o", (d / "x.c").toString, "--runtime", "lean", "--explain"]
  must (unboxedLines (ex.out ++ ex.err) == ["unboxed\tDuo\tby-value\tbytes=52\tarray=contiguous", "unboxed\tEnt\tby-value\tbytes=24\tarray=contiguous", "unboxed\tNamed\tby-value\tbytes=16\tarray=cells"]) s!"Unboxed: --explain records: {unboxedLines (ex.out ++ ex.err)}"
  let u := d / "rej"
  IO.FS.createDirAll u
  IO.FS.writeFile (u / "arrayLibret.lean") "import Leaner.Annot.CLayout\n@[unboxed] structure Ent where\n  x : Float32\n  k : UInt32\n  deriving Inhabited\ndef f (es : Array Ent) (n : Nat) : Nat := match n with\n  | 0 => es.size\n  | n + 1 => f (es.eraseIdxIfInBounds 0) n\n"
  let al ← exec hpl #[(u / "arrayLibret.lean").toString, "-o", (u / "arrayLibret.c").toString, "--runtime", "lean", "--decl", "f", "--explain"]
  let alt := al.out ++ al.err
  must (al.code == 0 && (lns alt).any (keyedCopy "Array.eraseIdxIfInBounds._redArg._hpl_lib.") && !(← pipeQ u alt "grep -E \"note: f[._a-z]*: x_[0-9]+: (box|unbox) \" \"$1\" | grep -v \"wrapper for Lean's callers\" | grep -q .")) s!"Unboxed: arrayLibret: the loop of a library copy returning Array Ent must compile with libret and no conversion in f: {alt}"
  IO.FS.writeFile (u / "Elab.lean") "import Leaner.Annot.CLayout\n@[unboxed] inductive Two where\n  | a (x : UInt32) | b (y : Float)\n@[unboxed] structure Rec where\n  next : Option Rec\n@[unboxed] structure Par (α : Type) where\n  v : α\n  n : UInt32\n@[unboxed] def notType : Nat := 1\n@[unboxed] structure Fine where\n  x : Float\n  s : String\n"
  let el ← exec "lean" #[(u / "Elab.lean").toString]
  let et := el.out ++ el.err
  must (el.code != 0) "Unboxed: bad @[unboxed] marks elaborated"
  must ((← grepN u ": error: leaner: @\\[unboxed\\] " et) == 4 && has et "Elab.lean:2:2: error: leaner: @[unboxed] `Two`: has several constructors" && has et "`Rec`: is recursive" && has et "`Par`: has parameters" && has et "`notType`: not an inductive type") s!"Unboxed: elaboration errors: {et}"
  return "accepted shapes convert only in wrappers; arrayLibret compiles with libret and no conversion; 4 elaboration errors"

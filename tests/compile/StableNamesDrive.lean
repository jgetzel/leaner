import Lean
import Harness.Base
import Harness.Strip
import Harness.Drive
import Leaner.Annot.Expect

open System Harness.Base Harness.Strip
open Harness.Drive (hplExe base listOf objsOf allC compile lean hplTo binOut workDir finish leanc leancRaw)

def dropLits (l : String) : String := Id.run do
  let cs := l.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let q := cs[i]!
    if q == '"' || q == '\'' then
      let mut j := i + 1
      let mut closed := false
      while j < cs.size && !closed do
        if cs[j]! == '\\' then j := j + 2
        else if cs[j]! == q then closed := true
        else j := j + 1
      if closed then i := j + 1
      else
        out := out.push q
        i := i + 1
    else
      out := out.push q
      i := i + 1
  return String.ofList out.toList

def wordAt (l w : String) : Bool := l.startsWith w && !((dropS w.length l).toList.head?.any wordCh)

partial def dropAttrs (s : String) : String :=
  match s.splitOn "__attribute__((" with
  | a :: _ :: _ =>
    let r := dropS (a.length + 15) s
    match r.splitOn "))" with
    | x :: _ :: _ =>
      let b := dropS (x.length + 2) r
      a ++ dropAttrs (if b.startsWith ")" then dropS 1 b else b)
    | _ => s
  | _ => s

def firstCall (s : String) : Option String := Id.run do
  let cs := s.toList.toArray
  let mut i := 0
  while i < cs.size do
    if wordCh cs[i]! then
      let mut j := i
      while j < cs.size && wordCh cs[j]! do j := j + 1
      if j < cs.size && cs[j]! == '(' then return some (String.ofList (cs.extract i j).toList)
      i := j
    else i := i + 1
  return none

def cFns (t : String) : Array (String × String) × String := Id.run do
  let ps := t.splitOn "\n"
  let ls := ps.dropLast.map (· ++ "\n") ++ (match ps.getLast? with
    | some l => if l.isEmpty then [] else [l]
    | none => [])
  let mut fns : Array (String × String) := #[]
  let mut pre := ""
  let mut cur : Option (String × String) := none
  let mut depth : Int := 0
  let mut pend := ""
  for ln in ls do
    let body := if ln.endsWith "\n" then String.ofList ln.toList.dropLast else ln
    if cur.isNone && ["static", "LEAN_EXPORT", "__attribute__"].any (wordAt body ·) && body.endsWith ") {" then
      cur := some ((firstCall (dropAttrs body)).getD "", "")
      depth := 0
    match cur with
    | none =>
      if (body.startsWith "static const " || body.startsWith "_Static_assert(") && body.endsWith ";" then pend := pend ++ ln
      else pre := pre ++ ln
    | some (n, txt) =>
      let code := (dropLits ln).toList
      depth := depth + ((code.filter (· == '{')).length : Int) - ((code.filter (· == '}')).length : Int)
      if depth == 0 then
        fns := (fns.filter (·.1 != n)).push (n, pend ++ txt ++ ln)
        pend := ""
        cur := none
      else cur := some (n, txt ++ ln)
  return (fns, pre)

def normC (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let bnd := i == 0 || !wordCh cs[i - 1]!
    let k : Nat := if !bnd then 0
      else if i + 5 ≤ cs.size && cs[i]! == 'h' && cs[i + 1]! == 'p' && cs[i + 2]! == 'l' && cs[i + 3]! == '_' && "satv".contains cs[i + 4]! then 5
      else if i + 2 ≤ cs.size && cs[i]! == 'x' && cs[i + 1]! == '_' then 2
      else 0
    if k > 0 && i + k < cs.size && cs[i + k]!.isDigit then
      out := (out ++ cs.extract i (i + k)).push 'N'
      i := i + k
      while i < cs.size && cs[i]!.isDigit do i := i + 1
    else
      out := out.push cs[i]!
      i := i + 1
  return String.ofList out.toList

def stabCls (sym : String) : String :=
  if has sym "_hpl__lib" then "libcopy" else if has sym "_at_" || has sym "spec__" then "spec" else "user"

def stab (prog cfg edit a b : String) : String :=
  let (fa, pa) := cFns a
  let (fb, pb) := cFns b
  let get (fs : Array (String × String)) (n : String) : Option String := (fs.find? (·.1 == n)).map (·.2)
  let ch := ((fa.filter fun (n, t) => match get fb n with
      | some u => u != t
      | none => false).map (·.1)).qsort (· < ·)
  let ren := (ch.filter fun n => normC ((get fa n).getD "") == normC ((get fb n).getD "")).size
  let len (n : String) : Nat := ((get fa n).getD "").length
  let head := "\t".intercalate ["stab", prog, cfg, edit, toString fa.size, toString ch.size, toString (fa.foldl (fun s p => s + p.2.length) 0),
    toString (ch.foldl (fun s n => s + len n) 0), toString (fb.filter fun p => (get fa p.1).isNone).size,
    toString (fa.filter fun p => (get fb p.1).isNone).size, if pa == pb then "same" else "changed", toString ren]
  let gone := (fa.filter fun p => (get fb p.1).isNone).map (·.1)
  let new := (fb.filter fun p => (get fa p.1).isNone).map (·.1)
  let row (k : String) (n : String) := s!"{k}\t{prog}\t{cfg}\t{edit}\t{stabCls n}\t{n}"
  String.join ((head :: ch.toList.map (row "changed") ++ gone.toList.map (row "removed") ++ new.toList.map (row "added")).map (· ++ "\n"))

def replace1 (s a b : String) : String :=
  match s.splitOn a with
  | p :: q :: rest => p ++ b ++ a.intercalate (q :: rest)
  | _ => s

def check (top : FilePath) : IO String := do
  let i6 ← workDir top
  let s := stripExpect (← IO.FS.readFile "tests/compile/Tuple.lean")
  let m := "def main (args : List String) : IO UInt32 := do\n"
  let eds : List (String × String) :=
    [("base", s), ("literal", replace1 s "{rngNext 42}" "{rngNext 43}"), ("stmt", replace1 s m (m ++ "  IO.eprint \"\"\n")),
     ("newfn", replace1 s "\ndef " "\ndef hplProbe46 (a : Array (UInt32 × UInt8)) : Nat := a.foldl (fun s p => s + p.1.toNat + p.2.toNat) 0\n\ndef "),
     ("body", replace1 s "(s, (s >>> 33).toNat)" "(s, (s >>> 34).toNat)")]
  for (e, t) in eds do
    unless e == "base" || t != s do fail s!"edit {e} did not apply"
    IO.FS.createDirAll (i6 / e)
    IO.FS.writeFile (i6 / e / "Tuple.lean") t
  let hplAbs := (← IO.FS.realPath hplExe).toString
  for (ie, _) in eds do
    let id := i6 / ie
    discard <| runOk "lean -c" "lean" #["-c", "ref.c", "Tuple.lean"] (cwd := some id)
    discard <| runOk "hpl" hplAbs #["Tuple.lean", "-o", "hpl.c", "--split", "1"] (cwd := some id)
    if ← emitOnly then continue
    leanc "link ref" #["-O3", (id / "ref.c").toString, "-o", (id / "ref").toString]
    leanc "link hpl" #["-O3", (id / "hpl.c").toString, (id / "hpl.part1.c").toString, "-o", (id / "hpl").toString]
    for v in ["ref", "hpl"] do
      let (_, o, e) ← R.parts <$> exec (id / v).toString #[] #[("LEAN_BACKTRACE", some "0")]
      IO.FS.writeFile (id / s!"{v}.out") (o ++ e)
    unless (← IO.FS.readFile (id / "ref.out")) == (← IO.FS.readFile (id / "hpl.out")) do fail s!"{ie}: outputs differ"
    unless ie == "base" do
      IO.FS.writeFile (id / "stab.tsv") (stab "Tuple" "default" ie (← IO.FS.readFile (i6 / "base" / "hpl.part1.c")) (← IO.FS.readFile (id / "hpl.part1.c")))
  if ← emitOnly then
    for ie in ["base", "stmt"] do
      discard <| runOk "hpl split 4" hplAbs #["Tuple.lean", "-o", "k4.c", "--split", "4"] (cwd := some (i6 / ie))
    discard <| runOk "hpl split auto" hplAbs #["Tuple.lean", "-o", "ka.c", "--split", "auto"] (cwd := some (i6 / "base"))
    return "emit only"
  let ist (e : String) : IO String := do
    let ls := ((← IO.FS.readFile (i6 / e / "stab.tsv")).splitOn "\n").filterMap fun l =>
      match tabs l with
      | f => if f.length > 9 && f[0]! == "stab" && f[3]! == e then some s!"{f[5]!} changed, {f[9]!} removed" else none
    return "\n".intercalate ls
  let nf ← IO.FS.readFile (i6 / "newfn" / "stab.tsv")
  let allOk := (nf.splitOn "\n").all fun l =>
    let f := tabs l
    f.length < 11 || f[0]! != "stab" || ((f[8]!.toNat?.getD 0) > 0 && f[10]! == "changed")
  unless (← ist "newfn") == "0 changed, 0 removed" && allOk do fail s!"a new function with a new type changes other functions' C: {← ist "newfn"}\n{nf}"
  let mainOnly (e : String) (closedOk : Bool) : IO Bool := do
    let ls := ((← IO.FS.readFile (i6 / e / "stab.tsv")).splitOn "\n").map tabs
    let rows (k : String) := ls.filterMap fun f => if f.length > 5 && f[0]! == k then some f[5]! else none
    let ch := rows "changed"
    let closed (n : String) := closedOk && n.startsWith "hpl_l_main___hpl__closed__"
    return !ch.isEmpty && (rows "removed").length == (rows "added").length && (rows "removed").all closed && (rows "added").all closed &&
      ch.all fun n => n == "_lean_main" || n == "hpl__lean_main" || closed n
  let stabNat (e : String) (k : Nat) : IO Nat := do
    let ls := ((← IO.FS.readFile (i6 / e / "stab.tsv")).splitOn "\n").map tabs
    return ((ls.find? fun f => f.length > 11 && f[0]! == "stab").bind fun f => f[k]!.toNat?).getD 0
  unless ← mainOnly "literal" true do fail s!"literal changes more than main's C and main's closed terms: {← ist "literal"}"
  unless (← mainOnly "stmt" false) && (← stabNat "stmt" 5) == (← stabNat "stmt" 11) + 1 do
    fail s!"stmt changes more than main's C (the worker, and the entry only by SSA numbering): {← ist "stmt"}"
  IO.println s!"ok: StableNames: Tuple.lean's new function (new tuple type) changes no other function's C, a literal or statement in main only main's; body: {← ist "body"}; outputs equal"
  for ie in ["base", "stmt"] do
    discard <| runOk "hpl split 4" hplAbs #["Tuple.lean", "-o", "k4.c", "--split", "4"] (cwd := some (i6 / ie))
  let mut nk := 0
  for k in [1, 2, 3, 4] do
    let n := s!"k4.part{k}.c"
    let c ← IO.FS.readFile (i6 / "base" / n)
    let e ← IO.FS.readFile (i6 / "stmt" / n)
    if hasLn c "/* hpl: main */" || hasLn c "/* hpl: main._hpl */" then
      if c == e then fail s!"the stmt edit left main's chunk {n} unchanged"
    else
      unless c == e do fail s!"the stmt edit changed {n}, which does not hold main"
      nk := nk + 1
  unless nk == 2 do fail s!"{nk} chunks without main, expected 2 (main's worker and its entry sit in the other two)"
  let ba := i6 / "base"
  discard <| runOk "hpl split auto" hplAbs #["Tuple.lean", "-o", "ka.c", "--split", "auto"] (cwd := some ba)
  let kas ← listOf ba "ka" ".c"
  leanc "link ka" (#["-O3"] ++ kas.map (fun (n : String) => (ba / n).toString) ++ #["-o", (ba / "ka").toString])
  let (_, ko, ke) ← R.parts <$> exec (ba / "ka").toString #[] #[("LEAN_BACKTRACE", some "0")]
  unless (← IO.FS.readFile (ba / "ref.out")) == ko ++ ke && (← (ba / "ka.part1.c").pathExists) do fail "--split auto: no chunk or output differs"
  return s!"the stmt edit changes main's chunks only ({nk} of 4 chunks byte-identical); --split auto ({(← listOf ba "ka.part" ".c").size} chunks) output equal"

@[expect script "{dir}", msg "^ok: StableNames: "]
def main (args : List String) : IO UInt32 := finish "StableNames" (check args.head!)

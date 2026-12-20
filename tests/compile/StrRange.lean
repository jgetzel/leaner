import Leaner.Annot.Expect
@[noinline] def inR (r : Std.Legacy.Range) (c : Char) : String :=
  if r.start ≤ c.toNat && c.toNat < r.stop then String.singleton c else s!"[{c.toNat}∉{r.start}:{r.stop}]"

@[noinline, expect decl,
  explain "acc" "x_*" "inR" "appended" "copy=inR._hpl_acc"]
def inRAll (r : Std.Legacy.Range) (s : String) : String := s.foldl (fun acc c => acc ++ inR r c) "<"

@[noinline] def rep (r : Std.Legacy.Range) (c : Char) : String := Id.run do
  let mut n := 0
  for _ in r do n := n + 1
  if n == 1 then String.singleton c else String.ofList (List.replicate n c)

@[noinline, expect decl,
  explain "acc" "x_*" "rep" "appended" "copy=rep._hpl_acc"]
def repAll (r : Std.Legacy.Range) (s : String) : String := s.foldl (fun acc c => acc ++ rep r c) ""

@[expect decl,
  explain "strrun" "x_*" "scan=wordIn._hpl_run"]
partial def wordIn (r : Std.Legacy.Range) (s : String) (p : String.Pos.Raw) (acc : String) : String × Nat :=
  if p.byteIdx < s.utf8ByteSize then
    let c := p.get s
    if r.start ≤ c.toNat && c.toNat < r.stop then wordIn r s (p.next s) (acc.push c) else (acc, p.byteIdx)
  else (acc, p.byteIdx)

def inputs : List String :=
  ["", "a", "plain text", "abc;def", "é日本😀x", "mixé\"😀\x02", String.ofList (List.replicate 40 'x')]

@[expect run]
def main (args : List String) : IO Unit := do
  let z := args.length
  let rs : List Std.Legacy.Range := [[97:123], [0:128], [32:0x10000], [100 + z:101 + z], [0:3:2], [5:5]]
  for s in inputs do
    for r in rs do
      let (w, q) := wordIn r s ⟨z⟩ ">"
      IO.println s!"{repr (inRAll r s)} {repr (repAll r s)} {repr w} {q}"

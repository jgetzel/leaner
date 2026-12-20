import Leaner.Annot.Expect
@[expect decl,
  noc "(lean_string_utf8_(get|next)|hpl_l_HplRt_String_(get|next)[A-Za-z0-9_]*)\\(x_" in "^(countC|sumCodes|offsets|fields)(\\._hpl.*)?$",
  c "lean_string_utf8_get_fast\\(" in "^(countC|sumCodes|fields)(\\._hpl.*)?$",
  c "hpl_l_HplRt_String_get[A-Za-z0-9_]*\\(x_" in "^at2(\\._hpl)?$"]
partial def countC (s : String) (c : Char) (i : String.Pos.Raw) (n : Nat) : Nat :=
  if i.atEnd s then n else countC s c (i.next s) (if i.get s == c then n + 1 else n)

@[expect decl]
partial def sumCodes (s : String) (i : String.Pos.Raw) (acc : Nat) : Nat :=
  if i.byteIdx < s.utf8ByteSize then sumCodes s (i.next s) (acc + (i.get s).toNat) else acc

@[expect decl]
partial def offsets (s : String) (i : String.Pos.Raw) (acc : Array Nat) : Array Nat :=
  if i.atEnd s then acc.push i.byteIdx else offsets s (i.next s) (acc.push i.byteIdx)

@[expect decl]
partial def fields (s : String) (sep : Char) (b i : String.Pos.Raw) (r : List String) : List String :=
  if i.atEnd s then (String.Pos.Raw.extract s b i :: r).reverse
  else if i.get s == sep then fields s sep (i.next s) (i.next s) (String.Pos.Raw.extract s b i :: r)
  else fields s sep b (i.next s) r

@[noinline, expect decl]
def at2 (s : String) (i : String.Pos.Raw) : Char × Nat := (i.get s, (i.next s).byteIdx)

def strs : List String :=
  ["", "a", "abc,de,,f", "héllo, wörld", "日本語,日本,語", "😀x😀😀y,", ",,,", "é", "aé,b,é,"]

@[expect run]
def main (args : List String) : IO UInt32 := do
  let z := args.length
  for s in strs do
    for k in [0:4] do
      let i : String.Pos.Raw := ⟨k + z⟩
      IO.println s!"{repr s} {k} {countC s ',' i 0} {sumCodes s i 0} {offsets s i #[]} {repr (fields s ',' i i [])} {repr (at2 s i)}"
  let big := String.ofList (List.replicate (1000 + z) 'é') ++ ",x"
  IO.println s!"{countC big 'é' 0 0} {sumCodes big 0 0} {(offsets big 0 #[]).size} {(fields big ',' 0 0 []).map String.length}"
  return 0

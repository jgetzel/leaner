import Leaner.Annot.Expect
import Leaner.Annot
inductive My where
  | e
  | c (t u : My)
  | d (s : String) (t : My)
@[noinline, expect decl] def bump (m : unique My) : unique My :=
  match m with
  | .e => .e
  | .c t u => .c (bump t) (bump u)
  | .d s t => .d s (bump t)
@[noinline, expect decl] def bumpk (m : unique My) : unique My :=
  match m with
  | .e => .e
  | .c t u => .c (bumpk t) (bumpk u)
  | .d s t => .d (s.push 'k') (bumpk t)
def My.str : My → String
  | .e => "e"
  | .c t u => s!"c({t.str},{u.str})"
  | .d s t => s!"d({s},{t.str})"

@[expect run,
  twin "unique " under "-Z disable=unique",
  schema,
  sites "inc" "dec" "uniq",
  variant "-O0",
  hout "\"fn\":\"bump\",.*\"record\":\"var\",.*\"state\":\"unique\",\"var\":\"x_0\"" under "--explain --json"]
def main : IO Unit := do
  let m : My := .c (.d "a" .e) (.d "b" (.c .e .e))
  IO.println s!"{(bump (copy m)).str} {(bumpk (copy m)).str} {m.str}"
